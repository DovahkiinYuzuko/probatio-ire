package rt

import (
	"bytes"
	"crypto/rand"
	"crypto/sha256"
	"encoding/hex"
	"errors"
	"fmt"
	"io"
	mathrand "math/rand/v2"
	"os"
	"path/filepath"
	"runtime"
	"sort"
	"strings"
	"time"
)

// DefaultLockTimeout is the default wait duration when acquiring advisory file locks.
const DefaultLockTimeout = 10 * time.Second

const (
	defaultStaleLockTTL = 5 * time.Minute
	maxLockPayloadBytes = 1024
)

// staleLockTTL is overridden only by package tests.
var staleLockTTL = defaultStaleLockTTL

type heldLock struct {
	lockPath string
	token    string
}

// FileLockSet holds a sorted, deduplicated collection of cross-process advisory
// lockfiles created exclusively via os.O_CREATE|os.O_EXCL|os.O_WRONLY.
type FileLockSet struct {
	locks []heldLock
}

func canonMapKey(p string) string {
	if runtime.GOOS == "windows" {
		return strings.ToLower(p)
	}
	return p
}

func lockFilename(canon string) string {
	sum := sha256.Sum256([]byte(canonMapKey(canon)))
	return ".probatio." + hex.EncodeToString(sum[:8]) + ".lock"
}

func isReadOnlyDirErr(err error) bool {
	if err == nil {
		return false
	}
	if errors.Is(err, os.ErrPermission) {
		return true
	}
	msg := strings.ToLower(err.Error())
	return strings.Contains(msg, "read-only file system") || strings.Contains(msg, "access is denied")
}

type lockRequest struct {
	path         string
	skipReadOnly bool
	alreadyCanon bool
}

type lockTarget struct {
	canon        string
	lockPath     string
	skipReadOnly bool
}

func prepareLockTargets(reqs []lockRequest) ([]lockTarget, error) {
	indexByKey := make(map[string]int, len(reqs))
	targets := make([]lockTarget, 0, len(reqs))
	for _, r := range reqs {
		if r.path == "" {
			continue
		}
		canon := r.path
		if !r.alreadyCanon {
			var err error
			canon, err = canonicalPath(r.path)
			if err != nil {
				return nil, fmt.Errorf("resolve lock target %q: %w", r.path, err)
			}
		}
		key := canonMapKey(canon)
		if idx, dup := indexByKey[key]; dup {
			targets[idx].skipReadOnly = targets[idx].skipReadOnly && r.skipReadOnly
			continue
		}
		indexByKey[key] = len(targets)
		lp := filepath.Join(filepath.Dir(canon), lockFilename(canon))
		targets = append(targets, lockTarget{canon: canon, lockPath: lp, skipReadOnly: r.skipReadOnly})
	}
	sort.Slice(targets, func(i, j int) bool {
		ki, kj := canonMapKey(targets[i].lockPath), canonMapKey(targets[j].lockPath)
		if ki != kj {
			return ki < kj
		}
		return targets[i].lockPath < targets[j].lockPath
	})
	return targets, nil
}

func validateFallbackLockDir(fallbackDir string, create bool) (string, error) {
	clean := filepath.Clean(fallbackDir)
	if fi, err := os.Lstat(clean); err == nil {
		if fi.Mode()&os.ModeSymlink != 0 {
			return "", fmt.Errorf("fallback lock dir %s must not be a symlink", clean)
		}
		if !fi.IsDir() {
			return "", fmt.Errorf("fallback lock dir %s is not a directory", clean)
		}
		return clean, nil
	} else if !errors.Is(err, os.ErrNotExist) {
		return "", fmt.Errorf("stat fallback lock dir %s: %w", clean, err)
	}
	if !create {
		return clean, nil
	}
	if err := os.MkdirAll(clean, 0700); err != nil {
		return "", fmt.Errorf("create fallback lock dir %s: %w", clean, err)
	}
	fi, err := os.Lstat(clean)
	if err != nil {
		return "", fmt.Errorf("stat fallback lock dir %s: %w", clean, err)
	}
	if fi.Mode()&os.ModeSymlink != 0 {
		return "", fmt.Errorf("fallback lock dir %s must not be a symlink", clean)
	}
	if !fi.IsDir() {
		return "", fmt.Errorf("fallback lock dir %s is not a directory", clean)
	}
	return clean, nil
}

// AcquireFileLocks acquires per-canonical-file sibling advisory lockfiles in
// deduplicated, sorted order using only portable Go stdlib file operations.
// It fails if any target lockfile directory is not writable or if timeout elapses.
func AcquireFileLocks(paths []string, timeout time.Duration) (*FileLockSet, error) {
	return acquireFileLocksMode(paths, timeout, false, "")
}

// AcquireFileLocksReadOnly acquires per-canonical-file sibling advisory locks
// for read-only verification flows, gracefully skipping targets whose directory
// is read-only while still enforcing contention timeout on writable directories.
func AcquireFileLocksReadOnly(paths []string, timeout time.Duration) (*FileLockSet, error) {
	return acquireFileLocksMode(paths, timeout, true, "")
}

// AcquireFileLocksWithFallbackDir acquires per-canonical-file sibling advisory
// locks and, if a target's directory is read-only, acquires a hashed lockfile
// inside fallbackDir instead of failing prior to per-file write checks.
func AcquireFileLocksWithFallbackDir(paths []string, fallbackDir string, timeout time.Duration) (*FileLockSet, error) {
	return acquireFileLocksMode(paths, timeout, false, fallbackDir)
}

func acquireFileLocksMode(paths []string, timeout time.Duration, skipReadOnly bool, fallbackDir string) (*FileLockSet, error) {
	reqs := make([]lockRequest, 0, len(paths))
	for _, p := range paths {
		reqs = append(reqs, lockRequest{path: p, skipReadOnly: skipReadOnly})
	}
	return acquireFileLockRequests(reqs, timeout, fallbackDir)
}

func acquireFileLockRequests(reqs []lockRequest, timeout time.Duration, fallbackDir string) (*FileLockSet, error) {
	if fallbackDir != "" {
		cleanFB, err := validateFallbackLockDir(fallbackDir, false)
		if err != nil {
			return nil, err
		}
		fallbackDir = cleanFB
	}
	targets, err := prepareLockTargets(reqs)
	if err != nil {
		return nil, err
	}
	if len(targets) == 0 {
		return &FileLockSet{}, nil
	}
	if timeout < 0 {
		timeout = 0
	}
	deadline := time.Now().Add(timeout)
	set := &FileLockSet{locks: make([]heldLock, 0, len(targets))}
	for _, t := range targets {
		held, err := acquireSingleLock(t.lockPath, deadline, staleLockTTL)
		if err != nil && isReadOnlyDirErr(err) {
			if t.skipReadOnly {
				continue
			}
			if fallbackDir != "" {
				cleanFB, fbErr := validateFallbackLockDir(fallbackDir, true)
				if fbErr != nil {
					set.Release()
					return nil, fbErr
				}
				fbPath := filepath.Join(cleanFB, lockFilename(t.canon))
				held, err = acquireSingleLock(fbPath, deadline, staleLockTTL)
			}
		}
		if err != nil {
			set.Release()
			return nil, err
		}
		set.locks = append(set.locks, held)
	}
	return set, nil
}

func randomHex(nBytes int) (string, error) {
	buf := make([]byte, nBytes)
	if _, err := rand.Read(buf); err != nil {
		return "", err
	}
	return hex.EncodeToString(buf), nil
}

func jitteredBackoff(d time.Duration) time.Duration {
	if d <= 2*time.Millisecond {
		return d
	}
	half := d / 2
	return half + time.Duration(mathrand.Int64N(int64(half)+1))
}

func acquireSingleLock(lockPath string, deadline time.Time, ttl time.Duration) (heldLock, error) {
	token, err := randomHex(12)
	if err != nil {
		return heldLock{}, fmt.Errorf("generate lock token: %w", err)
	}
	backoff := 10 * time.Millisecond
	const maxBackoff = 50 * time.Millisecond
	permRetries := 0

	for {
		f, err := os.OpenFile(lockPath, os.O_CREATE|os.O_EXCL|os.O_WRONLY, 0600)
		if err == nil {
			payload := fmt.Sprintf("pid=%d\nts=%s\ntoken=%s\n", os.Getpid(), time.Now().UTC().Format(time.RFC3339Nano), token)
			_, werr := io.WriteString(f, payload)
			serr := f.Sync()
			cerr := f.Close()
			if werr != nil {
				removeFileForce(lockPath)
				return heldLock{}, fmt.Errorf("write lock %s: %w", lockPath, werr)
			}
			if serr != nil && !errors.Is(serr, errors.ErrUnsupported) {
				removeFileForce(lockPath)
				return heldLock{}, fmt.Errorf("sync lock %s: %w", lockPath, serr)
			}
			if cerr != nil {
				removeFileForce(lockPath)
				return heldLock{}, fmt.Errorf("close lock %s: %w", lockPath, cerr)
			}
			return heldLock{lockPath: lockPath, token: token}, nil
		}
		if !errors.Is(err, os.ErrExist) {
			// On Windows NTFS, opening a lockfile with O_CREATE|O_EXCL immediately
			// after another goroutine/process removes it can briefly fail with
			// ERROR_ACCESS_DENIED (STATUS_DELETE_PENDING). The file may still be
			// visible to Lstat or finish disappearing between OpenFile and Lstat;
			// bound non-existent retries so genuinely read-only directories still
			// fail fast.
			if runtime.GOOS == "windows" && errors.Is(err, os.ErrPermission) {
				_, statErr := os.Lstat(lockPath)
				transient := statErr == nil || (errors.Is(statErr, os.ErrNotExist) && permRetries < 3)
				if transient {
					rem := time.Until(deadline)
					if rem > 0 {
						if statErr != nil {
							permRetries++
						}
						wait := jitteredBackoff(backoff)
						if statErr != nil && wait > 5*time.Millisecond {
							wait = 5 * time.Millisecond
						}
						if wait > rem {
							wait = rem
						}
						time.Sleep(wait)
						backoff *= 2
						if backoff > maxBackoff {
							backoff = maxBackoff
						}
						continue
					}
				}
			}
			return heldLock{}, fmt.Errorf("acquire lock %s: %w", lockPath, err)
		}

		reclaimed, rerr := tryReclaimStaleLock(lockPath, ttl)
		if rerr != nil {
			return heldLock{}, rerr
		}
		if reclaimed {
			continue
		}

		rem := time.Until(deadline)
		if rem <= 0 {
			return heldLock{}, fmt.Errorf("acquire lock %s: timed out waiting for existing lock", lockPath)
		}
		wait := jitteredBackoff(backoff)
		if wait > rem {
			wait = rem
		}
		time.Sleep(wait)
		backoff *= 2
		if backoff > maxBackoff {
			backoff = maxBackoff
		}
	}
}

func parseLockTimestamp(raw []byte) (time.Time, bool) {
	for _, line := range strings.Split(string(raw), "\n") {
		if tsStr, ok := strings.CutPrefix(strings.TrimSuffix(line, "\r"), "ts="); ok {
			t, err := time.Parse(time.RFC3339Nano, tsStr)
			if err == nil {
				return t, true
			}
		}
	}
	return time.Time{}, false
}

func isLockStale(raw []byte, fi os.FileInfo, now time.Time, ttl time.Duration) bool {
	if ts, ok := parseLockTimestamp(raw); ok {
		return now.Sub(ts) > ttl
	}
	// Empty or partially written lockfile: rely strictly on ModTime so a peer
	// racing between O_CREATE|O_EXCL and Write is never evicted prematurely.
	return now.Sub(fi.ModTime()) > ttl
}

func readCappedNoSymlink(p string, limit int64) ([]byte, os.FileInfo, error) {
	lfi, err := os.Lstat(p)
	if err != nil {
		return nil, nil, err
	}
	if lfi.Mode()&os.ModeSymlink != 0 {
		return nil, lfi, fmt.Errorf("refusing symlink lockfile %s", p)
	}
	f, err := os.Open(p)
	if err != nil {
		return nil, nil, err
	}
	defer f.Close()
	ffi, err := f.Stat()
	if err != nil {
		return nil, nil, err
	}
	if !os.SameFile(lfi, ffi) {
		return nil, nil, fmt.Errorf("lockfile %s changed during read", p)
	}
	raw, err := io.ReadAll(io.LimitReader(f, limit))
	if err != nil {
		return nil, nil, err
	}
	return raw, ffi, nil
}

func writeExclusiveTokenLock(lockPath string) (string, error) {
	token, err := randomHex(12)
	if err != nil {
		return "", err
	}
	f, err := os.OpenFile(lockPath, os.O_CREATE|os.O_EXCL|os.O_WRONLY, 0600)
	if err != nil {
		return "", err
	}
	payload := fmt.Sprintf("pid=%d\nts=%s\ntoken=%s\n", os.Getpid(), time.Now().UTC().Format(time.RFC3339Nano), token)
	_, werr := io.WriteString(f, payload)
	serr := f.Sync()
	cerr := f.Close()
	if werr != nil || (serr != nil && !errors.Is(serr, errors.ErrUnsupported)) || cerr != nil {
		removeFileForce(lockPath)
		if werr != nil {
			return "", werr
		}
		if serr != nil && !errors.Is(serr, errors.ErrUnsupported) {
			return "", serr
		}
		return "", cerr
	}
	return token, nil
}

func releaseTokenLock(lockPath, token string) {
	marker := "token=" + token + "\n"
	if raw, _, err := readCappedNoSymlink(lockPath, maxLockPayloadBytes); err == nil {
		if strings.Contains(string(raw), marker) {
			removeFileForce(lockPath)
		}
	}
}

func moveAndVerifyStaleLock(path string, raw []byte, fi os.FileInfo, ttl time.Duration) (bool, error) {
	suffix, err := randomHex(6)
	if err != nil {
		return false, nil
	}
	stalePath := path + ".stale." + suffix
	if err := os.Rename(path, stalePath); err != nil {
		if errors.Is(err, os.ErrNotExist) {
			return true, nil
		}
		return false, nil
	}
	movedRaw, mfi, rerr := readCappedNoSymlink(stalePath, maxLockPayloadBytes)
	if errors.Is(rerr, os.ErrNotExist) {
		return true, nil
	}
	sameAndStale := rerr == nil && os.SameFile(fi, mfi) && bytes.Equal(movedRaw, raw) && isLockStale(movedRaw, mfi, time.Now().UTC(), ttl)
	if !sameAndStale {
		// Never use os.Rename to restore because it could overwrite a new lock holder.
		_ = os.Link(stalePath, path)
		removeFileForce(stalePath)
		return false, nil
	}
	removeFileForce(stalePath)
	return true, nil
}

func tryAcquireReclaimLock(reclaimPath string, ttl time.Duration) (string, bool, error) {
	for attempt := 0; attempt < 2; attempt++ {
		token, err := writeExclusiveTokenLock(reclaimPath)
		if err == nil {
			return token, true, nil
		}
		if !errors.Is(err, os.ErrExist) {
			return "", false, nil
		}
		raw, fi, rerr := readCappedNoSymlink(reclaimPath, maxLockPayloadBytes)
		if rerr != nil {
			if fi != nil && fi.Mode()&os.ModeSymlink != 0 {
				return "", false, fmt.Errorf("acquire reclaim lock %s: refusing symlink lockfile", reclaimPath)
			}
			return "", false, nil
		}
		if !isLockStale(raw, fi, time.Now().UTC(), ttl) {
			return "", false, nil
		}
		if attempt == 1 {
			return "", false, nil
		}
		reclaimed, _ := moveAndVerifyStaleLock(reclaimPath, raw, fi, ttl)
		if !reclaimed {
			return "", false, nil
		}
	}
	return "", false, nil
}

func tryReclaimStaleLock(lockPath string, ttl time.Duration) (bool, error) {
	raw, fi, err := readCappedNoSymlink(lockPath, maxLockPayloadBytes)
	if err != nil {
		if errors.Is(err, os.ErrNotExist) {
			return true, nil
		}
		if fi != nil && fi.Mode()&os.ModeSymlink != 0 {
			return false, fmt.Errorf("acquire lock %s: refusing symlink lockfile", lockPath)
		}
		return false, nil
	}
	if !isLockStale(raw, fi, time.Now().UTC(), ttl) {
		return false, nil
	}
	reclaimPath := lockPath + ".reclaim"
	reclaimToken, ok, rerr := tryAcquireReclaimLock(reclaimPath, ttl)
	if rerr != nil {
		return false, rerr
	}
	if !ok {
		return false, nil
	}
	defer releaseTokenLock(reclaimPath, reclaimToken)

	// Re-read under the serialized .reclaim lock and validate identity, payload (even if empty), and staleness.
	raw, fi, err = readCappedNoSymlink(lockPath, maxLockPayloadBytes)
	if err != nil {
		if errors.Is(err, os.ErrNotExist) {
			return true, nil
		}
		if fi != nil && fi.Mode()&os.ModeSymlink != 0 {
			return false, fmt.Errorf("acquire lock %s: refusing symlink lockfile", lockPath)
		}
		return false, nil
	}
	if !isLockStale(raw, fi, time.Now().UTC(), ttl) {
		return false, nil
	}
	return moveAndVerifyStaleLock(lockPath, raw, fi, ttl)
}

func removeFileForce(p string) {
	const maxAttempts = 20
	for attempt := 0; attempt < maxAttempts; attempt++ {
		fi, err := os.Lstat(p)
		if err != nil || fi.Mode()&os.ModeSymlink != 0 {
			return
		}
		err = os.Remove(p)
		if err == nil || errors.Is(err, os.ErrNotExist) {
			return
		}
		_ = os.Chmod(p, 0600)
		backoff := time.Duration(attempt+1) * 5 * time.Millisecond
		if backoff > 20*time.Millisecond {
			backoff = 20 * time.Millisecond
		}
		time.Sleep(backoff)
	}
}

// Release removes all advisory lockfiles currently held by l in reverse order,
// verifying each lockfile's ownership token before removal.
func (l *FileLockSet) Release() {
	if l == nil {
		return
	}
	for i := len(l.locks) - 1; i >= 0; i-- {
		h := l.locks[i]
		releaseTokenLock(h.lockPath, h.token)
	}
	l.locks = nil
}

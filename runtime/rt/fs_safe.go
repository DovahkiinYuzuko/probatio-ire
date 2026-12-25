package rt

import (
	"crypto/rand"
	"encoding/hex"
	"errors"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"runtime"
	"strings"
)

func canonicalPath(p string) (string, error) {
	abs, err := filepath.Abs(p)
	if err != nil {
		return "", err
	}
	resolved, err := filepath.EvalSymlinks(abs)
	if err != nil {
		if os.IsNotExist(err) {
			if resolvedDir, derr := filepath.EvalSymlinks(filepath.Dir(abs)); derr == nil {
				return filepath.Clean(filepath.Join(resolvedDir, filepath.Base(abs))), nil
			}
			return filepath.Clean(abs), nil
		}
		return "", err
	}
	return filepath.Clean(resolved), nil
}

func stepNoSymlinkRoot(start *os.Root, segs []string, display string) (*os.Root, error) {
	cur, err := start.OpenRoot(".")
	if err != nil {
		return nil, fmt.Errorf("stat %s: %w", display, err)
	}
	for _, seg := range segs {
		if seg == "" || seg == "." {
			continue
		}
		fi, err := cur.Lstat(seg)
		if err != nil {
			_ = cur.Close()
			return nil, fmt.Errorf("stat %s: %w", display, err)
		}
		if fi.Mode()&os.ModeSymlink != 0 {
			_ = cur.Close()
			return nil, fmt.Errorf("symlink not permitted along path %q", display)
		}
		next, err := cur.OpenRoot(seg)
		if err != nil {
			if fi2, lerr := cur.Lstat(seg); lerr == nil && fi2.Mode()&os.ModeSymlink != 0 {
				_ = cur.Close()
				return nil, fmt.Errorf("symlink not permitted along path %q", display)
			}
			_ = cur.Close()
			return nil, fmt.Errorf("open dir %s: %w", display, err)
		}
		di, err := next.Stat(".")
		if err != nil {
			_ = next.Close()
			_ = cur.Close()
			return nil, fmt.Errorf("stat %s: %w", display, err)
		}
		if !os.SameFile(fi, di) {
			_ = next.Close()
			_ = cur.Close()
			return nil, fmt.Errorf("symlink not permitted along path %q", display)
		}
		_ = cur.Close()
		cur = next
	}
	return cur, nil
}

func rejectLeafSymlink(root *os.Root, baseName, display string, mustExist bool) (os.FileInfo, error) {
	fi, err := root.Lstat(baseName)
	if err != nil {
		if !mustExist && errors.Is(err, os.ErrNotExist) {
			return nil, nil
		}
		return nil, fmt.Errorf("stat %s: %w", display, err)
	}
	if fi.Mode()&os.ModeSymlink != 0 {
		return nil, fmt.Errorf("symlink not permitted along path %q", display)
	}
	return fi, nil
}

// openSchemaFileRoot anchors schemaFile inside an os.Root while rejecting leaf
// symlinks (and intermediate/parent symlinks plus '..' traversal for relative paths).
func openSchemaFileRoot(schemaFile string) (*os.Root, string, string, error) {
	if schemaFile == "" {
		return nil, "", "", fmt.Errorf("schema path must not be empty")
	}
	clean := filepath.Clean(schemaFile)
	if !filepath.IsAbs(clean) {
		sep := string(filepath.Separator)
		if clean == "." || clean == ".." || strings.HasPrefix(clean, ".."+sep) {
			return nil, "", "", fmt.Errorf("relative schema path %q escapes working directory", schemaFile)
		}
		cwdRoot, err := os.OpenRoot(".")
		if err != nil {
			return nil, "", "", fmt.Errorf("open working directory root: %w", err)
		}
		defer cwdRoot.Close()
		parts := strings.Split(clean, sep)
		parentRoot, err := stepNoSymlinkRoot(cwdRoot, parts[:len(parts)-1], schemaFile)
		if err != nil {
			return nil, "", "", err
		}
		baseName := parts[len(parts)-1]
		if _, err := rejectLeafSymlink(parentRoot, baseName, schemaFile, true); err != nil {
			_ = parentRoot.Close()
			return nil, "", "", err
		}
		canon, err := canonicalPath(clean)
		if err != nil {
			_ = parentRoot.Close()
			return nil, "", "", err
		}
		return parentRoot, baseName, canon, nil
	}

	dir := filepath.Dir(clean)
	baseName := filepath.Base(clean)
	if dir == clean || baseName == "" || baseName == "." || baseName == ".." || baseName == string(filepath.Separator) {
		return nil, "", "", fmt.Errorf("schema path %q has invalid file name", schemaFile)
	}
	resolvedDir, err := filepath.EvalSymlinks(dir)
	if err != nil {
		return nil, "", "", fmt.Errorf("resolve directory for %s: %w", schemaFile, err)
	}
	parentRoot, err := os.OpenRoot(resolvedDir)
	if err != nil {
		return nil, "", "", fmt.Errorf("open directory root for %s: %w", schemaFile, err)
	}
	if _, err := rejectLeafSymlink(parentRoot, baseName, schemaFile, true); err != nil {
		_ = parentRoot.Close()
		return nil, "", "", err
	}
	canon := filepath.Clean(filepath.Join(resolvedDir, baseName))
	return parentRoot, baseName, canon, nil
}

func readFileNoSymlink(root *os.Root, baseName, display string) ([]byte, os.FileInfo, error) {
	linfo, err := rejectLeafSymlink(root, baseName, display, true)
	if err != nil {
		return nil, nil, err
	}
	f, err := root.Open(baseName)
	if err != nil {
		if fi2, lerr := root.Lstat(baseName); lerr == nil && fi2.Mode()&os.ModeSymlink != 0 {
			return nil, nil, fmt.Errorf("symlink not permitted along path %q", display)
		}
		return nil, nil, fmt.Errorf("read %s: %w", display, err)
	}
	defer f.Close()
	finfo, err := f.Stat()
	if err != nil {
		return nil, nil, fmt.Errorf("stat %s: %w", display, err)
	}
	if !os.SameFile(linfo, finfo) {
		return nil, nil, fmt.Errorf("symlink not permitted along path %q", display)
	}
	data, err := io.ReadAll(f)
	if err != nil {
		return nil, nil, fmt.Errorf("read %s: %w", display, err)
	}
	return data, finfo, nil
}

func createTempFileInRoot(root *os.Root, prefix, suffix string, perm os.FileMode) (*os.File, string, error) {
	var rnd [12]byte
	for attempt := 0; attempt < 64; attempt++ {
		if _, err := rand.Read(rnd[:]); err != nil {
			return nil, "", fmt.Errorf("generate temp suffix: %w", err)
		}
		name := prefix + hex.EncodeToString(rnd[:]) + suffix
		f, err := root.OpenFile(name, os.O_CREATE|os.O_EXCL|os.O_WRONLY, perm|0600)
		if err == nil {
			return f, name, nil
		}
		if errors.Is(err, os.ErrExist) {
			continue
		}
		return nil, "", err
	}
	return nil, "", fmt.Errorf("create temp file: exhausted collision retries")
}

func removeTmpInRoot(root *os.Root, name string) {
	if err := root.Remove(name); err != nil && !errors.Is(err, os.ErrNotExist) {
		_ = root.Chmod(name, 0600)
		_ = root.Remove(name)
	}
}

func writeAtomicInRoot(root *os.Root, _ string, baseName, display string, data []byte, perm os.FileMode) error {
	if _, err := rejectLeafSymlink(root, baseName, display, false); err != nil {
		return err
	}
	tmp, tmpName, err := createTempFileInRoot(root, ".probatio-ire-", ".tmp", perm)
	if err != nil {
		return err
	}
	cleanup := func() {
		_ = tmp.Close()
		removeTmpInRoot(root, tmpName)
	}
	if _, err := tmp.Write(data); err != nil {
		cleanup()
		return err
	}
	if err := tmp.Chmod(perm); err != nil && !errors.Is(err, errors.ErrUnsupported) {
		cleanup()
		return err
	}
	if err := tmp.Sync(); err != nil && !errors.Is(err, errors.ErrUnsupported) {
		cleanup()
		return err
	}
	if err := tmp.Close(); err != nil {
		removeTmpInRoot(root, tmpName)
		return err
	}
	if _, err := rejectLeafSymlink(root, baseName, display, false); err != nil {
		removeTmpInRoot(root, tmpName)
		return err
	}
	if err := root.Rename(tmpName, baseName); err != nil {
		if runtime.GOOS == "windows" && errors.Is(err, os.ErrPermission) {
			if _, lerr := rejectLeafSymlink(root, baseName, display, false); lerr == nil {
				_ = root.Chmod(baseName, 0600)
				if retryErr := root.Rename(tmpName, baseName); retryErr == nil {
					syncDirRoot(root)
					return nil
				}
			}
		}
		removeTmpInRoot(root, tmpName)
		return err
	}
	syncDirRoot(root)
	return nil
}

func syncDirRoot(root *os.Root) {
	SyncDirRoot(root)
}

// CanonMapKey normalizes a canonical path key for map lookups (case-insensitive on Windows).
func CanonMapKey(p string) string {
	if runtime.GOOS == "windows" {
		return strings.ToLower(p)
	}
	return p
}

// SplitAnchorAndSegments splits an absolute path into its OS root anchor and path segments,
// rejecting parent traversal segments.
func SplitAnchorAndSegments(absPath string) (string, []string, error) {
	clean := filepath.Clean(absPath)
	if !filepath.IsAbs(clean) {
		return "", nil, fmt.Errorf("path %q is not absolute", absPath)
	}
	sep := string(filepath.Separator)
	var anchor, rest string
	if runtime.GOOS == "windows" {
		vol := filepath.VolumeName(clean)
		if vol == "" {
			return "", nil, fmt.Errorf("path %q missing volume name", absPath)
		}
		if strings.HasPrefix(vol, `\\`) {
			parts := strings.Split(strings.TrimPrefix(vol, `\\`), `\`)
			if len(parts) != 2 || parts[0] == "" || parts[1] == "" {
				return "", nil, fmt.Errorf("path %q has malformed UNC volume", absPath)
			}
		}
		anchor = vol + sep
		switch {
		case clean == vol:
			rest = ""
		case strings.HasPrefix(clean, anchor):
			rest = strings.TrimPrefix(clean, anchor)
		default:
			return "", nil, fmt.Errorf("path %q is not anchored at %q", absPath, anchor)
		}
	} else {
		if !strings.HasPrefix(clean, sep) {
			return "", nil, fmt.Errorf("path %q is not rooted at %q", absPath, sep)
		}
		anchor = sep
		rest = strings.TrimPrefix(clean, sep)
	}
	if rest == "" {
		return anchor, nil, nil
	}
	rawSegs := strings.Split(rest, sep)
	segs := make([]string, 0, len(rawSegs))
	for _, seg := range rawSegs {
		if seg == "" || seg == "." {
			continue
		}
		if seg == ".." {
			return "", nil, fmt.Errorf("path %q contains parent traversal segment", absPath)
		}
		segs = append(segs, seg)
	}
	return anchor, segs, nil
}

// StepNoSymlinkRoot descends segs from start using os.Root while rejecting symlinks at each step.
func StepNoSymlinkRoot(start *os.Root, segs []string, display string) (*os.Root, error) {
	return stepNoSymlinkRoot(start, segs, display)
}

// OpenNoSymlinkDirRoot opens absDir as an os.Root while rejecting symlinks along all segments.
func OpenNoSymlinkDirRoot(absDir, display string) (*os.Root, error) {
	anchor, segs, err := SplitAnchorAndSegments(absDir)
	if err != nil {
		return nil, err
	}
	anchorRoot, err := os.OpenRoot(anchor)
	if err != nil {
		return nil, fmt.Errorf("open root %s: %w", anchor, err)
	}
	defer anchorRoot.Close()
	return stepNoSymlinkRoot(anchorRoot, segs, display)
}

// OpenNoSymlinkParentRoot opens the parent directory of absPath without traversing symlinks.
func OpenNoSymlinkParentRoot(absPath string) (*os.Root, string, error) {
	clean := filepath.Clean(absPath)
	if !filepath.IsAbs(clean) {
		return nil, "", fmt.Errorf("path %q is not absolute", absPath)
	}
	parent := filepath.Dir(clean)
	base := filepath.Base(clean)
	if parent == clean || base == "" || base == "." || base == ".." || base == string(filepath.Separator) {
		return nil, "", fmt.Errorf("path %q has invalid file name", absPath)
	}
	root, err := OpenNoSymlinkDirRoot(parent, clean)
	if err != nil {
		return nil, "", err
	}
	return root, base, nil
}

// OpenNoSymlinkTargetInRoot resolves full inside baseRoot/canonBase while rejecting escapes and symlinks.
func OpenNoSymlinkTargetInRoot(baseRoot *os.Root, canonBase, full, display string) (*os.Root, string, error) {
	rel, err := filepath.Rel(canonBase, full)
	if err != nil || rel == ".." || strings.HasPrefix(rel, ".."+string(filepath.Separator)) || filepath.IsAbs(rel) {
		return nil, "", fmt.Errorf("path %q escapes base directory", display)
	}
	if rel == "." {
		return nil, "", fmt.Errorf("path %q refers to base directory itself", display)
	}
	parts := strings.Split(rel, string(filepath.Separator))
	parentRoot, err := stepNoSymlinkRoot(baseRoot, parts[:len(parts)-1], display)
	if err != nil {
		return nil, "", err
	}
	baseName := parts[len(parts)-1]
	if _, err := rejectLeafSymlink(parentRoot, baseName, display, true); err != nil {
		_ = parentRoot.Close()
		return nil, "", err
	}
	return parentRoot, baseName, nil
}

// RejectLeafSymlink checks that baseName inside root is not a symlink.
func RejectLeafSymlink(root *os.Root, baseName, display string, mustExist bool) (os.FileInfo, error) {
	return rejectLeafSymlink(root, baseName, display, mustExist)
}

// ReadFileNoSymlink reads baseName inside root while verifying it is not a symlink.
func ReadFileNoSymlink(root *os.Root, baseName, display string) ([]byte, os.FileInfo, error) {
	return readFileNoSymlink(root, baseName, display)
}

// CreateTempFileInRoot creates a uniquely named temp file inside root.
func CreateTempFileInRoot(root *os.Root, prefix, suffix string, perm os.FileMode) (*os.File, string, error) {
	return createTempFileInRoot(root, prefix, suffix, perm)
}

// SyncDirRoot fsyncs the directory represented by root.
func SyncDirRoot(root *os.Root) {
	d, err := root.Open(".")
	if err == nil {
		_ = d.Sync()
		_ = d.Close()
	}
}

// WriteAtomicInRoot atomically replaces baseName inside root while rejecting leaf symlinks.
func WriteAtomicInRoot(root *os.Root, dir, baseName, display string, data []byte, perm os.FileMode) error {
	return writeAtomicInRoot(root, dir, baseName, display, data, perm)
}

// WriteFileAtomic writes data to path via os.Root no-symlink anchoring, temp file, chmod, fsync, close, and rename.
func WriteFileAtomic(path string, data []byte, perm os.FileMode) error {
	if runtime.GOOS == "js" {
		return ErrFSUnsupportedInWasm
	}
	return writeAtomicSync(path, data, perm)
}

func writeAtomicSync(path string, data []byte, perm os.FileMode) error {
	abs, err := filepath.Abs(path)
	if err != nil {
		return err
	}
	root, baseName, err := OpenNoSymlinkParentRoot(abs)
	if err != nil {
		return err
	}
	defer root.Close()
	return writeAtomicInRoot(root, filepath.Dir(abs), baseName, abs, data, perm)
}

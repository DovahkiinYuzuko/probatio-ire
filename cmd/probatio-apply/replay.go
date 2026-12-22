package main

import (
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/hex"
	"errors"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"probatio-ire/runtime/rt"
	"runtime"
	"sort"
	"strings"
	"sync"
	"time"
)

const maxReplayOutputBytes = 1 << 20 // 1 MiB

type limitedBuffer struct {
	buf       bytes.Buffer
	max       int
	truncated bool
}

func (l *limitedBuffer) Write(p []byte) (int, error) {
	origLen := len(p)
	rem := l.max - l.buf.Len()
	if rem > 0 {
		if len(p) > rem {
			_, _ = l.buf.Write(p[:rem])
			l.truncated = true
		} else {
			_, _ = l.buf.Write(p)
		}
	} else if len(p) > 0 {
		l.truncated = true
	}
	return origLen, nil
}

func (l *limitedBuffer) String() string {
	s := strings.TrimSpace(l.buf.String())
	if l.truncated {
		return s + " [output truncated at 1 MiB]"
	}
	return s
}

func hasWindowsDrivePrefix(p string) bool {
	return len(p) >= 2 && ((p[0] >= 'a' && p[0] <= 'z') || (p[0] >= 'A' && p[0] <= 'Z')) && p[1] == ':'
}

func fileSHA256Hex(p string) (string, error) {
	f, err := os.Open(p)
	if err != nil {
		return "", err
	}
	defer f.Close()
	h := sha256.New()
	if _, err := io.Copy(h, f); err != nil {
		return "", err
	}
	return hex.EncodeToString(h.Sum(nil)), nil
}

func stringSlicesEqual(a, b []string) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i] != b[i] {
			return false
		}
	}
	return true
}

func verifyReplayPlan(binPath, workDir string, expected *planDocument) error {
	return verifyReplayPlanWithOptions(binPath, workDir, "", expected, nil)
}

func resolveReplayBinaryPath(binPath string) (string, error) {
	if hasWindowsDrivePrefix(binPath) && (len(binPath) < 3 || (binPath[2] != '\\' && binPath[2] != '/')) {
		return "", fmt.Errorf("drive-relative replay binary path %q is not permitted", binPath)
	}
	resolvedBin := binPath
	if strings.ContainsRune(binPath, filepath.Separator) || strings.ContainsRune(binPath, '/') || strings.ContainsRune(binPath, '\\') || hasWindowsDrivePrefix(binPath) {
		abs, err := filepath.Abs(binPath)
		if err != nil {
			return "", fmt.Errorf("resolve replay binary %q: %w", binPath, err)
		}
		resolvedBin = abs
		if runtime.GOOS == "windows" && filepath.Ext(resolvedBin) == "" {
			if _, statErr := os.Stat(resolvedBin); errors.Is(statErr, os.ErrNotExist) {
				if _, exeErr := os.Stat(resolvedBin + ".exe"); exeErr == nil {
					resolvedBin += ".exe"
				}
			}
		}
	} else {
		lp, err := exec.LookPath(binPath)
		if err != nil {
			return "", fmt.Errorf("locate replay binary %q: %w", binPath, err)
		}
		resolvedBin = lp
	}
	if evalBin, err := filepath.EvalSymlinks(resolvedBin); err == nil {
		resolvedBin = filepath.Clean(evalBin)
	}
	return resolvedBin, nil
}

func verifyReplayPlanWithOptions(binPath, workDir, expectedBinSHA string, expected *planDocument, stagedFiles map[string][]byte) error {
	resolvedBin, err := resolveReplayBinaryPath(binPath)
	if err != nil {
		return err
	}

	tmpDir, err := os.MkdirTemp("", "probatio-apply-replay-*")
	if err != nil {
		return err
	}
	defer os.RemoveAll(tmpDir)

	execBin := resolvedBin
	if expectedBinSHA != "" {
		stagedBin, err := stageVerifiedReplayBinary(resolvedBin, binPath, tmpDir, expectedBinSHA)
		if err != nil {
			return err
		}
		execBin = stagedBin
	}
	return runReplayInTempDir(context.Background(), execBin, binPath, workDir, tmpDir, expected, stagedFiles)
}

func verifyReplayPlansParallel(binPath, workDir, expectedBinSHA string, plans []*loadedPlan, stagedFiles map[string][]byte) error {
	if len(plans) == 0 {
		return nil
	}
	if len(plans) == 1 {
		if err := verifyReplayPlanWithOptions(binPath, workDir, expectedBinSHA, plans[0].doc, stagedFiles); err != nil {
			return fmt.Errorf("plan[0](%s) replay verification failed: %w", plans[0].path, err)
		}
		return nil
	}
	resolvedBin, err := resolveReplayBinaryPath(binPath)
	if err != nil {
		return fmt.Errorf("plan[0](%s) replay verification failed: %w", plans[0].path, err)
	}

	execBin := resolvedBin
	var binTmpDir string
	if expectedBinSHA != "" {
		binTmpDir, err = os.MkdirTemp("", "probatio-apply-replay-bin-*")
		if err != nil {
			return fmt.Errorf("plan[0](%s) replay verification failed: %w", plans[0].path, err)
		}
		// Remove binTmpDir only after all workers have exited (Windows locks running .exe).
		defer func() {
			for attempt := 0; attempt < 5; attempt++ {
				if rerr := os.RemoveAll(binTmpDir); rerr == nil {
					return
				}
				time.Sleep(time.Duration(attempt+1) * 20 * time.Millisecond)
			}
		}()
		stagedBin, serr := stageVerifiedReplayBinary(resolvedBin, binPath, binTmpDir, expectedBinSHA)
		if serr != nil {
			return fmt.Errorf("plan[0](%s) replay verification failed: %w", plans[0].path, serr)
		}
		execBin = stagedBin
	}

	workers := runtime.GOMAXPROCS(0)
	if workers < 1 {
		workers = 1
	}
	if workers > len(plans) {
		workers = len(plans)
	}

	planCtxs := make([]context.Context, len(plans))
	planCancels := make([]context.CancelFunc, len(plans))
	for i := range plans {
		planCtxs[i], planCancels[i] = context.WithCancel(context.Background())
	}
	defer func() {
		for _, c := range planCancels {
			c()
		}
	}()

	var mu sync.Mutex
	minFailedIdx := len(plans)
	errs := make([]error, len(plans))
	sem := make(chan struct{}, workers)

	var wg sync.WaitGroup
	for idx, lp := range plans {
		mu.Lock()
		skip := idx >= minFailedIdx
		mu.Unlock()
		if skip {
			break
		}
		sem <- struct{}{}
		wg.Add(1)
		go func(i int, p *loadedPlan) {
			defer wg.Done()
			defer func() { <-sem }()
			if planCtxs[i].Err() != nil {
				return
			}
			tmpDir, terr := os.MkdirTemp("", "probatio-apply-replay-*")
			if terr != nil {
				mu.Lock()
				errs[i] = terr
				if i < minFailedIdx {
					minFailedIdx = i
					for j := i + 1; j < len(planCancels); j++ {
						planCancels[j]()
					}
				}
				mu.Unlock()
				return
			}
			rerr := runReplayInTempDir(planCtxs[i], execBin, binPath, workDir, tmpDir, p.doc, stagedFiles)
			_ = os.RemoveAll(tmpDir)
			if rerr != nil {
				mu.Lock()
				errs[i] = rerr
				if i < minFailedIdx {
					minFailedIdx = i
					for j := i + 1; j < len(planCancels); j++ {
						planCancels[j]()
					}
				}
				mu.Unlock()
			}
		}(idx, lp)
	}
	wg.Wait()
	if minFailedIdx < len(plans) {
		return fmt.Errorf("plan[%d](%s) replay verification failed: %w", minFailedIdx, plans[minFailedIdx].path, errs[minFailedIdx])
	}
	return nil
}

func runReplayInTempDir(parentCtx context.Context, execBin, binPath, workDir, tmpDir string, expected *planDocument, stagedFiles map[string][]byte) error {
	replayWorkDir := filepath.Join(tmpDir, "work")
	if err := os.Mkdir(replayWorkDir, 0700); err != nil {
		return fmt.Errorf("create isolated replay work dir: %w", err)
	}
	for _, pf := range expected.Files {
		if err := validateCanonicalPlanPath(pf.File); err != nil {
			return fmt.Errorf("stage replay file %q: %w", pf.File, err)
		}
		relNative := filepath.FromSlash(pf.File)
		var data []byte
		if stagedFiles != nil {
			var ok bool
			data, ok = stagedFiles[pf.File]
			if !ok {
				return fmt.Errorf("missing verified snapshot for replay file %q", pf.File)
			}
		} else {
			var rerr error
			data, rerr = os.ReadFile(filepath.Join(workDir, relNative))
			if rerr != nil {
				return fmt.Errorf("read replay file %q: %w", pf.File, rerr)
			}
		}
		dst := filepath.Join(replayWorkDir, relNative)
		if err := os.MkdirAll(filepath.Dir(dst), 0700); err != nil {
			return fmt.Errorf("create staged parent dir for %q: %w", pf.File, err)
		}
		if err := os.WriteFile(dst, data, 0600); err != nil {
			return fmt.Errorf("stage replay file %q: %w", pf.File, err)
		}
	}

	tmpPlan := filepath.Join(tmpDir, "replay.json")
	args := []string{"--plan-out", tmpPlan}
	if len(expected.Args) > 0 {
		args = append(args, "--")
		args = append(args, expected.Args...)
	}
	ctx, cancel := context.WithTimeout(parentCtx, 30*time.Second)
	defer cancel()
	cmd := exec.CommandContext(ctx, execBin, args...)
	cmd.Dir = replayWorkDir
	cmd.Env = minimalReplayEnv(tmpDir)
	outBuf := &limitedBuffer{max: maxReplayOutputBytes}
	cmd.Stdout = outBuf
	cmd.Stderr = outBuf
	if err := cmd.Run(); err != nil {
		return fmt.Errorf("execute %s: %w: %s", binPath, err, outBuf.String())
	}
	raw, err := os.ReadFile(tmpPlan)
	if err != nil {
		return fmt.Errorf("read replayed plan: %w", err)
	}
	root, err := rt.ParseStrictJSON(raw)
	if err != nil {
		return fmt.Errorf("parse replayed strict JSON: %w", err)
	}
	actual, err := decodePlan(root)
	if err != nil {
		return fmt.Errorf("decode replayed plan: %w", err)
	}
	if actual.ManifestSHA256 != expected.ManifestSHA256 {
		return fmt.Errorf("manifest_sha256 mismatch (expected %q, replayed %q)", expected.ManifestSHA256, actual.ManifestSHA256)
	}
	if (expected.HasArgs || actual.HasArgs || len(actual.Args) > 0) && !stringSlicesEqual(expected.Args, actual.Args) {
		return fmt.Errorf("args mismatch (expected %v, replayed %v)", expected.Args, actual.Args)
	}
	if len(actual.Files) != len(expected.Files) {
		return fmt.Errorf("file snapshot count mismatch (expected %d, replayed %d)", len(expected.Files), len(actual.Files))
	}
	ef := append([]planFile(nil), expected.Files...)
	af := append([]planFile(nil), actual.Files...)
	sort.Slice(ef, func(i, j int) bool { return ef[i].Schema < ef[j].Schema })
	sort.Slice(af, func(i, j int) bool { return af[i].Schema < af[j].Schema })
	for i := range ef {
		if ef[i].Schema != af[i].Schema || normRelPath(ef[i].File) != normRelPath(af[i].File) || ef[i].SHA256 != af[i].SHA256 {
			return fmt.Errorf("file snapshot mismatch for schema %q", ef[i].Schema)
		}
	}
	if len(actual.Schemas) != len(expected.Schemas) {
		return fmt.Errorf("schema rule count mismatch (expected %d, replayed %d)", len(expected.Schemas), len(actual.Schemas))
	}
	for name, es := range expected.Schemas {
		as, ok := actual.Schemas[name]
		if !ok {
			return fmt.Errorf("replayed plan missing schema %q", name)
		}
		if reason := diffSchemaRule(as, es); reason != "" {
			return fmt.Errorf("schema %q mismatch: %s", name, reason)
		}
	}
	if len(actual.Plan) != len(expected.Plan) {
		return fmt.Errorf("op count mismatch (expected %d, replayed %d)", len(expected.Plan), len(actual.Plan))
	}
	for i := range expected.Plan {
		eo, ao := expected.Plan[i], actual.Plan[i]
		oldMismatch := eo.HasOld != ao.HasOld || (eo.HasOld && rt.CanonicalJSONKey([]byte(eo.OldJSON)) != rt.CanonicalJSONKey([]byte(ao.OldJSON)))
		newMismatch := eo.HasNew != ao.HasNew || (eo.HasNew && rt.CanonicalJSONKey([]byte(eo.NewJSON)) != rt.CanonicalJSONKey([]byte(ao.NewJSON)))
		if eo.Flow != ao.Flow || eo.Schema != ao.Schema || normRelPath(eo.File) != normRelPath(ao.File) ||
			eo.Op != ao.Op || eo.Key != ao.Key || eo.Dynamic != ao.Dynamic ||
			!sortedStringsEqual(eo.Allow, ao.Allow) || !stringSlicesEqual(eo.WitnessRefs, ao.WitnessRefs) ||
			oldMismatch || newMismatch || eo.Origin != ao.Origin {
			return fmt.Errorf("plan[%d] diverged from deterministic replay", i)
		}
	}
	if expected.HasReads || len(actual.Reads) > 0 {
		if !planReadsEqual(expected.Reads, actual.Reads) {
			return fmt.Errorf("reads diverged from deterministic replay (expected %d, replayed %d)", len(expected.Reads), len(actual.Reads))
		}
	}
	if len(actual.Witnesses) != len(expected.Witnesses) {
		return fmt.Errorf("witness count mismatch (expected %d, replayed %d)", len(expected.Witnesses), len(actual.Witnesses))
	}
	for i := range expected.Witnesses {
		if !planWitnessEqual(expected.Witnesses[i], actual.Witnesses[i]) {
			return fmt.Errorf("witness[%d] diverged from deterministic replay", i)
		}
	}
	return nil
}

func stageVerifiedReplayBinary(resolvedBin, binPath, tmpDir, expectedBinSHA string) (string, error) {
	src, err := os.Open(resolvedBin)
	if err != nil {
		return "", fmt.Errorf("hash replay binary %q: %w", binPath, err)
	}
	defer src.Close()
	fi, err := src.Stat()
	if err != nil {
		return "", fmt.Errorf("stat replay binary %q: %w", binPath, err)
	}
	if !fi.Mode().IsRegular() {
		return "", fmt.Errorf("replay binary %q is not a regular file", binPath)
	}
	copyName := "replay-bin"
	if runtime.GOOS == "windows" {
		ext := filepath.Ext(resolvedBin)
		if ext == "" {
			ext = ".exe"
		}
		copyName += ext
	}
	dstPath := filepath.Join(tmpDir, copyName)
	dst, err := os.OpenFile(dstPath, os.O_CREATE|os.O_EXCL|os.O_WRONLY, 0700)
	if err != nil {
		return "", fmt.Errorf("stage replay binary copy: %w", err)
	}
	h := sha256.New()
	_, copyErr := io.Copy(dst, io.TeeReader(src, h))
	var syncErr error
	if copyErr == nil {
		syncErr = dst.Sync()
		if errors.Is(syncErr, errors.ErrUnsupported) {
			syncErr = nil
		}
	}
	closeErr := dst.Close()
	if copyErr != nil {
		_ = os.Remove(dstPath)
		return "", fmt.Errorf("copy replay binary %q: %w", binPath, copyErr)
	}
	if syncErr != nil {
		_ = os.Remove(dstPath)
		return "", fmt.Errorf("sync replay binary copy: %w", syncErr)
	}
	if closeErr != nil {
		_ = os.Remove(dstPath)
		return "", fmt.Errorf("close replay binary copy: %w", closeErr)
	}
	actualSHA := hex.EncodeToString(h.Sum(nil))
	if actualSHA != expectedBinSHA {
		_ = os.Remove(dstPath)
		return "", fmt.Errorf("replay binary sha256 mismatch: expected %s, got %s", expectedBinSHA, actualSHA)
	}
	if runtime.GOOS != "windows" {
		if err := os.Chmod(dstPath, 0500); err != nil {
			_ = os.Remove(dstPath)
			return "", fmt.Errorf("chmod replay binary copy: %w", err)
		}
	}
	return dstPath, nil
}

func stringMapsEqual(a, b map[string]string) bool {
	if len(a) != len(b) {
		return false
	}
	for k, av := range a {
		bv, ok := b[k]
		if !ok || av != bv {
			return false
		}
	}
	return true
}

func planReadsEqual(a, b []rt.PlanRead) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i].Schema != b[i].Schema || normRelPath(a[i].File) != normRelPath(b[i].File) ||
			a[i].Key != b[i].Key || a[i].Missing != b[i].Missing || a[i].Value != b[i].Value {
			return false
		}
	}
	return true
}

func planWitnessEqual(a, b rt.PlanWitness) bool {
	return a.ID == b.ID &&
		a.Tag == b.Tag &&
		a.BoundKey == b.BoundKey &&
		a.Flow == b.Flow &&
		a.Proves == b.Proves &&
		a.Consumed == b.Consumed &&
		a.Scope == b.Scope &&
		stringMapsEqual(a.FileSHA256, b.FileSHA256) &&
		stringMapsEqual(a.Reads, b.Reads)
}

func minimalReplayEnv(tmpDir string) []string {
	var allow, fixed []string
	if runtime.GOOS == "windows" {
		allow = []string{"PATH", "SYSTEMROOT", "WINDIR", "COMSPEC", "PATHEXT"}
		fixed = []string{
			"TEMP=" + tmpDir,
			"TMP=" + tmpDir,
			"TZ=UTC",
		}
	} else {
		allow = []string{"PATH"}
		fixed = []string{
			"TMPDIR=" + tmpDir,
			"HOME=" + tmpDir,
			"TZ=UTC",
			"LC_ALL=C",
		}
	}
	env := make([]string, 0, len(allow)+len(fixed))
	for _, key := range allow {
		if val, ok := os.LookupEnv(key); ok {
			env = append(env, key+"="+val)
		}
	}
	env = append(env, fixed...)
	return env
}

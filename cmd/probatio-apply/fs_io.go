package main

import (
	"errors"
	"os"
	"path/filepath"
	"runtime"

	"probatio-ire/runtime/rt"
)

func canonicalPath(p string) (string, error) {
	abs, err := filepath.Abs(p)
	if err != nil {
		return "", err
	}
	resolved, err := filepath.EvalSymlinks(abs)
	if err != nil {
		return "", err
	}
	return filepath.Clean(resolved), nil
}

var (
	errUseRootCreateTemp = errors.New("use os.Root temp file creation")
	errUseRootRename     = errors.New("use os.Root rename")

	// Test seam hooks; by default they delegate directly to os.Root operations.
	createTempFn = func(dir, pattern string) (*os.File, error) {
		return nil, errUseRootCreateTemp
	}
	renameFileFn = func(oldpath, newpath string) error {
		return errUseRootRename
	}
)

func canonMapKey(p string) string { return rt.CanonMapKey(p) }

func splitAnchorAndSegments(absPath string) (string, []string, error) {
	return rt.SplitAnchorAndSegments(absPath)
}

func stepNoSymlinkRoot(start *os.Root, segs []string, display string) (*os.Root, error) {
	return rt.StepNoSymlinkRoot(start, segs, display)
}

func openNoSymlinkDirRoot(absDir, display string) (*os.Root, error) {
	return rt.OpenNoSymlinkDirRoot(absDir, display)
}

func openNoSymlinkParentRoot(absPath string) (*os.Root, string, error) {
	return rt.OpenNoSymlinkParentRoot(absPath)
}

func openNoSymlinkTargetInRoot(baseRoot *os.Root, canonBase, full, display string) (*os.Root, string, error) {
	return rt.OpenNoSymlinkTargetInRoot(baseRoot, canonBase, full, display)
}

func rejectLeafSymlink(root *os.Root, baseName, display string, mustExist bool) (os.FileInfo, error) {
	return rt.RejectLeafSymlink(root, baseName, display, mustExist)
}

func readFileNoSymlink(root *os.Root, baseName, display string) ([]byte, os.FileInfo, error) {
	return rt.ReadFileNoSymlink(root, baseName, display)
}

func createTempFileInRoot(root *os.Root, prefix, suffix string, perm os.FileMode) (*os.File, string, error) {
	return rt.CreateTempFileInRoot(root, prefix, suffix, perm)
}

func syncDirRoot(root *os.Root) { rt.SyncDirRoot(root) }

func writeAtomicInRoot(root *os.Root, dir, baseName, display string, data []byte, perm os.FileMode) error {
	if _, err := rt.RejectLeafSymlink(root, baseName, display, false); err != nil {
		return err
	}
	var tmpName string
	tmp, err := createTempFn(dir, ".probatio-apply-*.tmp")
	if err != nil {
		if !errors.Is(err, errUseRootCreateTemp) {
			return err
		}
		tmp, tmpName, err = rt.CreateTempFileInRoot(root, ".probatio-apply-", ".tmp", perm)
		if err != nil {
			return err
		}
	} else {
		tmpName = filepath.Base(tmp.Name())
	}
	removeTmp := func() {
		if rerr := root.Remove(tmpName); rerr != nil && !errors.Is(rerr, os.ErrNotExist) {
			_ = root.Chmod(tmpName, 0600)
			_ = root.Remove(tmpName)
		}
	}
	cleanup := func() {
		_ = tmp.Close()
		removeTmp()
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
		removeTmp()
		return err
	}
	if _, err := rt.RejectLeafSymlink(root, baseName, display, false); err != nil {
		removeTmp()
		return err
	}
	if err := renameFileFn(filepath.Join(dir, tmpName), filepath.Join(dir, baseName)); err != nil {
		if !errors.Is(err, errUseRootRename) {
			removeTmp()
			return err
		}
		if rerr := root.Rename(tmpName, baseName); rerr != nil {
			if runtime.GOOS == "windows" && errors.Is(rerr, os.ErrPermission) {
				if _, lerr := rt.RejectLeafSymlink(root, baseName, display, false); lerr == nil {
					_ = root.Chmod(baseName, 0600)
					if retryErr := root.Rename(tmpName, baseName); retryErr == nil {
						rt.SyncDirRoot(root)
						return nil
					}
				}
			}
			removeTmp()
			return rerr
		}
	}
	rt.SyncDirRoot(root)
	return nil
}

func writeAtomicSync(path string, data []byte, perm os.FileMode) error {
	abs, err := filepath.Abs(path)
	if err != nil {
		return err
	}
	root, baseName, err := rt.OpenNoSymlinkParentRoot(abs)
	if err != nil {
		return err
	}
	defer root.Close()
	return writeAtomicInRoot(root, filepath.Dir(abs), baseName, abs, data, perm)
}

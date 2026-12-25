//go:build windows

package smt

import (
	"context"
	"fmt"
	"io"
	"os"
	"os/exec"
	"runtime"
	"strings"
	"sync"
	"syscall"
	"unsafe"
)

const (
	winProcessQueryLimitedInformation = 0x1000
	winStillActive                    = 259
	winJobObjectExtendedLimitClass    = 9
	winJobObjectLimitKillOnJobClose   = 0x00002000

	winProcThreadAttributeHandleList = 0x00020002
	winProcThreadAttributeJobList    = 0x0002000D
	winExtendedStartupInfoPresent    = 0x00080000
	winCreateNoWindow                = 0x08000000
	winStartfUseStdHandles           = 0x00000100
	winHandleFlagInherit             = 0x00000001
	winInfinite                      = 0xFFFFFFFF
)

type winIOCounters struct {
	ReadOperationCount  uint64
	WriteOperationCount uint64
	OtherOperationCount uint64
	ReadTransferCount   uint64
	WriteTransferCount  uint64
	OtherTransferCount  uint64
}

type winJobObjectBasicLimitInfo struct {
	PerProcessUserTimeLimit int64
	PerJobUserTimeLimit     int64
	LimitFlags              uint32
	MinimumWorkingSetSize   uintptr
	MaximumWorkingSetSize   uintptr
	ActiveProcessLimit      uint32
	Affinity                uintptr
	PriorityClass           uint32
	SchedulingClass         uint32
}

type winJobObjectExtendedLimitInfo struct {
	BasicLimitInformation winJobObjectBasicLimitInfo
	IoInfo                winIOCounters
	ProcessMemoryLimit    uintptr
	JobMemoryLimit        uintptr
	PeakProcessMemoryUsed uintptr
	PeakJobMemoryUsed     uintptr
}

type winStartupInfoExW struct {
	StartupInfo   syscall.StartupInfo
	AttributeList *byte
}

var (
	kernel32DLL                        = syscall.NewLazyDLL("kernel32.dll")
	procCreateJobObjectW               = kernel32DLL.NewProc("CreateJobObjectW")
	procSetInformationJobObject        = kernel32DLL.NewProc("SetInformationJobObject")
	procTerminateJobObject             = kernel32DLL.NewProc("TerminateJobObject")
	procOpenProcess                    = kernel32DLL.NewProc("OpenProcess")
	procGetExitCodeProcess             = kernel32DLL.NewProc("GetExitCodeProcess")
	procInitializeProcThreadAttrList   = kernel32DLL.NewProc("InitializeProcThreadAttributeList")
	procUpdateProcThreadAttr           = kernel32DLL.NewProc("UpdateProcThreadAttribute")
	procDeleteProcThreadAttrList       = kernel32DLL.NewProc("DeleteProcThreadAttributeList")
	procCreateProcessW                 = kernel32DLL.NewProc("CreateProcessW")
	procSetHandleInformation           = kernel32DLL.NewProc("SetHandleInformation")
	procWaitForSingleObject            = kernel32DLL.NewProc("WaitForSingleObject")
	procTerminateProcess               = kernel32DLL.NewProc("TerminateProcess")
)

type managedPipeProc struct {
	PID    int
	Stdin  io.WriteCloser
	Stdout io.ReadCloser
	Wait   func() error
	Kill   func()
}

func newKillOnCloseJob() (syscall.Handle, error) {
	job, _, callErr := procCreateJobObjectW.Call(0, 0)
	if job == 0 {
		return 0, fmt.Errorf("CreateJobObjectW: %w", callErr)
	}
	jobHandle := syscall.Handle(job)
	var info winJobObjectExtendedLimitInfo
	info.BasicLimitInformation.LimitFlags = winJobObjectLimitKillOnJobClose
	r1, _, callErr := procSetInformationJobObject.Call(
		uintptr(jobHandle),
		uintptr(winJobObjectExtendedLimitClass),
		uintptr(unsafe.Pointer(&info)),
		unsafe.Sizeof(info),
	)
	if r1 == 0 {
		_ = syscall.CloseHandle(jobHandle)
		return 0, fmt.Errorf("SetInformationJobObject: %w", callErr)
	}
	return jobHandle, nil
}

func buildWinCmdLine(app string, args []string) string {
	parts := make([]string, 0, len(args)+1)
	parts = append(parts, syscall.EscapeArg(app))
	for _, a := range args {
		parts = append(parts, syscall.EscapeArg(a))
	}
	return strings.Join(parts, " ")
}

func spawnProcessInJob(bin string, args []string, dir string, stdinFile, stdoutFile, stderrFile *os.File) (procHandle, jobHandle syscall.Handle, pid int, err error) {
	resolved, err := exec.LookPath(bin)
	if err != nil {
		return 0, 0, 0, err
	}
	jobHandle, err = newKillOnCloseJob()
	if err != nil {
		return 0, 0, 0, err
	}

	childHandles := []syscall.Handle{
		syscall.Handle(stdinFile.Fd()),
		syscall.Handle(stdoutFile.Fd()),
		syscall.Handle(stderrFile.Fd()),
	}
	for _, h := range childHandles {
		r1, _, callErr := procSetHandleInformation.Call(uintptr(h), winHandleFlagInherit, winHandleFlagInherit)
		if r1 == 0 {
			_ = syscall.CloseHandle(jobHandle)
			return 0, 0, 0, fmt.Errorf("SetHandleInformation: %w", callErr)
		}
	}

	var attrSize uintptr
	_, _, _ = procInitializeProcThreadAttrList.Call(0, 2, 0, uintptr(unsafe.Pointer(&attrSize)))
	if attrSize == 0 {
		_ = syscall.CloseHandle(jobHandle)
		return 0, 0, 0, fmt.Errorf("InitializeProcThreadAttributeList size probe returned 0")
	}
	attrBuf := make([]byte, attrSize)
	r1, _, callErr := procInitializeProcThreadAttrList.Call(uintptr(unsafe.Pointer(&attrBuf[0])), 2, 0, uintptr(unsafe.Pointer(&attrSize)))
	if r1 == 0 {
		_ = syscall.CloseHandle(jobHandle)
		return 0, 0, 0, fmt.Errorf("InitializeProcThreadAttributeList: %w", callErr)
	}
	defer procDeleteProcThreadAttrList.Call(uintptr(unsafe.Pointer(&attrBuf[0])))

	jobHandles := []syscall.Handle{jobHandle}
	r1, _, callErr = procUpdateProcThreadAttr.Call(
		uintptr(unsafe.Pointer(&attrBuf[0])),
		0,
		winProcThreadAttributeJobList,
		uintptr(unsafe.Pointer(&jobHandles[0])),
		uintptr(len(jobHandles))*unsafe.Sizeof(jobHandles[0]),
		0,
		0,
	)
	if r1 == 0 {
		_ = syscall.CloseHandle(jobHandle)
		return 0, 0, 0, fmt.Errorf("UpdateProcThreadAttribute(JOB_LIST): %w", callErr)
	}

	r1, _, callErr = procUpdateProcThreadAttr.Call(
		uintptr(unsafe.Pointer(&attrBuf[0])),
		0,
		winProcThreadAttributeHandleList,
		uintptr(unsafe.Pointer(&childHandles[0])),
		uintptr(len(childHandles))*unsafe.Sizeof(childHandles[0]),
		0,
		0,
	)
	if r1 == 0 {
		_ = syscall.CloseHandle(jobHandle)
		return 0, 0, 0, fmt.Errorf("UpdateProcThreadAttribute(HANDLE_LIST): %w", callErr)
	}

	appUTF16, err := syscall.UTF16PtrFromString(resolved)
	if err != nil {
		_ = syscall.CloseHandle(jobHandle)
		return 0, 0, 0, err
	}
	cmdUTF16, err := syscall.UTF16FromString(buildWinCmdLine(resolved, args))
	if err != nil {
		_ = syscall.CloseHandle(jobHandle)
		return 0, 0, 0, err
	}
	var dirUTF16 *uint16
	if dir != "" {
		dirUTF16, err = syscall.UTF16PtrFromString(dir)
		if err != nil {
			_ = syscall.CloseHandle(jobHandle)
			return 0, 0, 0, err
		}
	}

	var si winStartupInfoExW
	si.StartupInfo.Cb = uint32(unsafe.Sizeof(si))
	si.StartupInfo.Flags = winStartfUseStdHandles
	si.StartupInfo.StdInput = childHandles[0]
	si.StartupInfo.StdOutput = childHandles[1]
	si.StartupInfo.StdErr = childHandles[2]
	si.AttributeList = &attrBuf[0]

	var pi syscall.ProcessInformation
	flags := uint32(winExtendedStartupInfoPresent | winCreateNoWindow)
	r1, _, callErr = procCreateProcessW.Call(
		uintptr(unsafe.Pointer(appUTF16)),
		uintptr(unsafe.Pointer(&cmdUTF16[0])),
		0,
		0,
		1, // bInheritHandles = TRUE (restricted to HANDLE_LIST)
		uintptr(flags),
		0, // inherit parent environment
		uintptr(unsafe.Pointer(dirUTF16)),
		uintptr(unsafe.Pointer(&si.StartupInfo)),
		uintptr(unsafe.Pointer(&pi)),
	)
	runtime.KeepAlive(jobHandles)
	runtime.KeepAlive(childHandles)
	runtime.KeepAlive(attrBuf)
	runtime.KeepAlive(appUTF16)
	runtime.KeepAlive(cmdUTF16)
	runtime.KeepAlive(dirUTF16)
	runtime.KeepAlive(&si)
	runtime.KeepAlive(stdinFile)
	runtime.KeepAlive(stdoutFile)
	runtime.KeepAlive(stderrFile)

	if r1 == 0 {
		_ = syscall.CloseHandle(jobHandle)
		return 0, 0, 0, fmt.Errorf("CreateProcessW %q: %w", resolved, callErr)
	}
	_ = syscall.CloseHandle(pi.Thread)
	return pi.Process, jobHandle, int(pi.ProcessId), nil
}

func waitWinProcess(procHandle syscall.Handle) error {
	_, _, _ = procWaitForSingleObject.Call(uintptr(procHandle), winInfinite)
	var code uint32
	r1, _, callErr := procGetExitCodeProcess.Call(uintptr(procHandle), uintptr(unsafe.Pointer(&code)))
	if r1 == 0 {
		return fmt.Errorf("GetExitCodeProcess: %w", callErr)
	}
	if code != 0 {
		return fmt.Errorf("exit status %d", code)
	}
	return nil
}

func terminateWinJob(procHandle, jobHandle syscall.Handle, mu *sync.Mutex, closed *bool) {
	mu.Lock()
	defer mu.Unlock()
	if *closed {
		return
	}
	if jobHandle != 0 {
		_, _, _ = procTerminateJobObject.Call(uintptr(jobHandle), 1)
	}
	if procHandle != 0 {
		_, _, _ = procTerminateProcess.Call(uintptr(procHandle), 1)
	}
}

func closeWinHandles(procHandle, jobHandle syscall.Handle, mu *sync.Mutex, closed *bool) {
	mu.Lock()
	defer mu.Unlock()
	if *closed {
		return
	}
	*closed = true
	if jobHandle != 0 {
		_ = syscall.CloseHandle(jobHandle)
	}
	if procHandle != 0 {
		_ = syscall.CloseHandle(procHandle)
	}
}

func startManagedPipeProcess(bin string, args []string, dir string, stderr io.Writer) (*managedPipeProc, error) {
	inR, inW, err := os.Pipe()
	if err != nil {
		return nil, err
	}
	outR, outW, err := os.Pipe()
	if err != nil {
		_ = inR.Close()
		_ = inW.Close()
		return nil, err
	}
	errR, errW, err := os.Pipe()
	if err != nil {
		_ = inR.Close()
		_ = inW.Close()
		_ = outR.Close()
		_ = outW.Close()
		return nil, err
	}

	procH, jobH, pid, err := spawnProcessInJob(bin, args, dir, inR, outW, errW)
	_ = inR.Close()
	_ = outW.Close()
	_ = errW.Close()
	if err != nil {
		_ = inW.Close()
		_ = outR.Close()
		_ = errR.Close()
		return nil, err
	}

	var errWG sync.WaitGroup
	errWG.Add(1)
	go func() {
		defer errWG.Done()
		if stderr != nil {
			_, _ = io.Copy(stderr, errR)
		} else {
			_, _ = io.Copy(io.Discard, errR)
		}
		_ = errR.Close()
	}()

	var handleMu sync.Mutex
	var closed bool
	var waitOnce sync.Once
	var waitErr error
	return &managedPipeProc{
		PID:    pid,
		Stdin:  inW,
		Stdout: outR,
		Kill: func() {
			terminateWinJob(procH, jobH, &handleMu, &closed)
		},
		Wait: func() error {
			waitOnce.Do(func() {
				waitErr = waitWinProcess(procH)
				closeWinHandles(procH, jobH, &handleMu, &closed)
				errWG.Wait()
			})
			return waitErr
		},
	}, nil
}

func runManagedProcess(ctx context.Context, bin string, args []string, dir string, stdin io.Reader, stdout, stderr io.Writer) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	inR, inW, err := os.Pipe()
	if err != nil {
		return err
	}
	outR, outW, err := os.Pipe()
	if err != nil {
		_ = inR.Close()
		_ = inW.Close()
		return err
	}
	errR, errW, err := os.Pipe()
	if err != nil {
		_ = inR.Close()
		_ = inW.Close()
		_ = outR.Close()
		_ = outW.Close()
		return err
	}

	procH, jobH, _, err := spawnProcessInJob(bin, args, dir, inR, outW, errW)
	_ = inR.Close()
	_ = outW.Close()
	_ = errW.Close()
	if err != nil {
		_ = inW.Close()
		_ = outR.Close()
		_ = errR.Close()
		return err
	}

	var ioWG sync.WaitGroup
	ioWG.Add(2)
	go func() {
		defer ioWG.Done()
		if stdout != nil {
			_, _ = io.Copy(stdout, outR)
		} else {
			_, _ = io.Copy(io.Discard, outR)
		}
		_ = outR.Close()
	}()
	go func() {
		defer ioWG.Done()
		if stderr != nil {
			_, _ = io.Copy(stderr, errR)
		} else {
			_, _ = io.Copy(io.Discard, errR)
		}
		_ = errR.Close()
	}()
	if stdin != nil {
		go func() {
			_, _ = io.Copy(inW, stdin)
			_ = inW.Close()
		}()
	} else {
		_ = inW.Close()
	}

	var handleMu sync.Mutex
	var closed bool
	done := make(chan struct{})
	go func() {
		select {
		case <-ctx.Done():
			terminateWinJob(procH, jobH, &handleMu, &closed)
		case <-done:
		}
	}()

	waitErr := waitWinProcess(procH)
	close(done)
	_ = inW.Close()
	closeWinHandles(procH, jobH, &handleMu, &closed)
	ioWG.Wait()
	if ctx.Err() != nil {
		return ctx.Err()
	}
	return waitErr
}

func solverProcessGone(pid int) error {
	if pid <= 0 {
		return nil
	}
	h, _, _ := procOpenProcess.Call(uintptr(winProcessQueryLimitedInformation), 0, uintptr(uint32(pid)))
	if h == 0 {
		return nil
	}
	defer func() { _ = syscall.CloseHandle(syscall.Handle(h)) }()
	var code uint32
	r1, _, _ := procGetExitCodeProcess.Call(h, uintptr(unsafe.Pointer(&code)))
	if r1 != 0 && code == winStillActive {
		return fmt.Errorf("process %d is still alive", pid)
	}
	return nil
}

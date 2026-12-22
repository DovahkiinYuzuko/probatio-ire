//go:build windows

package smt

import (
	"fmt"
	"os/exec"
	"sync"
	"syscall"
	"unsafe"
)

const (
	winProcessTerminate               = 0x0001
	winProcessSetQuota                = 0x0100
	winProcessQueryLimitedInformation = 0x1000
	winStillActive                    = 259
	winJobObjectExtendedLimitClass    = 9
	winJobObjectLimitKillOnJobClose   = 0x00002000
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

var (
	kernel32DLL                 = syscall.NewLazyDLL("kernel32.dll")
	procCreateJobObjectW        = kernel32DLL.NewProc("CreateJobObjectW")
	procSetInformationJobObject = kernel32DLL.NewProc("SetInformationJobObject")
	procAssignProcessToJobObj   = kernel32DLL.NewProc("AssignProcessToJobObject")
	procTerminateJobObject      = kernel32DLL.NewProc("TerminateJobObject")
	procOpenProcess             = kernel32DLL.NewProc("OpenProcess")
	procGetExitCodeProcess      = kernel32DLL.NewProc("GetExitCodeProcess")

	solverJobsMu sync.Mutex
	solverJobs   = make(map[int]syscall.Handle)
)

func setSolverProcAttr(_ *exec.Cmd) {}

// attachSolverJob binds a newly started solver process into a Windows Job Object
// configured with JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE so killing or closing the
// job terminates grandchild processes (such as python.exe spawned by pyz3shim).
func attachSolverJob(cmd *exec.Cmd) func() {
	if cmd == nil || cmd.Process == nil || cmd.Process.Pid <= 0 {
		return func() {}
	}
	pid := cmd.Process.Pid

	job, _, _ := procCreateJobObjectW.Call(0, 0)
	if job == 0 {
		return func() {}
	}
	jobHandle := syscall.Handle(job)

	var info winJobObjectExtendedLimitInfo
	info.BasicLimitInformation.LimitFlags = winJobObjectLimitKillOnJobClose
	r1, _, _ := procSetInformationJobObject.Call(
		uintptr(jobHandle),
		uintptr(winJobObjectExtendedLimitClass),
		uintptr(unsafe.Pointer(&info)),
		unsafe.Sizeof(info),
	)
	if r1 == 0 {
		_ = syscall.CloseHandle(jobHandle)
		return func() {}
	}

	procHandleRaw, _, _ := procOpenProcess.Call(
		uintptr(winProcessSetQuota|winProcessTerminate),
		0,
		uintptr(uint32(pid)),
	)
	if procHandleRaw == 0 {
		_ = syscall.CloseHandle(jobHandle)
		return func() {}
	}
	procHandle := syscall.Handle(procHandleRaw)
	assigned, _, _ := procAssignProcessToJobObj.Call(uintptr(jobHandle), uintptr(procHandle))
	_ = syscall.CloseHandle(procHandle)
	if assigned == 0 {
		_ = syscall.CloseHandle(jobHandle)
		return func() {}
	}

	solverJobsMu.Lock()
	solverJobs[pid] = jobHandle
	solverJobsMu.Unlock()

	var once sync.Once
	return func() {
		once.Do(func() {
			solverJobsMu.Lock()
			h, ok := solverJobs[pid]
			if ok && h == jobHandle {
				delete(solverJobs, pid)
			}
			solverJobsMu.Unlock()
			if ok && h == jobHandle {
				_ = syscall.CloseHandle(h)
			}
		})
	}
}

func killProcessTree(cmd *exec.Cmd) {
	if cmd == nil || cmd.Process == nil {
		return
	}
	pid := cmd.Process.Pid
	if pid > 0 {
		solverJobsMu.Lock()
		job, ok := solverJobs[pid]
		if ok {
			delete(solverJobs, pid)
		}
		solverJobsMu.Unlock()
		if ok && job != 0 {
			_, _, _ = procTerminateJobObject.Call(uintptr(job), 1)
			_ = syscall.CloseHandle(job)
		}
	}
	_ = cmd.Process.Kill()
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

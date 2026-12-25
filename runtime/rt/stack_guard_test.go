package rt

import "sync/atomic"

var stackGuardSink atomic.Uint32

//go:noinline
func touchStackForWindowsSEH(depth int) byte {
	var buf [512]byte
	buf[0] = byte(depth)
	if depth <= 1 {
		return buf[0]
	}
	return buf[0] ^ touchStackForWindowsSEH(depth-1)
}

// withPreGrownStack expands the current goroutine's stack well past Go's 8 KiB
// initial allocation before running fn. On Windows Server 2025 with Go 1.27
// (golang/go#84173, #81238), dispatching a hardware nil-pointer exception near
// the bottom of a small goroutine stack can place the OS exception context
// below stack.lo and fatally abort the runtime before recover() executes.
func withPreGrownStack(fn func()) {
	stackGuardSink.Add(uint32(touchStackForWindowsSEH(128)))
	fn()
}

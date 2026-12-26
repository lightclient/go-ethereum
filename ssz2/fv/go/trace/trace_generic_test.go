//go:build !amd64 || purego || !gc

package ssz2

func setAVX2(bool) (restore func())             { return func() {} }
func traceX4(tr *tracer, seed uint64, own bool) {}

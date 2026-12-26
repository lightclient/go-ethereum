//go:build amd64 && !purego && gc

package ssz2

import "fmt"

func setAVX2(on bool) (restore func()) {
	old := useAVX2
	if on && !old {
		panic("no AVX2")
	}
	useAVX2 = on
	return func() { useAVX2 = old }
}

// traceX4 runs the assembly on a random state, with the round constants of the package or random ones.
func traceX4(tr *tracer, seed uint64, own bool) {
	tr.emit("x4", fmt.Sprintf("%d %d", seed, b2i(own)), func() string {
		var (
			a  [25][4]uint64
			rc [24]uint64
			g  = rng{seed}
		)
		for i := range a {
			for j := range a[i] {
				a[i][j] = g.u64()
			}
		}
		for i := range rc {
			rc[i] = g.u64()
		}
		if own {
			rc = roundConstants
		}
		keccakF1600x4(&a, &rc)
		h := uint64(fnvInit)
		for i := range a {
			for j := range a[i] {
				var b [8]byte
				for k := range b {
					b[k] = byte(a[i][j] >> (8 * k))
				}
				h = fnv(h, b[:])
			}
		}
		return fmt.Sprintf("%x %s", h, u64s(a[0][0], a[7][1], a[13][2], a[24][3]))
	})
}

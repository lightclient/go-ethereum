//go:build amd64 && !purego && gc

package ssz2

func DiffUseAVX2(enabled bool) (restore func()) {
	previous := useAVX2
	useAVX2 = enabled
	return func() { useAVX2 = previous }
}

func DiffHashPairs(nodes []Root, n int, enabled bool) {
	restore := DiffUseAVX2(enabled)
	defer restore()
	hashPairs(nodes[:n], nodes[:2*n])
}

func DiffKeccakF1600x4(a *[25][4]uint64) { keccakF1600x4(a, &roundConstants) }

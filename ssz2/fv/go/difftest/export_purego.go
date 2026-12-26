//go:build !amd64 || purego || !gc

package ssz2

func DiffUseAVX2(bool) (restore func()) { return func() {} }

func DiffHashPairs(nodes []Root, n int, _ bool) {
	hashPairs(nodes[:n], nodes[:2*n])
}

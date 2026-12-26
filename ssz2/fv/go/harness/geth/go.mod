// The two packages of go-ethereum that the harness links, at commit
// 5a467b0c044e568d6edac758db1d6c5ecafbc9c8 (branch hegota-devnet-2), with the module
// path of go-ethereum so that the linker gives them the symbol names of geth.
module github.com/ethereum/go-ethereum

go 1.25.0

require (
	github.com/holiman/uint256 v1.3.2
	golang.org/x/sys v0.47.0
)

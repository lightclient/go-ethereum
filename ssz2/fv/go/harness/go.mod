module fvssz2harness

go 1.26.0

require github.com/ethereum/go-ethereum v0.0.0

require (
	github.com/holiman/uint256 v1.3.2 // indirect
	golang.org/x/sys v0.47.0 // indirect
)

replace github.com/ethereum/go-ethereum => ./geth

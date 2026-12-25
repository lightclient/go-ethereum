// Copyright 2026 The go-ethereum Authors
// This file is part of the go-ethereum library.
//
// The go-ethereum library is free software: you can redistribute it and/or modify
// it under the terms of the GNU Lesser General Public License as published by
// the Free Software Foundation, either version 3 of the License, or
// (at your option) any later version.
//
// The go-ethereum library is distributed in the hope that it will be useful,
// but WITHOUT ANY WARRANTY; without even the implied warranty of
// MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
// GNU Lesser General Public License for more details.
//
// You should have received a copy of the GNU Lesser General Public License
// along with the go-ethereum library. If not, see <http://www.gnu.org/licenses/>.

package ssz2_test

import (
	"os/exec"
	"strings"
	"testing"
)

// TestNoCopy checks that vet rejects the value call that silently fills a copy.
func TestNoCopy(t *testing.T) {
	output, err := exec.Command("go", "vet", "./testdata/copylock").CombinedOutput()
	if err == nil {
		t.Fatal("go vet accepted a list passed by value")
	}
	if !strings.Contains(string(output), "passes lock by value") {
		t.Fatalf("go vet failed for another reason: %v\n%s", err, output)
	}
}

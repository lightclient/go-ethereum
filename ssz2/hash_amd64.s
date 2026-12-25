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

//go:build amd64 && !purego && gc

#include "textflag.h"

// Lane (x, y) of the four states is the vector x+5*y.

// Parity of the columns.
#define C0 Y0
#define C1 Y1
#define C2 Y2
#define C3 Y3
#define C4 Y4

// What theta adds to the columns.
#define D0 Y5
#define D1 Y6
#define D2 Y7
#define D3 Y8
#define D4 Y9

// A row of the state after theta, rho and pi.
#define B0 Y10
#define B1 Y11
#define B2 Y12
#define B3 Y13
#define B4 Y14

#define TMP Y15

// PARITY sets C to the parity of column x.
#define PARITY(in, x, C) \
	VMOVDQU (32*(x+0))(in), C;     \
	VPXOR   (32*(x+5))(in), C, C;  \
	VPXOR   (32*(x+10))(in), C, C; \
	VPXOR   (32*(x+15))(in), C, C; \
	VPXOR   (32*(x+20))(in), C, C

// THETA sets D to left ^ rotl(right, 1).
#define THETA(left, right, D) \
	VPADDQ right, right, TMP; \
	VPSRLQ $63, right, D;     \
	VPOR   TMP, D, D;         \
	VPXOR  left, D, D

// LANE sets B to rotl(in[i] ^ D, n).
#define LANE(in, i, D, n, B) \
	VPXOR  (32*i)(in), D, B; \
	VPSLLQ $n, B, TMP;       \
	VPSRLQ $(64-n), B, B;    \
	VPOR   TMP, B, B

// CHI sets E and out[i] to Ba ^ (^Bb & Bc).
#define CHI(out, i, Ba, Bb, Bc, E) \
	VPANDN  Bc, Bb, E;   \
	VPXOR   Ba, E, E;    \
	VMOVDQU E, (32*(i))(out)

// ROW applies chi to a row other than the first one, and adds it to the parity.
#define ROW(out, i) \
	CHI(out, i+0, B0, B1, B2, TMP); \
	VPXOR TMP, C0, C0;              \
	CHI(out, i+1, B1, B2, B3, TMP); \
	VPXOR TMP, C1, C1;              \
	CHI(out, i+2, B2, B3, B4, TMP); \
	VPXOR TMP, C2, C2;              \
	CHI(out, i+3, B3, B4, B0, TMP); \
	VPXOR TMP, C3, C3;              \
	CHI(out, i+4, B4, B0, B1, TMP); \
	VPXOR TMP, C4, C4

// ROUND computes out from in. It expects the parity of in, and leaves that of out.
#define ROUND(in, out, rc) \
	THETA(C4, C1, D0);             \
	THETA(C0, C2, D1);             \
	THETA(C1, C3, D2);             \
	THETA(C2, C4, D3);             \
	THETA(C3, C0, D4);             \
	                               \
	VPXOR (in), D0, B0;            \
	LANE(in, 6, D1, 44, B1);       \
	LANE(in, 12, D2, 43, B2);      \
	LANE(in, 18, D3, 21, B3);      \
	LANE(in, 24, D4, 14, B4);      \
	CHI(out, 0, B0, B1, B2, C0);   \
	CHI(out, 1, B1, B2, B3, C1);   \
	CHI(out, 2, B2, B3, B4, C2);   \
	CHI(out, 3, B3, B4, B0, C3);   \
	CHI(out, 4, B4, B0, B1, C4);   \
	VPBROADCASTQ rc, TMP;          \
	VPXOR        TMP, C0, C0;      \
	VMOVDQU      C0, (out);        \
	                               \
	LANE(in, 3, D3, 28, B0);       \
	LANE(in, 9, D4, 20, B1);       \
	LANE(in, 10, D0, 3, B2);       \
	LANE(in, 16, D1, 45, B3);      \
	LANE(in, 22, D2, 61, B4);      \
	ROW(out, 5);                   \
	                               \
	LANE(in, 1, D1, 1, B0);        \
	LANE(in, 7, D2, 6, B1);        \
	LANE(in, 13, D3, 25, B2);      \
	LANE(in, 19, D4, 8, B3);       \
	LANE(in, 20, D0, 18, B4);      \
	ROW(out, 10);                  \
	                               \
	LANE(in, 4, D4, 27, B0);       \
	LANE(in, 5, D0, 36, B1);       \
	LANE(in, 11, D1, 10, B2);      \
	LANE(in, 17, D2, 15, B3);      \
	LANE(in, 23, D3, 56, B4);      \
	ROW(out, 15);                  \
	                               \
	LANE(in, 2, D2, 62, B0);       \
	LANE(in, 8, D3, 55, B1);       \
	LANE(in, 14, D4, 39, B2);      \
	LANE(in, 15, D0, 41, B3);      \
	LANE(in, 21, D1, 2, B4);       \
	ROW(out, 20)

// func keccakF1600x4(a *[25][4]uint64, rc *[24]uint64)
TEXT ·keccakF1600x4(SB), 0, $800-16
	MOVQ a+0(FP), SI
	MOVQ rc+8(FP), BX
	LEAQ (SP), DI
	MOVQ $12, CX

	PARITY(SI, 0, C0)
	PARITY(SI, 1, C1)
	PARITY(SI, 2, C2)
	PARITY(SI, 3, C3)
	PARITY(SI, 4, C4)

loop:
	ROUND(SI, DI, (BX))
	ROUND(DI, SI, 8(BX))
	ADDQ $16, BX
	DECQ CX
	JNE  loop

	VZEROUPPER
	RET

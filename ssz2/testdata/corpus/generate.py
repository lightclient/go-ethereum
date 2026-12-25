#!/usr/bin/env python3
"""Generates the ssz2 reference corpus (format v1, read by corpus_test.go).

No public SSZ library implements the SHAKE256/320 profile of EIP-8526 yet
(remerkleable v0.1.33 has `Hasher.sha256` and `Hasher.keccak256` only, with
32-byte chunks). The roots of the corpus therefore come from a deliberately
naive transcription of the specifications in this file (`hash_tree_root`
below: simple-serialize.md, EIP-7495, EIP-7916, EIP-8016, EIP-8526). It works
on the TYPE and VALUE descriptors of the corpus format and is parametrized by
a profile (hash function, BYTES_PER_CHUNK). It is trusted because of two
checks, both of which must pass before anything is written:

  A. profile shake256_320/40 against the EIPs: every expected root of the
     "Test Cases" of EIP-8526 (all tables and the further values), both
     signing hashes of EIP-6493, and for every EIP-8141 / EIP-8250 vector of
     EIPs PR 12845 txRoot, proofsRoot, proofRoots, signingPreimage,
     wideSigHash, sigHash, txHash, payloadHash (the first 32 bytes of txRoot)
     and receiptRoot, with the "Merkleization" types of EIP-8141 written as
     generic descriptors. In addition `payload_root` of the EIP's own
     library-free `frame_tx_hashes.py` must equal the transcription's payload
     root for every random `Transaction` of the corpus.
  B. profile sha256/32 against the reference library: every case of the
     corpus (same type, same value) is built through remerkleable v0.1.33
     (tag v0.1.33, commit d78c49f49ed93d5797755402d2b701b1823fd39f) with its
     default SHA-256 hasher, and the library root must equal the 32-byte root
     of the transcription. A case the library cannot build is counted and
     listed; it stays only if an EIP-8526 test vector covers its kind.

B validates the structure logic case by case, A the 40-byte parametrization.

Run (Python 3.12 or newer; developed with CPython 3.14.3):

    mkdir -p /tmp/hd2-corpus
    cp -r <specs>/remerkleable /tmp/hd2-corpus/remerkleable
    uv venv /tmp/hd2-corpus/venv
    uv pip install --python /tmp/hd2-corpus/venv/bin/python /tmp/hd2-corpus/remerkleable
    /tmp/hd2-corpus/venv/bin/python -B ssz2/testdata/corpus/generate.py [--specs <specs>] [--out DIR]

`<specs>` is the frozen spec bundle (default
/root/frames/reports/hd2-2026-12-24/specs); check A reads the vectors and
`frame_tx_hashes.py` from `<specs>/ssz-pr-12845/` (`--frame-tx-hashes FILE`
names another copy of the latter). The output directory defaults to the
directory of this script. `--no-crosscheck` skips check B, so the corpus can
be regenerated with any python3 and no library; the default requires B.

The committed corpus is a subset of these cases. It has all cases of the
EIP-8141 vectors. Of the others, from the smallest to the largest one, it has
those with a feature that no smaller case has, so that every feature of all
cases is covered. The features of a case (`features` below) are, for each value
in it, the kind of its type together with that of the type it is a part of, and
the class of every number that decides the shape of its tree: the number of
chunks, how full the last one is, the depth for the limit, the distance from the
limit, the number of fields, active_fields and options, and the selector. The
class of a number is the edge that it is at most 1 away from, with the distance,
or the interval between two edges. The edges for chunks are the ends of the
binary trees of a progressive tree, and powers of two.

`--full` writes all cases. Extended corpora for differential runs outside the
repository take that and `--seed N` (every random choice derives from it; a
non-default seed appends `@N` to each case name), `--random-cases N`,
`--eip8141-cases N` (transactions, and as many receipts) and `--families a,b,c`
(only these files are generated, checked and written). Without these options
the output is the committed corpus.

The run is deterministic (fixed SEED; no clock, no environment): two runs
write byte-identical files. Files written, one per family:

    basic.json                   uintN and boolean at the top level
    bytes.json                   byte vectors, byte lists, progressive byte lists
    uints.json                   vectors, lists, progressive lists of uint16..uint256 and boolean
    bits.json                    bitvectors, bitlists, progressive bitlists
    containers.json              containers, 1 to 9 fields, nested
    progressive_containers.json  EIP-7495 progressive containers
    unions.json                  unions and EIP-8016 compatible unions
    composite_sequences.json     vectors, lists, progressive lists of composite elements
    eip8141.json                 EIP-8141 Transaction and Receipt objects, and the EIP vectors
    random.json                  seeded random types (depth <= 4) with random values
"""

import argparse
import hashlib
import importlib.metadata
import importlib.util
import json
import os
import sys
from random import Random

LIB_VERSION = '0.1.33'
LIB_COMMIT = 'd78c49f49ed93d5797755402d2b701b1823fd39f'
GENERATOR = (f'EIP-8526 spec transcription, cross-checked against remerkleable v{LIB_VERSION} '
             f'({LIB_COMMIT[:7]}) in the SHA-256 profile')
FORMAT = 1
DEFAULT_SEED = 8526
SEED = DEFAULT_SEED  # --seed
RANDOM_CASES = 2000  # --random-cases
EIP8141_CASES = 150  # --eip8141-cases: random transactions, and as many random receipts
CHUNK = 40  # BYTES_PER_CHUNK of the corpus profile; here only used to pick boundary lengths
DEFAULT_SPECS = '/root/frames/reports/hd2-2026-12-24/specs'

# ---------------------------------------------------------------------------
# TYPE descriptors
# ---------------------------------------------------------------------------


def U(bits):
    return {'kind': 'uint', 'bits': bits}


U8, U16, U32, U64, U128, U256 = (U(b) for b in (8, 16, 32, 64, 128, 256))
BOOL = {'kind': 'boolean'}
PBL = {'kind': 'progressive_bitlist'}


def VEC(elem, length):
    return {'kind': 'vector', 'elem': elem, 'length': length}


def LST(elem, limit):
    return {'kind': 'list', 'elem': elem, 'limit': limit}


def PL(elem):
    return {'kind': 'progressive_list', 'elem': elem}


def BV(length):
    return {'kind': 'bitvector', 'length': length}


def BL(limit):
    return {'kind': 'bitlist', 'limit': limit}


def _fields(fields):
    return [{'name': name, 'type': typ} for name, typ in fields]


def CON(*fields):
    """CON(('a', U64), ...) or CON(U64, ...) with the names f0, f1, ..."""
    if fields and not isinstance(fields[0], tuple):
        fields = [(f'f{i}', typ) for i, typ in enumerate(fields)]
    return {'kind': 'container', 'fields': _fields(fields)}


def PC(active_fields, *fields):
    if fields and not isinstance(fields[0], tuple):
        fields = [(f'f{i}', typ) for i, typ in enumerate(fields)]
    assert sum(active_fields) == len(fields)
    return {'kind': 'progressive_container', 'active_fields': list(active_fields), 'fields': _fields(fields)}


def UN(*options):
    return {'kind': 'union', 'options': list(options)}


def CU(options):
    return {'kind': 'compatible_union', 'options': {str(sel): typ for sel, typ in options.items()}}


PBYTES = PL(U8)
UINT_BITS = (8, 16, 32, 64, 128, 256)


def is_bytes(t):
    return t['kind'] in ('vector', 'list', 'progressive_list') and t['elem'] == U8


def is_basic(t):
    return t['kind'] in ('uint', 'boolean')


# ---------------------------------------------------------------------------
# Spec transcription: hash_tree_root on descriptors, for a profile
# ---------------------------------------------------------------------------


class Profile:
    """A hash function with its BYTES_PER_CHUNK (EIP-8526 "Hash functions")."""

    def __init__(self, name, hash_function, bytes_per_chunk):
        self.name = name
        self.hash_function = hash_function
        self.bytes_per_chunk = bytes_per_chunk
        self.zero_roots = [bytes(bytes_per_chunk)]  # by depth: roots of trees of 2**depth zeroed chunks
        self.trace = None  # when a set: every node that passes through `hash`

    def hash(self, a, b):
        """`hash(a, b)` of EIP-7916 and EIP-8526: right-pad each to BYTES_PER_CHUNK and hash a + b."""
        assert len(a) <= self.bytes_per_chunk and len(b) <= self.bytes_per_chunk
        a = a.ljust(self.bytes_per_chunk, b'\x00')
        b = b.ljust(self.bytes_per_chunk, b'\x00')
        root = self.hash_function(a + b)
        assert len(root) == self.bytes_per_chunk
        if self.trace is not None:
            self.trace.update((a, b, root))
        return root

    def zero_chunk(self):
        return bytes(self.bytes_per_chunk)

    def zero_root(self, depth):
        """The root of 2**depth zeroed chunks: the virtual padding of `merkleize`."""
        while len(self.zero_roots) <= depth:
            self.zero_roots.append(self.hash(self.zero_roots[-1], self.zero_roots[-1]))
        if self.trace is not None:
            self.trace.update(self.zero_roots[:depth + 1])
        return self.zero_roots[depth]


SHA256 = Profile('sha256', lambda data: hashlib.sha256(data).digest(), 32)
SHAKE256_320 = Profile('shake256_320', lambda data: hashlib.shake_256(data).digest(40), 40)
CORPUS_PROFILE = SHAKE256_320


def size_of(t):
    """The length in bytes of the serialization of the basic type t."""
    return 1 if t['kind'] == 'boolean' else t['bits'] // 8


def serialize_basic(t, v):
    if t['kind'] == 'boolean':
        assert isinstance(v, bool)
        return b'\x01' if v else b'\x00'
    assert isinstance(v, str)
    return int(v).to_bytes(size_of(t), 'little')


def from_hex(v):
    assert v.startswith('0x')
    return bytes.fromhex(v[2:])


def serialize_basics(t, v):
    """The concatenated serializations of a VALUE that is a sequence of the basic type t['elem']."""
    if t['elem'] == U8:
        return from_hex(v)
    return b''.join(serialize_basic(t['elem'], x) for x in v)


def chunk_count(p, t):
    kind = t['kind']
    if kind in ('bitlist', 'bitvector'):
        n = t['limit'] if kind == 'bitlist' else t['length']
        return (n + 8 * p.bytes_per_chunk - 1) // (8 * p.bytes_per_chunk)
    assert kind in ('list', 'vector')
    n = t['limit'] if kind == 'list' else t['length']
    if is_basic(t['elem']):
        per_chunk = p.bytes_per_chunk // size_of(t['elem'])
        return (n + per_chunk - 1) // per_chunk
    return n


def pack(p, size, serialized):
    """`pack(values)` of EIP-8526 on the concatenated serializations of values of `size` bytes each:
    groups of BYTES_PER_CHUNK // size values, each group right-padded to a chunk."""
    assert len(serialized) % size == 0
    group = (p.bytes_per_chunk // size) * size
    return [serialized[i:i + group].ljust(p.bytes_per_chunk, b'\x00') for i in range(0, len(serialized), group)]


def pack_bits(p, bits):
    """`pack_bits(bits)`: bits packed into bytes from the least significant bit, without a delimiting bit."""
    assert set(bits) <= {'0', '1'}
    bitfield_bytes = bytearray((len(bits) + 7) // 8)
    for i, bit in enumerate(bits):
        if bit == '1':
            bitfield_bytes[i // 8] |= 1 << (i % 8)
    return pack(p, 1, bytes(bitfield_bytes))


def next_pow_of_two(i):
    return 1 if i == 0 else 1 << (i - 1).bit_length()


def merkleize(p, chunks, limit=None):
    """`merkleize(chunks, limit)`: a binary tree over the chunks, padded with zeroed chunks to
    next_pow_of_two(limit); the padding is virtual (roots of zeroed subtrees)."""
    if limit is None:
        limit = len(chunks)
    if limit < len(chunks):
        raise ValueError('input exceeds limit')
    depth = next_pow_of_two(limit).bit_length() - 1
    if len(chunks) == 0:
        return p.zero_root(depth)
    layer = list(chunks)
    for d in range(depth):
        if len(layer) % 2 == 1:
            layer.append(p.zero_root(d))
        layer = [p.hash(layer[i], layer[i + 1]) for i in range(0, len(layer), 2)]
    assert len(layer) == 1
    return layer[0]


def merkleize_progressive(p, chunks, num_leaves=1):
    if len(chunks) == 0:
        return p.zero_chunk()
    a = merkleize(p, chunks[:num_leaves], num_leaves)
    b = merkleize_progressive(p, chunks[num_leaves:], num_leaves * 4)
    return p.hash(a, b)


def mix_in_length(p, root, length):
    # "uint256" little-endian; `hash` pads it to the chunk, which is the chunk-wide integer
    return p.hash(root, length.to_bytes(p.bytes_per_chunk, 'little'))


def mix_in_active_fields(p, root, active_fields):
    assert 0 < len(active_fields) <= 8 * p.bytes_per_chunk and active_fields[-1] == 1
    return p.hash(root, merkleize(p, pack_bits(p, ''.join(map(str, active_fields))), limit=1))


def mix_in_selector(p, root, selector):
    return p.hash(root, selector.to_bytes(1, 'little'))


def hash_tree_root(p, t, v):
    """`hash_tree_root(value)` of the VALUE v of the TYPE t under the profile p."""
    kind = t['kind']
    if kind in ('uint', 'boolean'):
        return merkleize(p, pack(p, size_of(t), serialize_basic(t, v)))
    if kind == 'vector':
        if is_basic(t['elem']):
            data = serialize_basics(t, v)
            assert len(data) == t['length'] * size_of(t['elem'])
            return merkleize(p, pack(p, size_of(t['elem']), data))
        assert len(v) == t['length']
        return merkleize(p, [hash_tree_root(p, t['elem'], x) for x in v])
    if kind == 'list':
        if is_basic(t['elem']):
            data = serialize_basics(t, v)
            length = len(data) // size_of(t['elem'])
            assert length <= t['limit']
            return mix_in_length(p, merkleize(p, pack(p, size_of(t['elem']), data), limit=chunk_count(p, t)), length)
        roots = [hash_tree_root(p, t['elem'], x) for x in v]
        return mix_in_length(p, merkleize(p, roots, limit=chunk_count(p, t)), len(v))
    if kind == 'progressive_list':
        if is_basic(t['elem']):
            data = serialize_basics(t, v)
            length = len(data) // size_of(t['elem'])
            return mix_in_length(p, merkleize_progressive(p, pack(p, size_of(t['elem']), data)), length)
        return mix_in_length(p, merkleize_progressive(p, [hash_tree_root(p, t['elem'], x) for x in v]), len(v))
    if kind == 'bitvector':
        assert len(v) == t['length']
        return merkleize(p, pack_bits(p, v), limit=chunk_count(p, t))
    if kind == 'bitlist':
        assert len(v) <= t['limit']
        return mix_in_length(p, merkleize(p, pack_bits(p, v), limit=chunk_count(p, t)), len(v))
    if kind == 'progressive_bitlist':
        return mix_in_length(p, merkleize_progressive(p, pack_bits(p, v)), len(v))
    if kind == 'container':
        assert list(v) == [f['name'] for f in t['fields']]
        return merkleize(p, [hash_tree_root(p, f['type'], v[f['name']]) for f in t['fields']])
    if kind == 'progressive_container':
        assert list(v) == [f['name'] for f in t['fields']] and sum(t['active_fields']) == len(t['fields'])
        fields = iter(t['fields'])
        field_roots = []
        for active in t['active_fields']:
            if active:
                f = next(fields)
                field_roots.append(hash_tree_root(p, f['type'], v[f['name']]))
            else:
                field_roots.append(p.zero_chunk())
        return mix_in_active_fields(p, merkleize_progressive(p, field_roots), t['active_fields'])
    if kind == 'union':
        option = t['options'][v['selector']]
        if option is None:
            assert v['selector'] == 0 and v['value'] is None
            return mix_in_selector(p, p.zero_chunk(), 0)
        return mix_in_selector(p, hash_tree_root(p, option, v['value']), v['selector'])
    if kind == 'compatible_union':
        assert 1 <= v['selector'] <= 127
        return mix_in_selector(p, hash_tree_root(p, t['options'][str(v['selector'])], v['value']), v['selector'])
    raise ValueError(f'unknown kind {kind}')


def root_of(t, v):
    """The corpus root: profile shake256_320/40."""
    return hash_tree_root(CORPUS_PROFILE, t, v)


def hx(b):
    return '0x' + bytes(b).hex()


# ---------------------------------------------------------------------------
# Reference library (check B): descriptor -> remerkleable type and value
# ---------------------------------------------------------------------------


class Library:
    """remerkleable with its default SHA-256 hasher; imported only when check B runs."""

    def __init__(self):
        version = importlib.metadata.version('eth-remerkleable')
        if version != LIB_VERSION:
            sys.exit(f'abort: remerkleable {version} is installed, check B is pinned to {LIB_VERSION} ({LIB_COMMIT})')
        from remerkleable import basic, bitfields, byte_arrays, complex, progressive, union
        self.uints = {bits: getattr(basic, f'uint{bits}') for bits in UINT_BITS}
        self.boolean = basic.boolean
        self.Bitlist, self.Bitvector = bitfields.Bitlist, bitfields.Bitvector
        self.ByteList, self.ByteVector = byte_arrays.ByteList, byte_arrays.ByteVector
        self.Container, self.List, self.Vector = complex.Container, complex.List, complex.Vector
        self.CompatibleUnion, self.ProgressiveBitlist = progressive.CompatibleUnion, progressive.ProgressiveBitlist
        self.ProgressiveByteList, self.ProgressiveList = progressive.ProgressiveByteList, progressive.ProgressiveList
        self.ProgressiveContainer = progressive.ProgressiveContainer
        self.Union = union.Union
        self.types = {}
        self.class_count = 0

    def build(self, t):
        key = json.dumps(t, sort_keys=True)
        typ = self.types.get(key)
        if typ is None:
            typ = self.types[key] = self._build(t)
        return typ

    def _named(self, base, t):
        self.class_count += 1
        annotations = {f['name']: self.build(f['type']) for f in t['fields']}
        assert len(annotations) == len(t['fields']), 'duplicate field name'
        return type(f'T{self.class_count}', (base,), {'__annotations__': annotations})

    def _build(self, t):
        kind = t['kind']
        if kind == 'uint':
            return self.uints[t['bits']]
        if kind == 'boolean':
            return self.boolean
        if kind == 'vector':
            if t['elem'] == U8:
                return self.ByteVector[t['length']]
            return self.Vector[self.build(t['elem']), t['length']]
        if kind == 'list':
            if t['elem'] == U8:
                return self.ByteList[t['limit']]
            return self.List[self.build(t['elem']), t['limit']]
        if kind == 'progressive_list':
            if t['elem'] == U8:
                return self.ProgressiveByteList
            return self.ProgressiveList[self.build(t['elem'])]
        if kind == 'bitvector':
            return self.Bitvector[t['length']]
        if kind == 'bitlist':
            return self.Bitlist[t['limit']]
        if kind == 'progressive_bitlist':
            return self.ProgressiveBitlist
        if kind == 'container':
            return self._named(self.Container, t)
        if kind == 'progressive_container':
            return self._named(self.ProgressiveContainer(active_fields=list(t['active_fields'])), t)
        if kind == 'union':
            return self.Union[tuple(None if o is None else self.build(o) for o in t['options'])]
        if kind == 'compatible_union':
            return self.CompatibleUnion({int(sel): self.build(o) for sel, o in t['options'].items()})
        raise ValueError(f'unknown kind {kind}')

    def view(self, t, v):
        kind = t['kind']
        typ = self.build(t)
        if kind == 'uint':
            return typ(int(v))
        if kind == 'boolean':
            return typ(v)
        if kind in ('vector', 'list', 'progressive_list'):
            if t['elem'] == U8:
                return typ(from_hex(v))
            return typ([self.view(t['elem'], x) for x in v])
        if kind in ('bitvector', 'bitlist', 'progressive_bitlist'):
            return typ([c == '1' for c in v])
        if kind in ('container', 'progressive_container'):
            return typ(**{f['name']: self.view(f['type'], v[f['name']]) for f in t['fields']})
        if kind == 'union':
            option = t['options'][v['selector']]
            if option is None:
                return typ(selector=v['selector'], value=None)
            return typ(selector=v['selector'], value=self.view(option, v['value']))
        if kind == 'compatible_union':
            return typ(selector=v['selector'], data=self.view(t['options'][str(v['selector'])], v['value']))
        raise ValueError(f'unknown kind {kind}')

    def root(self, t, v):
        return bytes(self.view(t, v).hash_tree_root())


# ---------------------------------------------------------------------------
# Random values
# ---------------------------------------------------------------------------


def rng_for(name):
    return Random(f'{SEED}/{name}')


def rand_uint(rng, bits):
    r = rng.random()
    if r < 0.08:
        return '0'
    if r < 0.16:
        return str((1 << bits) - 1)
    if r < 0.22:
        return '1'
    if r < 0.40:
        return str(rng.randrange(256))
    return str(rng.getrandbits(bits))


def rand_hex(rng, n):
    return '0x' + rng.randbytes(n).hex()


def rand_bits(rng, n):
    return ''.join(rng.choice('01') for _ in range(n))


def rand_len(rng, cap, limit=None):
    n = rng.choice((0, 1, 1, 2, 2, 3, cap, rng.randint(0, cap)))
    return n if limit is None else min(n, limit)


def rand_elems(rng, elem, n, cap=4):
    return [rand_value(rng, elem, cap) for _ in range(n)]


def rand_seq(rng, t, n, cap=4):
    """A value with n elements of the sequence type t."""
    if t['kind'] in ('bitvector', 'bitlist', 'progressive_bitlist'):
        return rand_bits(rng, n)
    return rand_hex(rng, n) if is_bytes(t) else rand_elems(rng, t['elem'], n, cap)


def rand_value(rng, t, cap=6):
    """A random VALUE of type t; cap bounds the lengths of its sequences."""
    kind = t['kind']
    sub = max(1, cap // 2)
    if kind == 'uint':
        return rand_uint(rng, t['bits'])
    if kind == 'boolean':
        return rng.random() < 0.5
    if kind == 'vector':
        return rand_seq(rng, t, t['length'], sub)
    if kind == 'list':
        wide = 8 if is_basic(t['elem']) else 1
        if is_bytes(t) and rng.random() < 0.3:
            return rand_hex(rng, min(t['limit'], rng.choice((39, 40, 41, 79, 80, 81))))
        return rand_seq(rng, t, rand_len(rng, cap * wide, t['limit']), sub)
    if kind == 'progressive_list':
        wide = 8 if is_basic(t['elem']) else 1
        if is_bytes(t) and rng.random() < 0.3:
            return rand_hex(rng, rng.choice((39, 40, 41, 79, 80, 81, 199, 200, 201)))
        return rand_seq(rng, t, rand_len(rng, cap * wide), sub)
    if kind == 'bitvector':
        return rand_bits(rng, t['length'])
    if kind == 'bitlist':
        return rand_bits(rng, min(t['limit'], rng.choice((0, 1, 7, 8, 9, 16, 31, rng.randint(0, 64), 319, 320, 321))))
    if kind == 'progressive_bitlist':
        return rand_bits(rng, rng.choice((0, 1, 7, 8, 9, 16, 31, rng.randint(0, 64), 319, 320, 321)))
    if kind in ('container', 'progressive_container'):
        return {f['name']: rand_value(rng, f['type'], cap) for f in t['fields']}
    if kind == 'union':
        selector = rng.randrange(len(t['options']))
        option = t['options'][selector]
        return {'selector': selector, 'value': None if option is None else rand_value(rng, option, cap)}
    if kind == 'compatible_union':
        selector = rng.choice(sorted(int(s) for s in t['options']))
        return {'selector': selector, 'value': rand_value(rng, t['options'][str(selector)], cap)}
    raise ValueError(kind)


def zero_value(t):
    """The default VALUE of type t."""
    kind = t['kind']
    if kind == 'uint':
        return '0'
    if kind == 'boolean':
        return False
    if kind == 'vector':
        return '0x' + '00' * t['length'] if is_bytes(t) else [zero_value(t['elem']) for _ in range(t['length'])]
    if kind in ('list', 'progressive_list'):
        return '0x' if is_bytes(t) else []
    if kind == 'bitvector':
        return '0' * t['length']
    if kind in ('bitlist', 'progressive_bitlist'):
        return ''
    if kind in ('container', 'progressive_container'):
        return {f['name']: zero_value(f['type']) for f in t['fields']}
    if kind == 'union':
        option = t['options'][0]
        return {'selector': 0, 'value': None if option is None else zero_value(option)}
    if kind == 'compatible_union':
        selector = min(int(s) for s in t['options'])
        return {'selector': selector, 'value': zero_value(t['options'][str(selector)])}
    raise ValueError(kind)


# ---------------------------------------------------------------------------
# Corpus
# ---------------------------------------------------------------------------


class Corpus:
    def __init__(self):
        self.files = {}
        self.names = set()

    def add(self, family, name, t, v):
        if SEED != DEFAULT_SEED:
            name = f'{name}@{SEED}'
        if name in self.names:
            raise AssertionError(f'duplicate case name {name}')
        root = root_of(t, v)
        assert len(root) == CORPUS_PROFILE.bytes_per_chunk
        self.names.add(name)
        self.files.setdefault(family, []).append({'name': name, 'type': t, 'value': v, 'root': hx(root)})

    def encode(self, family):
        cases = ',\n'.join(json.dumps(c, separators=(',', ':')) for c in self.files[family])
        return f'{{"format":{FORMAT},"generator":{json.dumps(GENERATOR)},"cases":[\n{cases}\n]}}\n'.encode()


def tname(t):
    """A short name of a basic type."""
    return 'boolean' if t['kind'] == 'boolean' else f"uint{t['bits']}"


def gen_basic(c):
    rng = rng_for('basic')
    for bits in UINT_BITS:
        values = ['0', '1', str((1 << bits) - 1)] + [str(rng.getrandbits(bits)) for _ in range(3)]
        for i, v in enumerate(values):
            c.add('basic', f'uint{bits}/{("zero", "one", "max")[i] if i < 3 else f"random{i - 3}"}', U(bits), v)
    c.add('basic', 'boolean/false', BOOL, False)
    c.add('basic', 'boolean/true', BOOL, True)


SMALL_BYTE_LENS = (0, 1, 39, 40, 41, 79, 80, 81)
PROGRESSIVE_CHUNK_COUNTS = (1, 2, 5, 6, 21, 22, 85, 86, 341, 342)
BYTE_LENS = sorted(set(SMALL_BYTE_LENS) | {n * CHUNK + d for n in PROGRESSIVE_CHUNK_COUNTS for d in (-1, 0, 1)})
BYTE_LIST_LIMITS = (1, 40, 41, 2**10, 2**32, 2**40)


def gen_bytes(c):
    rng = rng_for('bytes')
    for n in BYTE_LENS:
        if n == 0:
            continue
        c.add('bytes', f'byte_vector/{n}/random', VEC(U8, n), rand_hex(rng, n))
        if n in (1, 39, 40, 41, 80, 81):
            c.add('bytes', f'byte_vector/{n}/zero', VEC(U8, n), '0x' + '00' * n)
            c.add('bytes', f'byte_vector/{n}/ones', VEC(U8, n), '0x' + 'ff' * n)
    c.add('bytes', 'byte_vector/65536/random', VEC(U8, 65536), rand_hex(rng, 65536))

    for limit in BYTE_LIST_LIMITS:
        for n in BYTE_LENS:
            # the larger boundary cases once only, under the 2**32 limit
            if n > limit or (n > 22 * CHUNK + 1 and limit != 2**32):
                continue
            c.add('bytes', f'byte_list/limit{limit}/len{n}', LST(U8, limit), rand_hex(rng, n))
    for n in (40, 41, 80):
        c.add('bytes', f'byte_list/limit{n}/len{n}/zero', LST(U8, n), '0x' + '00' * n)

    for n in BYTE_LENS:
        c.add('bytes', f'progressive_byte_list/len{n}', PBYTES, rand_hex(rng, n))
    for n in (40, 41, 200, 201):
        c.add('bytes', f'progressive_byte_list/len{n}/zero', PBYTES, '0x' + '00' * n)
    c.add('bytes', 'progressive_byte_list/len100000', PBYTES, rand_hex(rng, 100000))


SEQ_ELEMS = (U16, U32, U64, U128, U256, BOOL)


def seq_values(rng, elem, n, mode):
    if mode == 'max':
        return [True if elem == BOOL else str((1 << elem['bits']) - 1) for _ in range(n)]
    if mode == 'zero':
        return [zero_value(elem) for _ in range(n)]
    if elem == BOOL:
        return [rng.random() < 0.5 for _ in range(n)]
    return [rand_uint(rng, elem['bits']) for _ in range(n)]


def gen_uints(c):
    """Vectors, lists and progressive lists of basic elements (uint8 elements are in bytes.json)."""
    rng = rng_for('uints')
    huge = (2**32, 2**40, 2**64 - 1)
    for elem in SEQ_ELEMS:
        per = CHUNK // size_of(elem)  # values per chunk
        e = tname(elem)
        # around the packing boundary and around power-of-two chunk counts
        lens = sorted({n * per + d for n in (1, 2) for d in (-1, 0, 1)} |
                      {n * per + d for n in (3, 4, 5, 8) for d in (0, 1)} | {1, 2})
        for n in lens:
            if n == 0:
                continue
            c.add('uints', f'vector_{e}/len{n}/random', VEC(elem, n), seq_values(rng, elem, n, 'random'))
            if n in (1, per, per + 1):
                c.add('uints', f'vector_{e}/len{n}/zero', VEC(elem, n), seq_values(rng, elem, n, 'zero'))
                c.add('uints', f'vector_{e}/len{n}/max', VEC(elem, n), seq_values(rng, elem, n, 'max'))

        for i, n in enumerate([0] + [n for n in lens if n > 0]):
            # a tight limit: the length, one more, the end of the chunk, the next power-of-two chunk count
            chunks = max(1, -(-n // per))
            tight = (max(n, 1), n + 1, chunks * per, (1 << (chunks - 1).bit_length()) * per + (i % 2))[i % 4]
            c.add('uints', f'list_{e}/limit{tight}/len{n}', LST(elem, tight), seq_values(rng, elem, n, 'random'))
            if n <= 2 * per + 1 or i % 3 == 0:
                limit = huge[i % 3]
                c.add('uints', f'list_{e}/limit{limit}/len{n}', LST(elem, limit),
                      seq_values(rng, elem, n, 'random'))
        for limit in dict.fromkeys((1, per, per + 1, 2**10) + huge):
            c.add('uints', f'list_{e}/limit{limit}/len1/max', LST(elem, limit), seq_values(rng, elem, 1, 'max'))
            c.add('uints', f'list_{e}/limit{limit}/empty', LST(elem, limit), [])

        # around the progressive subtree boundaries (1, 5, 21, 85 chunks in total)
        plens = {0, 1, 2} | {n * per + d for n in (1, 5, 21) for d in (-1, 0, 1)} | {n * per for n in (2, 6, 22)}
        if elem == U256:
            plens |= {85 * per - 1, 85 * per, 85 * per + 1, 86 * per}
        for n in sorted(plens):
            c.add('uints', f'progressive_list_{e}/len{n}/random', PL(elem), seq_values(rng, elem, n, 'random'))
            if n in (1, per, per + 1):
                c.add('uints', f'progressive_list_{e}/len{n}/max', PL(elem), seq_values(rng, elem, n, 'max'))
                c.add('uints', f'progressive_list_{e}/len{n}/zero', PL(elem), seq_values(rng, elem, n, 'zero'))


BIT_LENS = (0, 1, 7, 8, 9, 319, 320, 321, 577, 639, 640, 641, 1600, 1601, 6720, 6721)


def gen_bits(c):
    rng = rng_for('bits')

    def patterns(n):
        if n == 0:
            return [('empty', '')]
        return [('zero', '0' * n), ('ones', '1' * n), ('random', rand_bits(rng, n))]

    for n in BIT_LENS[1:]:
        for label, bits in patterns(n):
            c.add('bits', f'bitvector/{n}/{label}', BV(n), bits)
    other = (None, 6721, 2**32, 2**64 - 1)
    for i, n in enumerate(BIT_LENS):
        for label, bits in patterns(n):
            c.add('bits', f'bitlist/limit{max(n, 1)}/len{n}/{label}', BL(max(n, 1)), bits)
        c.add('bits', f'bitlist/limit{2**40}/len{n}/random', BL(2**40), rand_bits(rng, n))
        limit = other[i % 4] or n + 1
        c.add('bits', f'bitlist/limit{limit}/len{n}/random', BL(limit), rand_bits(rng, n))
    for limit in (1, 8, 320, 321, 2**10, 2**32, 2**40, 2**64 - 1):
        c.add('bits', f'bitlist/limit{limit}/len1/one', BL(limit), '1')
        if limit != 1:
            c.add('bits', f'bitlist/limit{limit}/len0/empty', BL(limit), '')
    for n in BIT_LENS:
        for label, bits in patterns(n):
            c.add('bits', f'progressive_bitlist/len{n}/{label}', PBL, bits)


# shared building blocks of the composite families
ADDR, B32, B40, B48, B80 = VEC(U8, 20), VEC(U8, 32), VEC(U8, 40), VEC(U8, 48), VEC(U8, 80)
SQUARE = PC([1, 0, 1], ('side', U16), ('color', U8))
CIRCLE = PC([0, 1, 1], ('radius', U16), ('color', U8))
TRIANGLE = PC([1, 1, 1], ('side', U16), ('radius', U16), ('color', U8))
SHAPE = CU({1: SQUARE, 2: CIRCLE})
PAIR = CON(('a', U64), ('b', U64))
VAR = CON(('tag', U8), ('data', PBYTES))
INNER = CON(('a', U64), ('b', PBYTES))
MID = CON(('x', INNER), ('y', LST(INNER, 4)), ('z', U16))
OUTER = CON(('m', MID), ('n', VEC(MID, 2)), ('o', PL(MID)), ('p', BOOL))


def add_values(c, family, name, t, rng, count=3, zero=True, cap=6):
    if zero:
        c.add(family, f'{name}/zero', t, zero_value(t))
    for i in range(count):
        c.add(family, f'{name}/random{i}', t, rand_value(rng, t, cap))


def gen_containers(c):
    rng = rng_for('containers')
    types = [
        ('fields1_uint64', CON(U64)),
        ('fields1_bytes', CON(PBYTES)),
        ('fields1_container', CON(PAIR)),
        ('fields2', CON(U8, U256)),
        ('fields3', CON(BOOL, U16, ADDR)),
        ('fields4', CON(U32, LST(U8, 64), BV(9), U128)),
        ('fields5', CON(U64, VEC(U64, 6), LST(U64, 9), PL(U256), B80)),
        ('fields6', CON(BL(577), PBL, BV(577), U8, BOOL, PBYTES)),
        ('fields7', CON(U8, U16, U32, U64, U128, U256, BOOL)),
        ('fields8', CON(PAIR, VAR, SQUARE, SHAPE, UN(None, U64), LST(PAIR, 2**40), VEC(B32, 2), PL(VAR))),
        ('fields9', CON(B32, U64, PL(PBYTES), LST(B32, 4), ADDR, BOOL, U256, VEC(U128, 5), INNER)),
        ('nested2', MID),
        ('nested3', OUTER),
        ('nested3_single', CON(CON(CON(U8)))),
        ('nested3_lists', CON(('rows', PL(CON(('cells', LST(CON(('v', U16), ('w', PBL)), 8)))),))),
        ('eip8526_e', CON(('x', U64))),
    ]
    for name, t in types:
        add_values(c, 'containers', f'container/{name}', t, rng, count=4)


def gen_progressive_containers(c):
    rng = rng_for('progressive_containers')
    palette = (U64, U8, ADDR, PBYTES, U256, BOOL, PL(U64), BL(16), PAIR, U16, B32, U128, U32, LST(U16, 8))
    light = (U8, U64, BOOL, U16, U256, U32, ADDR, U128, PBYTES, BL(9))

    def fields(n, types):
        return [(f'f{i}', types[i % len(types)]) for i in range(n)]

    def shape(name, active, types=palette, count=2):
        fs = fields(sum(active), types)
        if len(active) == 256:  # the library wants the last field of a full container to be `more`
            fs[-1] = ('more', fs[-1][1])
        add_values(c, 'progressive_containers', f'progressive_container/{name}', PC(active, *fs), rng,
                   count=count, cap=3)

    for active in ([1], [1, 1], [1, 0, 1], [0, 1, 1], [0, 0, 0, 0, 1], [1] * 6, [1] * 7, [1] * 3, [1] * 4, [1] * 5):
        shape('active_' + ''.join(map(str, active)), active)
    for n in (21, 22, 85, 86):
        shape(f'active_{n}_ones', [1] * n, light, count=2)

    def sparse(length, ones):
        return [1 if i in ones else 0 for i in range(length)]

    shape('sparse_6_first_last', sparse(6, {0, 5}))
    shape('sparse_22_last', sparse(22, {21}))
    shape('sparse_86_boundaries', sparse(86, {0, 1, 4, 5, 20, 21, 84, 85}))
    shape('sparse_86_last', sparse(86, {85}))
    for length in (100, 255, 256):
        ones = set(rng.sample(range(length - 1), 12)) | {length - 1}
        shape(f'sparse_{length}_random', sparse(length, ones), light, count=2)
    shape('sparse_256_last', sparse(256, {255}))
    shape('sparse_256_first_last', sparse(256, {0, 255}))
    shape('sparse_256_alternate', sparse(256, set(range(1, 256, 2))), (U8, BOOL, U16), count=2)

    # the EIP-8526 test types, the EIP-8141 shapes and nesting
    named = [
        ('square', SQUARE),
        ('circle', CIRCLE),
        ('nested2', PC([1, 0, 1], ('shape', SQUARE), ('shapes', PL(CIRCLE)))),
        ('nested3', PC([0, 1, 1, 0, 1], ('a', PC([1, 1], ('b', PC([0, 0, 1], ('c', U64))), ('d', PBYTES))),
                       ('e', LST(PC([1], ('f', U256)), 4)), ('g', CON(('h', SQUARE), ('i', U8))))),
        ('in_container', CON(('s', SQUARE), ('c', CIRCLE), ('t', TRIANGLE))),
        ('frame_gas_amounts', FRAME_GAS_AMOUNTS),
        ('basic_frame', BASIC_FRAME),
        ('frame_tx_fees', FRAME_TX_FEES),
        ('basic_frame_receipt', BASIC_FRAME_RECEIPT),
    ]
    for name, t in named:
        add_values(c, 'progressive_containers', f'progressive_container/{name}', t, rng, count=3, cap=3)


def gen_unions(c):
    rng = rng_for('unions')

    def every_selector(name, t, repeat=1, selectors=None):
        for selector in selectors if selectors is not None else range(len(t['options'])):
            option = t['options'][selector]
            for i in range(repeat):
                value = None if option is None else (zero_value(option) if i == 0 else rand_value(rng, option, 4))
                c.add('unions', f'union/{name}/selector{selector}/{i}', t, {'selector': selector, 'value': value})
                if option is None:
                    break

    every_selector('none_uint64', UN(None, U64), 3)
    every_selector('uint64', UN(U64), 3)
    every_selector('none_basics', UN(None, U8, U16, U32, U64, U128, U256, BOOL), 2)
    every_selector('basics', UN(U8, U16, U32, U64, U128, U256, BOOL), 2)
    mixed = (U16, PAIR, PBYTES, LST(U32, 8), BV(9), SQUARE, UN(None, U8), B32, VAR, BL(2**40), PBL, SHAPE, PL(PAIR))
    every_selector('composites', UN(*mixed), 2)
    every_selector('none_composites', UN(None, *mixed), 2)
    every_selector('nested', UN(None, UN(None, UN(U8, B40))), 3)
    wide = (U8, U64, BOOL, U256, ADDR, U16)
    every_selector('options128', UN(*(wide[i % len(wide)] for i in range(128))), 1, (0, 1, 2, 64, 127))
    every_selector('none_options128', UN(None, *(wide[i % len(wide)] for i in range(127))), 1, (0, 1, 127))

    def compatible(name, t, repeat=3):
        for selector in sorted(int(s) for s in t['options']):
            option = t['options'][str(selector)]
            for i in range(repeat):
                value = zero_value(option) if i == 0 else rand_value(rng, option, 4)
                c.add('unions', f'compatible_union/{name}/selector{selector}/{i}', t,
                      {'selector': selector, 'value': value})

    singles = (('uint64', U64), ('uint8', U8), ('boolean', BOOL), ('bytes32', B32), ('bytes80', B80),
               ('pair', PAIR), ('square', SQUARE), ('bytes', PBYTES), ('list', LST(U64, 9)), ('bitlist', PBL),
               ('vector', VEC(U256, 3)), ('union', UN(None, U64)))
    for name, option in singles:
        for selector in (1, 2, 127):
            compatible(f'one_{name}_{selector}', CU({selector: option}), 2)
    compatible('shapes', SHAPE)
    compatible('shapes3', CU({1: SQUARE, 2: CIRCLE, 127: TRIANGLE}))
    compatible('same_uint64', CU({1: U64, 2: U64, 127: U64}))
    compatible('same_bytes', CU({1: PBYTES, 2: PBYTES, 127: PBYTES}))
    compatible('same_pair', CU({2: PAIR, 127: PAIR}))
    compatible('shape_lists', CU({1: PL(SQUARE), 2: PL(CIRCLE), 127: PL(TRIANGLE)}))
    compatible('shape_containers', CU({1: CON(('shape', SQUARE), ('n', U8)), 2: CON(('shape', CIRCLE), ('n', U8))}))
    compatible('nested', CU({1: CON(('inner', SHAPE)), 127: CON(('inner', CU({1: SQUARE, 2: CIRCLE, 3: TRIANGLE})))}))
    compatible('of_single', CU({127: CU({1: CU({2: U64})})}))


def gen_composite_sequences(c):
    rng = rng_for('composite_sequences')
    elems = [
        ('bytes20', ADDR), ('bytes32', B32), ('bytes40', B40), ('bytes48', B48), ('bytes80', B80),
        ('pair', PAIR), ('var', VAR), ('square', SQUARE), ('shape', SHAPE), ('list_uint64', LST(U64, 4)),
        ('bytes', PBYTES), ('byte_list', LST(U8, 100)), ('lists_uint16', PL(PL(U16))), ('bitlist', BL(9)),
        ('progressive_bitlist', PBL), ('bitvector', BV(41)), ('union', UN(None, U64, B32)),
        ('vector_uint16', VEC(U16, 3)), ('nested', MID),
    ]
    limits = (None, 8, 2**10, 2**40, 2**64 - 1)
    for k, (e, elem) in enumerate(elems):
        for n in (1, 2, 3, 5):
            c.add('composite_sequences', f'vector_{e}/len{n}', VEC(elem, n), rand_elems(rng, elem, n))
        c.add('composite_sequences', f'vector_{e}/len4/zero', VEC(elem, 4), zero_value(VEC(elem, 4)))
        for i, n in enumerate((0, 1, 3, 4, 5)):
            limit = limits[(i + k) % len(limits)] or max(n, 1)
            c.add('composite_sequences', f'list_{e}/limit{limit}/len{n}', LST(elem, limit), rand_elems(rng, elem, n))
        c.add('composite_sequences', f'list_{e}/limit4/len4/full', LST(elem, 4), rand_elems(rng, elem, 4))
        plens = (0, 1, 2, 5, 6) + ((21, 22) if k < 10 else ()) + ((85, 86) if e in ('bytes32', 'bytes40', 'pair') else ())
        for n in plens:
            c.add('composite_sequences', f'progressive_list_{e}/len{n}', PL(elem), rand_elems(rng, elem, n, 2))
    # the EIP-8526 test type D
    d = LST(B80, 4)
    c.add('composite_sequences', 'eip8526_d/empty', d, [])
    c.add('composite_sequences', 'eip8526_d/one', d, [hx(bytes(range(80)))])


# ---------------------------------------------------------------------------
# EIP-8141 (EIPs PR 12845, "Merkleization")
# ---------------------------------------------------------------------------

MAX_TOPICS_PER_LOG = 4
PROOF = 3
FRAME_TX_TYPE = 0x06
DOMAIN_FRAME_TX = bytes.fromhex('06000008')
SIGNING_PREFIX = b'\x81'  # SHAKE256_320_SSZ_SIGNING_PREFIX of EIP-6493

FRAME_GAS_AMOUNTS = PC([1] * 2, ('execution', U64), ('state', U64))
BASIC_FRAME = PC([1] * 6, ('mode', U8), ('flags', U8), ('target', ADDR), ('limits', FRAME_GAS_AMOUNTS),
                 ('value', U256), ('data', PBYTES))
FRAME = CU({1: BASIC_FRAME})
FRAME_TX_FEES = PC([1] * 2, ('max_fee', U128), ('max_priority_fee_per_gas', U128))
BASIC_FRAME_TRANSACTION_PAYLOAD = PC(
    [1] * 7, ('chain_id', U256), ('nonce_keys', PL(U256)), ('nonce', U64), ('sender', ADDR), ('frames', PL(FRAME)),
    ('fees', FRAME_TX_FEES), ('blob_versioned_hashes', PL(B32)))
FRAME_TRANSACTION_PAYLOAD = CU({1: BASIC_FRAME_TRANSACTION_PAYLOAD})
PROOFS = PL(PBYTES)
TRANSACTION = CON(('payload', FRAME_TRANSACTION_PAYLOAD), ('proofs', PROOFS))
LOG = CON(('address', ADDR), ('topics', LST(B32, MAX_TOPICS_PER_LOG)), ('data', PBYTES))
BASIC_FRAME_RECEIPT = PC([1] * 3, ('status', U8), ('gas_used', FRAME_GAS_AMOUNTS), ('logs', PL(LOG)))
FRAME_RECEIPT = CU({1: BASIC_FRAME_RECEIPT})
FRAME_TRANSACTION_RECEIPT = PC([1] * 3, ('cumulative_gas_used', U64), ('payer', ADDR),
                               ('frame_receipts', PL(FRAME_RECEIPT)))
RECEIPT = CU({1: FRAME_TRANSACTION_RECEIPT})
# EIP-6493
SIGNING_DATA = CON(('object_root', B40), ('domain', B40))


def frame_value(mode, flags, target, execution, state, value, data):
    return {'selector': 1, 'value': {
        'mode': str(mode), 'flags': str(flags), 'target': target,
        'limits': {'execution': str(execution), 'state': str(state)}, 'value': str(value), 'data': data}}


def transaction_value(chain_id, nonce_keys, nonce, sender, frames, max_fee, max_priority_fee, blob_hashes, proofs):
    return {
        'payload': {'selector': 1, 'value': {
            'chain_id': str(chain_id), 'nonce_keys': [str(k) for k in nonce_keys], 'nonce': str(nonce),
            'sender': sender, 'frames': frames,
            'fees': {'max_fee': str(max_fee), 'max_priority_fee_per_gas': str(max_priority_fee)},
            'blob_versioned_hashes': blob_hashes}},
        'proofs': proofs}


def rlp_decode(data):
    prefix = data[0]
    if prefix < 0x80:
        return data[:1], data[1:]
    offset = 0x80 if prefix < 0xc0 else 0xc0
    start, length = 1, prefix - offset
    if length > 55:
        start = 1 + length - 55
        length = int.from_bytes(data[1:start], 'big')
    body, rest = data[start:start + length], data[start + length:]
    if offset == 0x80:
        return body, rest
    items = []
    while body:
        item, body = rlp_decode(body)
        items.append(item)
    return items, rest


def claim_length(data):
    assert len(data) >= 2
    k, m = data[:2]
    assert 32 <= k <= 64 and 32 <= m <= 64
    assert len(data) >= 2 + k + m and any(data[2:2 + k])
    return 2 + k + m


def ssz_transaction(raw):
    """`ssz_transaction` of EIP-8141 on a raw typed transaction, as a VALUE of TRANSACTION."""
    def num(b):
        return int.from_bytes(b, 'big')

    assert raw[0] == FRAME_TX_TYPE
    (chain_id, nonce_keys, nonce, sender, tx_frames, fees, blob_hashes), rest = rlp_decode(raw[1:])
    assert rest == b''
    frames, proofs = [], []
    for mode, flags, target, limits, value, data in tx_frames:
        if num(mode) == PROOF:
            end = claim_length(data)
            proof = data[end:]
            data = data[:end] + len(proof).to_bytes(4, 'big')
            proofs.append(hx(proof))
        frames.append(frame_value(num(mode), num(flags), hx(target), num(limits[0]), num(limits[1]), num(value),
                                  hx(data)))
    return transaction_value(num(chain_id), [num(k) for k in nonce_keys], num(nonce), hx(sender), frames,
                             num(fees[0]), num(fees[1]), [hx(h) for h in blob_hashes], proofs)


def ssz_receipt(vector):
    """`ssz_receipt` of EIP-8141 on a receipt vector, as a VALUE of RECEIPT."""
    def num(s):
        return str(int(s, 16))

    return {'selector': 1, 'value': {
        'cumulative_gas_used': num(vector['cumulativeGasUsed']), 'payer': vector['payer'],
        'frame_receipts': [{'selector': 1, 'value': {
            'status': num(fr['status']),
            'gas_used': {'execution': num(fr['gasUsed']['execution']), 'state': num(fr['gasUsed']['state'])},
            'logs': [{'address': log['address'], 'topics': log['topics'], 'data': log['data']} for log in fr['logs']],
        }} for fr in vector['frameReceipts']]}}


def signing_preimage(object_root, domain):
    """The bytes hashed by `compute_signing_hash` of EIP-6493: the prefix and the serialized
    `SigningData`, a container of two fixed-size byte vectors (its fields, concatenated)."""
    assert len(object_root) == len(domain) == SIGNING_DATA['fields'][0]['type']['length']
    return SIGNING_PREFIX + object_root + domain


def load_vectors(specs):
    def load(*path):
        with open(os.path.join(specs, 'ssz-pr-12845', *path)) as f:
            return json.load(f)

    txs = [('eip8141', v) for v in load('assets', 'transaction-hash-vectors.json')]
    txs.append(('eip8141_mixed_signatures', load('assets', 'mixed-signatures.json')))
    txs += [('eip8250', v) for v in load('assets-eip-8250', 'transaction-hash-vectors.json')]
    return txs, load('assets', 'receipt-vectors.json')


FRAME_DATA_LENS = (0, 0, 1, 4, 36, 39, 40, 41, 68, 79, 80, 81, 100, 199, 200, 201, 239, 240, 241, 599, 600)
FRAME_COUNTS = (0, 1, 2, 3, 4, 5, 6, 7, 21, 22, 64)


def rand_transaction(rng, frame_count):
    sender = rand_hex(rng, 20)
    proof_count = min(frame_count, rng.choice((0, 0, 0, 1, 1, 2, 2, 3, 5, 8, rng.randint(0, 8))))
    crowded = frame_count > 4
    frames, proofs = [], []
    for i in range(frame_count):
        if i < proof_count:
            k, m = rng.choice((32, 40, 64, rng.randint(32, 64))), rng.choice((32, 40, 64, rng.randint(32, 64)))
            key = rng.randbytes(k - 20).rjust(k, b'\x00') if rng.random() < 0.3 else rng.randbytes(k)
            msg = bytes(m) if rng.random() < 0.5 else rng.randbytes(m)
            proof = rng.randbytes(rng.choice((0, 0, 1, 40, 41, 65, 80, 81, rng.randint(0, 200))))
            proofs.append(hx(proof))
            data = bytes([k, m]) + (key if any(key) else b'\x01' * k) + msg + len(proof).to_bytes(4, 'big')
            frames.append(frame_value(PROOF, 0, rand_hex(rng, 20), rng.randrange(1, 200000), 0, 0, hx(data)))
            continue
        r = rng.random()
        if r < (0.85 if crowded else 0.5):
            n = rng.choice(FRAME_DATA_LENS[:8])
        elif r < (0.99 if crowded else 0.93):
            n = rng.choice(FRAME_DATA_LENS)
        else:
            n = rng.randint(0, 600)
        value = rng.choice((0, 0, 1, 10**18, rng.getrandbits(96), (1 << 256) - 1, rng.getrandbits(256)))
        frames.append(frame_value(
            rng.randrange(0, 3), rng.choice((0, 0, 1, 2, 3, 4, rng.randrange(256))),
            sender if rng.random() < 0.4 else rand_hex(rng, 20),
            rng.choice((0, 21000, rng.randrange(1 << 24), (1 << 64) - 1)), rng.choice((0, 0, rng.randrange(1 << 20))),
            value, rand_hex(rng, n)))
    nonce_keys = [rng.choice((0, 1, rng.getrandbits(64), rng.getrandbits(256), (1 << 256) - 1))
                  for _ in range(rng.randint(0, 3))]
    blob_hashes = ['0x01' + rng.randbytes(31).hex() for _ in range(rng.choice((0, 0, 0, 1, 2, 5, 6, rng.randint(0, 6))))]
    return transaction_value(
        rng.choice((1, 1, 8141, rng.getrandbits(64), (1 << 256) - 1)), nonce_keys,
        rng.choice((0, 1, rng.getrandbits(32), (1 << 64) - 1)), sender, frames,
        rng.choice((0, 10**9, rng.getrandbits(64), (1 << 128) - 1)), rng.choice((0, 1, rng.getrandbits(40))),
        blob_hashes, proofs)


LOG_DATA_LENS = (0, 0, 1, 3, 32, 39, 40, 41, 64, 79, 80, 81, 199, 200, 201, 239, 240, 241, 299, 300)


def rand_receipt(rng, frame_count):
    crowded = frame_count > 4
    frame_receipts = []
    for _ in range(frame_count):
        log_count = rng.choice((0, 0, 0, 0, 0, 0, 1, 1, 2) if crowded else
                               (0, 0, 0, 0, 1, 1, 1, 2, 2, 3, 8, rng.randint(0, 8)))
        logs = []
        for _ in range(log_count):
            n = rng.choice(LOG_DATA_LENS[:9]) if rng.random() < (0.9 if crowded else 0.5) else \
                rng.choice(LOG_DATA_LENS + (rng.randint(0, 300),))
            logs.append({'address': rand_hex(rng, 20),
                         'topics': [rand_hex(rng, 32) for _ in range(rng.randint(0, MAX_TOPICS_PER_LOG))],
                         'data': rand_hex(rng, n)})
        frame_receipts.append({'selector': 1, 'value': {
            'status': str(rng.choice((0, 1, 1, 1, 2))),
            'gas_used': {'execution': str(rng.choice((0, 21000, rng.randrange(1 << 24), (1 << 64) - 1))),
                         'state': str(rng.choice((0, 0, rng.randrange(1 << 20))))},
            'logs': logs}})
    return {'selector': 1, 'value': {
        'cumulative_gas_used': str(rng.choice((0, 21000, rng.randrange(1 << 32), (1 << 64) - 1))),
        'payer': rand_hex(rng, 20), 'frame_receipts': frame_receipts}}


def gen_eip8141(c, specs):
    rng = rng_for('eip8141')
    txs, receipts = load_vectors(specs)
    for source, vector in txs:
        raw = bytes.fromhex(vector['rawTransaction'][2:])
        c.add('eip8141', f'eip8141/vector/{source}/{vector["name"]}/transaction', TRANSACTION, ssz_transaction(raw))
    for vector in receipts:
        c.add('eip8141', f'eip8141/vector/receipt/{vector["name"]}', RECEIPT, ssz_receipt(vector))

    def frame_count(i):
        if i < len(FRAME_COUNTS):
            return FRAME_COUNTS[i]
        r = rng.random()
        lo, hi = (0, 3) if r < 0.72 else (4, 8) if r < 0.95 else (9, 16) if r < 0.99 else (17, 64)
        return rng.randint(lo, hi)

    for i in range(EIP8141_CASES):
        n = frame_count(i)
        c.add('eip8141', f'eip8141/transaction/{i}/frames{n}', TRANSACTION, rand_transaction(rng, n))
    for i in range(EIP8141_CASES):
        n = frame_count(i)
        c.add('eip8141', f'eip8141/receipt/{i}/frames{n}', RECEIPT, rand_receipt(rng, n))
    # the parts on their own
    for i in range(6):
        tx = rand_transaction(rng, 3 + i)
        c.add('eip8141', f'eip8141/payload/{i}', FRAME_TRANSACTION_PAYLOAD, tx['payload'])
        c.add('eip8141', f'eip8141/proofs/{i}', PROOFS, tx['proofs'])
        c.add('eip8141', f'eip8141/frame/{i}', FRAME, tx['payload']['value']['frames'][i % 3])
        receipt = rand_receipt(rng, 3)
        c.add('eip8141', f'eip8141/frame_receipt/{i}', FRAME_RECEIPT, receipt['value']['frame_receipts'][i % 3])
        c.add('eip8141', f'eip8141/log/{i}', LOG, rand_value(rng, LOG))
    c.add('eip8141', 'eip8141/proofs/empty', PROOFS, [])
    c.add('eip8141', 'eip8141/proofs/one_empty_proof', PROOFS, ['0x'])


# ---------------------------------------------------------------------------
# Random types
# ---------------------------------------------------------------------------

BASICS = (U8, U16, U32, U64, U128, U256, BOOL)
RANDOM_KINDS = ('vector',) * 3 + ('list',) * 3 + ('progressive_list',) * 3 + ('container',) * 3 + \
    ('progressive_container',) * 3 + ('union',) * 2 + ('compatible_union',) * 2 + \
    ('bitvector', 'bitlist', 'progressive_bitlist')
RANDOM_LIMITS = (1, 2, 3, 4, 5, 8, 16, 40, 41, 2**10, 2**32, 2**40)
RANDOM_BIT_LENS = (1, 2, 7, 8, 9, 16, 64, 319, 320, 321)


def rand_active_fields(rng, ones):
    length = ones + rng.choice((0, 0, 1, 2, rng.randint(0, 6), rng.randint(0, 24)))
    set_bits = set(rng.sample(range(length - 1), ones - 1)) | {length - 1}
    return [1 if i in set_bits else 0 for i in range(length)]


def rand_type(rng, depth):
    """A random type nested at most `depth` composite levels deep."""
    if depth == 0:
        return rng.choice(BASICS)

    def child():
        return rand_type(rng, depth - 1 if rng.random() < 0.6 else rng.randint(0, depth - 1))

    kind = rng.choice(RANDOM_KINDS)
    width = (4, 3, 2, 2)[depth - 1]  # most fields or options of a type at this depth
    if kind == 'vector':
        elem = child()
        return VEC(elem, rng.choice((1, 2, 3, 4, 5, 8, 39, 40, 41, 80) if is_basic(elem) else (1, 2, 3)))
    if kind == 'list':
        return LST(child(), rng.choice(RANDOM_LIMITS))
    if kind == 'progressive_list':
        return PL(child())
    if kind == 'bitvector':
        return BV(rng.choice(RANDOM_BIT_LENS))
    if kind == 'bitlist':
        return BL(rng.choice(RANDOM_BIT_LENS + (2**10, 2**40)))
    if kind == 'progressive_bitlist':
        return PBL
    if kind == 'container':
        return CON(*(child() for _ in range(rng.randint(1, width))))
    if kind == 'progressive_container':
        ones = rng.randint(1, width)
        return PC(rand_active_fields(rng, ones), *(child() for _ in range(ones)))
    if kind == 'union':
        options = [child() for _ in range(rng.randint(1, width))]
        return UN(None, *options) if rng.random() < 0.5 else UN(*options)
    # compatible union
    r = rng.random()
    if r < 0.4:  # one option
        return CU({rng.choice((1, 2, 127, rng.randint(1, 127))): child()})
    if r < 0.6:  # the same type under several selectors
        option = child()
        return CU({sel: option for sel in rng.sample((1, 2, 3, 64, 126, 127), rng.randint(2, 3))})
    # progressive containers that share a field layout and differ in their active fields
    slots = [child() for _ in range(rng.randint(2, 4))] if depth > 1 else [rng.choice(BASICS) for _ in range(4)]
    options = {}
    for sel in rng.sample((1, 2, 3, 64, 126, 127), rng.randint(2, 3)):
        used = sorted(rng.sample(range(len(slots)), rng.randint(1, len(slots))))
        active = [1 if i in used else 0 for i in range(used[-1] + 1)]
        options[sel] = PC(active, *((f's{i}', slots[i]) for i in used))
    return CU(options)


def gen_random(c):
    rng = rng_for('random')

    def size(x):
        return len(json.dumps(x, separators=(',', ':')))

    for i in range(RANDOM_CASES):
        depth = 1 + i % 4
        # many small cases: an oversized type or value is drawn again
        t = rand_type(rng, depth)
        while size(t) > 500:
            t = rand_type(rng, depth)
        v = zero_value(t)
        if i % 11 != 10:
            for _ in range(8):
                v = rand_value(rng, t, 3)
                if size(v) <= 500:
                    break
            else:
                v = zero_value(t)
        c.add('random', f'random/depth{depth}/{t["kind"]}/{i}', t, v)


# ---------------------------------------------------------------------------
# Self-check
# ---------------------------------------------------------------------------

EIP8526_A = VEC(U64, 6)
EIP8526_B = VEC(U128, 5)
EIP8526_C = BV(577)
EIP8526_D = LST(B80, 4)
EIP8526_E = CON(('x', U64))
EIP8526_F = LST(U64, 9)
EIP8526_G = VEC(U256, 3)
EIP8526_H = BL(577)
EIP8526_I = PL(U256)
EIP8526_J = PBL
EIP8526_K = UN(None, U64)
EIP8526_L = SHAPE


def _marks(n):
    return ''.join('1' if k in (0, 256, 320) else '0' for k in range(n))


def _nums(*values):
    return [str(v) for v in values]


# (label, type, value, {generalized index: expected root}) of EIP-8526 "Test Cases"
EIP8526_CASES = [
    ('b', EIP8526_B, _nums(1, 2, 3, 4, 5), {
        4: '01000000000000000000000000000000020000000000000000000000000000000000000000000000',
        5: '03000000000000000000000000000000040000000000000000000000000000000000000000000000',
        6: '05000000000000000000000000000000000000000000000000000000000000000000000000000000',
        2: '60db0ac6a32324a255268ade9b31709f6bcd38d7503e7309c88c50b34cbdeab67a1a3c838161c018',
        3: 'a58d71c48309f90ac937faf3d1092a2b9d9ce3f010bddd10d65d3df5156fc7baa2f4fc36f00e707b',
        1: '4b8d49e8c364fec34f884a018c1886fe97eaac0fb68f4c50df9c88c82d17dfb12c08c90ec5841ebd'}),
    ('d_one', EIP8526_D, [hx(bytes(range(80)))], {
        8: 'c2a11a26513bc86d6251bb14da1e7dd654e1072daa0bc8f06eadc4e6bf0d5a50ca54790545b0f2f9',
        4: 'f652ab994c9707224ffec7020c9e36c0045e0df76907bbafe60a1602759044128fa916a05fbbed0b',
        5: 'e23705e003f45d695b63c3e87ab8fdc8226b493e61c42df923cc0f03b553aaafeb3e73f6eebbc399',
        2: 'eed27b52faed7a274e6499f63a0f641376832ebfdf7e85edde0c591fc28336d9b553aae9f2be4022',
        1: 'e469c66c2c0dcc9cc80c6b9a93db9e4c2282ff2fb3d6a34b9a33a2c96ca2173bff0fbfadeb8b788f'}),
    ('e', EIP8526_E, {'x': '1'}, {
        1: '01000000000000000000000000000000000000000000000000000000000000000000000000000000'}),
    ('f', EIP8526_F, _nums(1, 2, 3, 4, 5, 6), {
        4: '01000000000000000200000000000000030000000000000004000000000000000500000000000000',
        5: '06000000000000000000000000000000000000000000000000000000000000000000000000000000',
        2: 'e0ba061b2cfabf115e5dc6385ef6cb07a720bc9fd7392b7f27788183dacbd49b9ea9457368fe3adf',
        1: '3d39c44e3a67974c80711572ac457d9f7d532265ab549436105113033d541d9bf76a1c3f66360930'}),
    ('h_bits', EIP8526_H, _marks(577), {
        4: '01000000000000000000000000000000000000000000000000000000000000000100000000000000',
        5: '01000000000000000000000000000000000000000000000000000000000000000000000000000000',
        2: '1c5d47c0c5c84cad68e87016f81762da0cac30c9ef32c2f968a4a80ec5719f880596214245d5c919',
        1: '840c79dc9ee4c2a963c24fe0df9959599487d60d8a4f8c6534d5bef8cf0401650438609c60d67460'}),
    ('i_empty', EIP8526_I, [], {
        2: '00000000000000000000000000000000000000000000000000000000000000000000000000000000',
        1: 'e23705e003f45d695b63c3e87ab8fdc8226b493e61c42df923cc0f03b553aaafeb3e73f6eebbc399'}),
    ('square', SQUARE, {'side': '1', 'color': '2'}, {
        4: '01000000000000000000000000000000000000000000000000000000000000000000000000000000',
        40: '00000000000000000000000000000000000000000000000000000000000000000000000000000000',
        41: '02000000000000000000000000000000000000000000000000000000000000000000000000000000',
        20: '681238541dea88254c6b92669f79924b8358ad7e19d3dc39ee78459609a93dd3e93debaa312bd51f',
        10: '0521d489cd5df3fb34d6b41d26fe1b721b56b35785b1b6c3f09c03e5bb44e5d38dd6e83b51b93f03',
        5: '6ceb9ce653e9eaba3d3fc7a54975afcf9e45766d264c732346d65a3351d38be797489ce985d1fe34',
        2: 'bc5cbde216cf7a2148b0e3d9833cfe51c25c262438898c3190a98f2482460673f18c13c7f93a062a',
        1: 'cdc2e51953ba909eea00328a4d870707b5c3407ed33dd0a58759d0a406661e5379b4738d67c44ed4'}),
    ('k_none', EIP8526_K, {'selector': 0, 'value': None}, {
        1: 'e23705e003f45d695b63c3e87ab8fdc8226b493e61c42df923cc0f03b553aaafeb3e73f6eebbc399'}),
    ('k_some', EIP8526_K, {'selector': 1, 'value': '1'}, {
        2: '01000000000000000000000000000000000000000000000000000000000000000000000000000000',
        1: 'b516c8f362fc2f816a36b40a83184f675ae33b261f60199c5a04fac7a85b858be6f45d22bfbb4b69'}),
    # "The roots of further values"
    ('A([1, 2, 3, 4, 5, 6])', EIP8526_A, _nums(1, 2, 3, 4, 5, 6), {
        1: 'e0ba061b2cfabf115e5dc6385ef6cb07a720bc9fd7392b7f27788183dacbd49b9ea9457368fe3adf'}),
    ('C(marks)', EIP8526_C, _marks(577), {
        1: '1c5d47c0c5c84cad68e87016f81762da0cac30c9ef32c2f968a4a80ec5719f880596214245d5c919'}),
    ('D([])', EIP8526_D, [], {
        1: '5aa47a6cc1181945fb9ccec08782030cbd1d85469edb636cd2bbe12228769246ad827dd3bf024749'}),
    ('G([1, 2, 3])', EIP8526_G, _nums(1, 2, 3), {
        1: 'b9de43be23ea0b4056026192fd00b00f2399193bcbf9c72c2aec006b80cbf7a266015fbb2c74182f'}),
    ('H([])', EIP8526_H, '', {
        1: '95f95044f85bd866b2acad61852750b5bfe39fc298cc9367189df221e54a13b72ee52b412c4003c3'}),
    ('I([1, 2, 3, 4, 5, 6])', EIP8526_I, _nums(1, 2, 3, 4, 5, 6), {
        1: '5059cc77c3f7eeb15ee0a4233082ebafdfda9cf3415f135e7ed6007c21afe21367ca7dc7219fd112'}),
    ('J([])', EIP8526_J, '', {
        1: 'e23705e003f45d695b63c3e87ab8fdc8226b493e61c42df923cc0f03b553aaafeb3e73f6eebbc399'}),
    ('J(marks, 321)', EIP8526_J, _marks(321), {
        1: '108b35c628beb68e3fc0f712c86a03cf654800bec2087ac7fcbd747fc79df2e110886cf01ae91cca'}),
    ('L(selector=1, data=Square(side=1, color=2))', EIP8526_L,
     {'selector': 1, 'value': {'side': '1', 'color': '2'}}, {
         1: '3fd5b3d00199ccfb8dfbc4ab62cbf3e02dc57259676372adec3b43e2c007d1cce903d5ab95bb688c'}),
]
EIP8526_BASIC = '01000000000000000000000000000000000000000000000000000000000000000000000000000000'
EIP8526_BASIC_SHA256 = '0100000000000000000000000000000000000000000000000000000000000000'
# EIP-6493 "Test Cases"
EIP6493_SIGNING_HASH = '540f60754e9ca8011d7e9a23beeac1be9f038f0563ed6d397152f56b95d86584f226a633970078b8'
EIP6493_SSZ_SIG_HASH = '179e83318fdbda5c9b724f81414a1b9fc9ebeba9ac1730f59872fe2c36ae1f2e0e87a57bcd958fc7'


def self_check_a(specs):
    """Check A: the transcription in the profile shake256_320/40 against the EIPs.
    Returns the number of assertions made and the mismatches."""
    p = SHAKE256_320
    bad = []
    count = 0

    def check(label, want, got):
        nonlocal count
        count += 1
        try:
            value = got()
            value = value if isinstance(value, str) else bytes(value).hex()
        except Exception as e:
            value = f'{type(e).__name__}: {e}'
        want = want[2:] if want.startswith('0x') else want
        if value != want:
            bad.append(f'{label}: want {want}, got {value}')

    # EIP-8526. The root (generalized index 1) is compared directly. The transcription keeps no tree, so the
    # value of every other generalized index of a table must be a node of the tree it hashed for that value.
    for label, t, v, nodes in EIP8526_CASES:
        p.trace = set()
        try:
            root = hash_tree_root(p, t, v)
            seen = p.trace | {root}
        finally:
            p.trace = None
        check(f'EIP-8526 {label} hash_tree_root', nodes[1], lambda: root)
        for gindex, want in nodes.items():
            if gindex != 1:
                check(f'EIP-8526 {label} gindex {gindex}', want,
                      lambda: want if bytes.fromhex(want) in seen else 'not a node of the tree')
    check('EIP-8526 hash_tree_root(basic, hash=Hasher.shake256_320)', EIP8526_BASIC,
          lambda: hash_tree_root(p, U64, '1'))
    check('EIP-8526 hash_tree_root(basic)', EIP8526_BASIC_SHA256, lambda: hash_tree_root(SHA256, U64, '1'))

    # EIP-6493
    H = p.hash_function
    domain_type = bytes.fromhex('22334455')
    check('EIP-6493 compute_signing_hash', EIP6493_SIGNING_HASH,
          lambda: H(signing_preimage(root_of(B40, '0x' + '11' * 40), domain_type + b'\x66' * 36)))
    check('EIP-6493 compute_ssz_sig_hash', EIP6493_SSZ_SIG_HASH,
          lambda: H(signing_preimage(root_of(B40, '0x' + '11' * 40), domain_type + bytes(36))))

    # (b) EIP-8141 and EIP-8250 vectors of EIPs PR 12845
    txs, receipts = load_vectors(specs)
    for source, vector in txs:
        label = f'{source} {vector["name"]}'
        tx = ssz_transaction(bytes.fromhex(vector['rawTransaction'][2:]))

        def preimage():
            payload_root = root_of(FRAME_TRANSACTION_PAYLOAD, tx['payload'])
            return signing_preimage(payload_root, DOMAIN_FRAME_TX + bytes(36))

        check(f'{label} signingPreimage', vector['signingPreimage'], preimage)
        check(f'{label} wideSigHash', vector['wideSigHash'], lambda: H(preimage()))
        check(f'{label} sigHash', vector['sigHash'], lambda: H(preimage())[:32])
        check(f'{label} txHash', vector['txHash'], lambda: H(preimage())[:32])
        if 'txRoot' in vector:
            check(f'{label} txRoot', vector['txRoot'], lambda: root_of(TRANSACTION, tx))
        if 'payloadHash' in vector:
            check(f'{label} payloadHash', vector['payloadHash'], lambda: root_of(TRANSACTION, tx)[:32])
        if 'proofsRoot' in vector:
            check(f'{label} proofsRoot', vector['proofsRoot'], lambda: root_of(PROOFS, tx['proofs']))
        if 'proofRoots' in vector:
            check(f'{label} proofRoots', json.dumps(vector['proofRoots']),
                  lambda: json.dumps([hx(root_of(PBYTES, proof)) for proof in tx['proofs']]))
    for vector in receipts:
        check(f'receipt {vector["name"]} receiptRoot', vector['receiptRoot'],
              lambda: root_of(RECEIPT, ssz_receipt(vector)))
    return count, bad


def frame_tx(module, v):
    """The `FrameTx` of the EIP's frame_tx_hashes.py for a VALUE of TRANSACTION (the inverse of
    `ssz_transaction`: a proof frame gets its proof back in place of the proof's length)."""
    payload = v['payload']['value']
    proofs = iter(v['proofs'])
    frames = []
    for frame in payload['frames']:
        f = frame['value']
        data = from_hex(f['data'])
        if int(f['mode']) == PROOF:
            proof = from_hex(next(proofs))
            assert data[-4:] == len(proof).to_bytes(4, 'big')
            data = data[:-4] + proof
        frames.append(module.Frame(
            int(f['mode']), int(f['flags']), from_hex(f['target']),
            module.FrameGasAmounts(int(f['limits']['execution']), int(f['limits']['state'])), int(f['value']), data))
    assert next(proofs, None) is None
    return module.FrameTx(
        chain_id=int(payload['chain_id']), nonce_keys=[int(k) for k in payload['nonce_keys']],
        nonce=int(payload['nonce']), sender=from_hex(payload['sender']), frames=frames,
        fees=module.FrameTxFees(int(payload['fees']['max_fee']), int(payload['fees']['max_priority_fee_per_gas'])),
        blob_versioned_hashes=[from_hex(h) for h in payload['blob_versioned_hashes']])


def self_check_a_payload_roots(c, path):
    """Check A, continued: `payload_root` of the EIP's own frame_tx_hashes.py on every random Transaction."""
    spec = importlib.util.spec_from_file_location('frame_tx_hashes', path)
    module = importlib.util.module_from_spec(spec)
    sys.modules['frame_tx_hashes'] = module  # its dataclasses look the module up
    spec.loader.exec_module(module)
    count, bad = 0, []
    for case in c.files.get('eip8141', ()):
        if not case['name'].startswith('eip8141/transaction/'):
            continue
        count += 1
        want = module.payload_root(frame_tx(module, case['value']))
        got = root_of(FRAME_TRANSACTION_PAYLOAD, case['value']['payload'])
        if want != got:
            bad.append(f'{case["name"]}: frame_tx_hashes.payload_root {want.hex()}, transcription {got.hex()}')
    return count, bad


# ---------------------------------------------------------------------------
# The committed subset
# ---------------------------------------------------------------------------

# Numbers of chunks where a tree changes its shape: the ends of the binary trees
# of a progressive tree (1, 5, 21, 85, 341), and powers of two up to the largest
# block of chunks that ssz2 hashes at once.
CHUNK_EDGES = (0, 1, 2, 4, 5, 8, 16, 21, 64, 85, 341)


def near(n, edges):
    """The class of a number: the closest edge and the distance if this is at most 1, or the next larger edge."""
    edge = min(edges, key=lambda e: abs(n - e))
    if abs(n - edge) <= 1:
        return f'{edge}{n - edge:+}'
    return f'below {min((e for e in edges if e > n), default="infinity")}'


def sequence_features(t, elem, n, per_chunk):
    """The features of n elements or bits, per_chunk of which fit a chunk."""
    kind = t['kind']
    chunks = -(-n // per_chunk)
    yield kind, elem, 'chunks', near(chunks, CHUNK_EDGES)
    if per_chunk > 1 and chunks <= 22:  # 85 chunks take 7 kB, and 341 take 27 kB
        yield kind, 'chunks', near(chunks, CHUNK_EDGES), 'last chunk', near(n % per_chunk, (0, 1, per_chunk - 1))
    if 'limit' in t:
        limit = -(-t['limit'] // per_chunk)
        yield kind, elem, 'depth', max(0, limit - 1).bit_length()
        yield kind, elem, 'left', near(t['limit'] - n, (0,))


def features(t, v, parent=None):
    """The features of a case or of a part of it, on which the choice of the committed subset depends."""
    kind = 'None' if t is None else tname(t) if is_basic(t) else t['kind']
    yield 'type', kind, 'in', parent
    if t is None:
        return
    if is_basic(t):
        yield kind, near(int(v), (0, (1 << t.get('bits', 1)) - 1))
    elif kind in ('vector', 'list', 'progressive_list'):
        elem = t['elem']
        per_chunk = CHUNK // size_of(elem) if is_basic(elem) else 1
        if is_bytes(t):
            yield from sequence_features(t, 'byte', len(v) // 2 - 1, per_chunk)
            return
        yield from sequence_features(t, tname(elem) if is_basic(elem) else elem['kind'], len(v), per_chunk)
        for x in v:
            yield from features(elem, x, kind)
    elif kind in ('bitvector', 'bitlist', 'progressive_bitlist'):
        yield from sequence_features(t, 'bit', len(v), 8 * CHUNK)
        yield kind, 'last byte', len(v) % 8
    elif kind in ('container', 'progressive_container'):
        active_fields = t.get('active_fields', [1] * len(t['fields']))
        yield kind, near(len(active_fields), CHUNK_EDGES), 'gaps', 0 in active_fields
        for field in t['fields']:
            yield from features(field['type'], v[field['name']], kind)
    else:
        selector, options = v['selector'], t['options']
        yield kind, 'options', near(len(options), (1, 127))
        yield kind, 'selector', near(selector, (0, 127))
        yield from features(options[selector if kind == 'union' else str(selector)], v['value'], kind)


def select_subset(c):
    """Drops all cases that are not in the committed subset. Returns the number of features."""
    cases = [case for family in FAMILIES for case in c.files.get(family, ())]
    seen, kept = set(), set()
    for case in sorted(cases, key=lambda case: len(json.dumps(case))):  # stable, so that the result is unique
        new = set(features(case['type'], case['value'])) - seen
        if new or case['name'].startswith('eip8141/vector/'):
            seen |= new
            kept.add(case['name'])
    for family, cases in c.files.items():
        c.files[family] = [case for case in cases if case['name'] in kept]
    return len(seen)


def kinds_of(t, out=None):
    out = set() if out is None else out
    if t is not None:
        out.add(t['kind'])
        for child in [t.get('elem')] + [f['type'] for f in t.get('fields', ())]:
            kinds_of(child, out)
        options = t.get('options', ())
        for child in options.values() if isinstance(options, dict) else options:
            kinds_of(child, out)
    return out


def self_check_b(c):
    """Check B: the transcription in the profile sha256/32 against remerkleable, case by case.
    Returns the number of cases compared, the mismatches and the cases the library could not build."""
    library = Library()
    covered = set()  # kinds that an EIP-8526 test vector covers in check A
    for _, t, _, _ in EIP8526_CASES:
        kinds_of(t, covered)
    count, bad, unbuilt = 0, [], []
    for family in FAMILIES:
        kept = []
        for case in c.files.get(family, ()):
            t, v = case['type'], case['value']
            try:
                want = library.root(t, v)
            except Exception as e:
                keep = kinds_of(t) <= covered
                unbuilt.append(f'{case["name"]} ({"kept" if keep else "dropped"}): {type(e).__name__}: {str(e)[:100]}')
                if keep:
                    kept.append(case)
                continue
            count += 1
            got = hash_tree_root(SHA256, t, v)
            if want != got:
                bad.append(f'{case["name"]}: remerkleable {want.hex()}, transcription {got.hex()}')
            kept.append(case)
        if family in c.files:
            c.files[family] = kept
    return count, bad, unbuilt


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

FAMILIES = ('basic', 'bytes', 'uints', 'bits', 'containers', 'progressive_containers', 'unions',
            'composite_sequences', 'eip8141', 'random')


def build_corpus(specs, families=FAMILIES):
    generators = {
        'basic': gen_basic, 'bytes': gen_bytes, 'uints': gen_uints, 'bits': gen_bits, 'containers': gen_containers,
        'progressive_containers': gen_progressive_containers, 'unions': gen_unions,
        'composite_sequences': gen_composite_sequences, 'eip8141': lambda c: gen_eip8141(c, specs),
        'random': gen_random}
    c = Corpus()
    for family in FAMILIES:  # each family has its own random stream, so a subset gives the same cases
        if family in families:
            generators[family](c)
    return c


def main():
    global SEED, RANDOM_CASES, EIP8141_CASES
    parser = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    parser.add_argument('--specs', default=DEFAULT_SPECS, help='spec bundle with ssz-pr-12845/')
    parser.add_argument('--out', default=os.path.dirname(os.path.abspath(__file__)), help='output directory')
    parser.add_argument('--frame-tx-hashes', help='frame_tx_hashes.py of EIPs PR 12845 '
                        '(default <specs>/ssz-pr-12845/assets/frame_tx_hashes.py)')
    parser.add_argument('--no-crosscheck', action='store_true',
                        help='skip check B (sha256/32 against remerkleable); needs no library')
    parser.add_argument('--seed', type=int, default=DEFAULT_SEED,
                        help='seed of every random choice; a non-default seed appends @<seed> to the case names')
    parser.add_argument('--random-cases', type=int, default=RANDOM_CASES, help='cases of the random family')
    parser.add_argument('--eip8141-cases', type=int, default=EIP8141_CASES,
                        help='random transactions, and as many random receipts, of the eip8141 family')
    parser.add_argument('--families', default=','.join(FAMILIES), help='comma-separated families to write')
    parser.add_argument('--full', action='store_true', help='write all cases instead of the committed subset')
    args = parser.parse_args()
    sys.dont_write_bytecode = True  # frame_tx_hashes.py is imported from a read-only bundle
    SEED, RANDOM_CASES, EIP8141_CASES = args.seed, args.random_cases, args.eip8141_cases
    families = args.families.split(',')
    if not set(families) <= set(FAMILIES):
        sys.exit(f'abort: unknown family in {args.families}; known: {", ".join(FAMILIES)}')

    def abort(what, bad):
        sys.exit(f'abort: {what}; nothing written ({len(bad)} mismatches)\n  ' + '\n  '.join(bad[:40]))

    count, bad = self_check_a(args.specs)
    if bad:
        abort('check A: the transcription disagrees with the EIPs', bad)
    print(f'check A (shake256_320/40): {count} EIP vector assertions passed')

    c = build_corpus(args.specs, families)
    assert set(c.files) <= set(families)
    path = args.frame_tx_hashes or os.path.join(args.specs, 'ssz-pr-12845', 'assets', 'frame_tx_hashes.py')
    count, bad = self_check_a_payload_roots(c, path)
    if bad:
        abort('check A: the transcription disagrees with frame_tx_hashes.py', bad)
    print(f'check A (shake256_320/40): payload_root of frame_tx_hashes.py equal for {count} random transactions')

    if args.no_crosscheck:
        print('check B (sha256/32 against remerkleable): SKIPPED (--no-crosscheck)')
    else:
        count, bad, unbuilt = self_check_b(c)
        if bad:
            abort('check B: the transcription disagrees with remerkleable', bad)
        print(f'check B (sha256/32): {count} cases equal to remerkleable v{LIB_VERSION}; '
              f'{len(unbuilt)} cases the library could not build')
        for line in unbuilt:
            print(f'  not cross-checked: {line}')
    if not args.full:
        total = sum(len(cases) for cases in c.files.values())
        count = select_subset(c)
        print(f'subset: {sum(len(cases) for cases in c.files.values())} of {total} cases have all {count} features')
    encoded = {family: c.encode(family) for family in FAMILIES if family in c.files}
    for family, data in encoded.items():
        with open(os.path.join(args.out, f'{family}.json'), 'wb') as f:
            f.write(data)
        print(f'{family}.json: {len(c.files[family])} cases, {len(data)} bytes')
    print(f'total: {sum(len(cases) for cases in c.files.values())} cases, '
          f'{sum(len(data) for data in encoded.values())} bytes')


if __name__ == '__main__':
    main()

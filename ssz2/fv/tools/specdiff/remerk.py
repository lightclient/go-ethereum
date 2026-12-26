"""The reference in the SHA-256 profile (32-byte chunks) against remerkleable v0.1.33, on the same types
and values as the comparison with Lean. Also: which types each of them refuses."""
import collections, os, random, sys
sys.dont_write_bytecode = True
sys.path.insert(0, os.environ['REMERKLEABLE'])  # a checkout of remerkleable v0.1.33
from remerkleable.basic import uint8, uint16, uint32, uint64, uint128, uint256, boolean, byte
from remerkleable.complex import Container, Vector, List
from remerkleable.bitfields import Bitvector, Bitlist
from remerkleable.byte_arrays import ByteVector, ByteList
from remerkleable.union import Union
from remerkleable.progressive import ProgressiveList, ProgressiveBitlist, ProgressiveContainer, CompatibleUnion
import ref, gen

UINT = {8: uint8, 16: uint16, 32: uint32, 64: uint64, 128: uint128, 256: uint256}
cache = {}


def ty(t):
    if t not in cache:
        cache[t] = _ty(t)
    return cache[t]


def _ty(t):
    k = t[0]
    if k == 'uint':
        return UINT[t[1]]
    if k == 'byte':
        return byte
    if k == 'boolean':
        return boolean
    if k == 'vector':
        return ByteVector[t[2]] if t[1] == gen.BYTE else Vector[ty(t[1]), t[2]]
    if k == 'list':
        return ByteList[t[2]] if t[1] == gen.BYTE else List[ty(t[1]), t[2]]
    if k == 'plist':
        return ProgressiveList[ty(t[1])]
    if k == 'bitvector':
        return Bitvector[t[1]]
    if k == 'bitlist':
        return Bitlist[t[1]]
    if k == 'pbitlist':
        return ProgressiveBitlist
    if k == 'container':
        return type('C', (Container,), {'__annotations__': {n: ty(f) for n, f in t[1]}})
    if k == 'pcontainer':
        return type('P', (ProgressiveContainer(active_fields=list(t[1])),), {'__annotations__': {n: ty(f) for n, f in t[2]}})
    if k == 'union':
        return Union[tuple(None if o is None else ty(o) for o in t[1])]
    if k == 'cunion':
        return CompatibleUnion({s: ty(o) for s, o in t[1]})
    raise ValueError(k)


def val(t, v):
    k = t[0]
    T = ty(t)
    if k in ('uint', 'byte', 'boolean'):
        return T(v)
    if k in ('vector', 'list', 'plist'):
        if t[1] == gen.BYTE and k != 'plist':
            return T(bytes(v))
        vs = [val(t[1], x) for x in v]
        return T(vs) if vs else T()
    if k in ('bitvector', 'bitlist', 'pbitlist'):
        return T(v[1]) if v[1] else T()
    if k in ('container', 'pcontainer'):
        return T(**{n: val(f, x) for (n, f), x in zip(t[-1], v[1])})
    if k == 'union':
        o = t[1][v[1]]
        return T(selector=v[1], value=None if o is None else val(o, v[2]))
    if k == 'cunion':
        return T(selector=v[1], data=val(dict(t[1])[v[1]], v[2]))


if __name__ == '__main__':
    r = random.Random(1)
    cases = list(gen.edges(r, big=False))
    for i in range(int(sys.argv[1]) if len(sys.argv) > 1 else 1500):
        t = gen.rtype(r, 1 + i % 3)
        if not ref.illegal(t) and len(gen.ft(t)) < 3000:
            cases += [(t, gen.value(r, t)) for _ in range(2)]
    ok, bad, err = 0, [], collections.Counter()
    for t, v in cases:
        if t[0] == 'pcontainer' and len(t[1]) >= 256:
            err['pcontainer with 256 entries or more'] += 1
            continue
        want = ref.SHA.hash_tree_root(t, v)
        try:
            got = bytes(val(t, v).hash_tree_root())
        except Exception as e:
            err[f'{t[0]}: {type(e).__name__}: {str(e)[:80]}'] += 1
            continue
        if got == want:
            ok += 1
        else:
            bad.append((t, v, got.hex(), want.hex()))
    print(len(cases), 'cases, equal:', ok, 'different:', len(bad), 'not built:', dict(err.most_common(12)))
    for b in bad[:5]:
        print(str(b)[:400])

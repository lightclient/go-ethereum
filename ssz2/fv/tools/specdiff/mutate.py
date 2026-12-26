"""Do the cases notice a wrong specification? Each mutation is one plausible misreading of a text, made in
the reference. The number is how many cases then differ from the Lean specification."""
import random, collections
import ref, gen
from diff import run
from gen import ft, fv

r = random.Random(1)
cases = [(t, v) for t, v in gen.edges(r, big=False)]
for i in range(900):
    t = gen.rtype(r, 1 + i % 3)
    if not ref.illegal(t) and len(ft(t)) < 3000:
        cases.append((t, gen.value(r, t)))
nv = [(t, w) for t, v in cases[::9] if len(str(v)) < 3000 for w in gen.nonvalues(r, t, v)]
lean = [l.split(' ')[1] for l in run([f'htr {ft(t)} {fv(v)}' for t, v in cases + nv])]
P = ref.Profile


def count(cls):
    p = cls(ref.shake256_320, 40)
    n = 0
    for (t, v), l in zip(cases + nv, lean):
        if ref.illegal(t, compat=False):
            want = 'none'
        else:
            try:
                want = p.hash_tree_root(t, v).hex()
            except (ref.NotAValue, ref.LimitError):
                want = 'none'
            except Exception as e:
                want = type(e).__name__
        n += want != l
    return n


print('cases:', len(cases), 'non-values:', len(nv), ' unchanged reference:', count(P))


class Swap(P):  # merkleize_progressive as hash(b, a)
    def merkleize_progressive(self, cs, n=1, L=False):
        if not cs: return bytes(40)
        return self.hash(self.merkleize_progressive(cs[n:], n * 4), self.merkleize(cs[:n], n))
class Double(P):  # subtrees of 1, 2, 4, ... leaves
    def merkleize_progressive(self, cs, n=1, L=False):
        if not cs: return bytes(40)
        return self.hash(self.merkleize(cs[:n], n), self.merkleize_progressive(cs[n:], n * 2))
class NoTerminator(P):  # a tree that ends at a boundary without the terminating zeroed chunk
    def merkleize_progressive(self, cs, n=1, L=False):
        if not cs: return bytes(40)
        a = self.merkleize(cs[:n], n)
        return a if len(cs) <= n else self.hash(a, self.merkleize_progressive(cs[n:], n * 4))
class Dense(P):  # pack of the SSZ specification: values of 16 and 32 bytes cross chunks
    def pack(self, b, vs):
        d = b''.join(ref.serialize_basic(b, v) for v in vs)
        d += bytes(-len(d) % 40)
        return [d[i:i + 40] for i in range(0, len(d), 40)]
class DenseCount(P):  # chunk_count of the SSZ specification at 40 bytes
    def chunk_count(self, t):
        if t[0] == 'list' and ref.is_basic(t[1]): return (t[2] * ref.size_of(t[1]) + 39) // 40
        return P.chunk_count(self, t)
class Bits256(P):  # 256 bits per chunk
    def chunk_count(self, t):
        return (t[1] + 255) // 256 if t[0] in ('bitlist', 'bitvector') else P.chunk_count(self, t)
class Msb(P):  # the first bit is the most significant one
    def pack_bits(self, bits):
        a = [0] * ((len(bits) + 7) // 8)
        for i, x in enumerate(bits): a[i // 8] |= int(x) << (7 - i % 8)
        return self.pack(('byte',), a)
class Delimiter(P):  # the delimiting bit is hashed
    def pack_bits(self, bits): return P.pack_bits(self, list(bits) + [True])
class NoLimit(P):  # lists are padded to their length
    def merkleize(self, cs, limit=None, literal=False): return P.merkleize(self, cs, None)
class BigEndian(P):
    def mix_in_length(self, root, n): return self.hash(root, n.to_bytes(32, 'big'))
class NoLength(P):
    def mix_in_length(self, root, n): return root
class SelectorPlusOne(P):
    def mix_in_selector(self, root, s): return self.hash(root, bytes([s + 1]))
class Compact(P):  # the formula of simple-serialize.md read literally: no zeroed chunk for a 0
    def hash_tree_root(self, t, v, L=False):
        if t[0] == 'pcontainer' and isinstance(v, tuple) and v[0] == 'fields' and len(v[1]) == len(t[2]):
            roots = [self.hash_tree_root(f, x) for (_, f), x in zip(t[2], v[1])]
            return self.mix_in_active_fields(self.merkleize_progressive(roots), t[1])
        return P.hash_tree_root(self, t, v, L)
class NoActive(P):
    def mix_in_active_fields(self, root, a): return root
class Unpacked(P):  # the other one of two overlapping patterns: basic elements as composite ones
    kinds = ('vector', 'list', 'plist')
    def hash_tree_root(self, t, v, L=False):
        if t[0] in self.kinds and ref.is_basic(t[1]) and isinstance(v, list):
            roots = [self.hash_tree_root(t[1], x) for x in v]
            if t[0] == 'vector':
                if len(v) != t[2]: raise ref.NotAValue
                return self.merkleize(roots)
            if t[0] == 'list':
                if len(v) > t[2]: raise ref.NotAValue
                return self.mix_in_length(self.merkleize(roots, t[2]), len(v))
            return self.mix_in_length(self.merkleize_progressive(roots), len(v))
        return P.hash_tree_root(self, t, v, L)
class UnpackedV(Unpacked): kinds = ('vector',)
class UnpackedL(Unpacked): kinds = ('list',)
class UnpackedP(Unpacked): kinds = ('plist',)
class ChunkLimit(P):  # merkleize alone decides whether a list is too long
    def hash_tree_root(self, t, v, L=False):
        if t[0] == 'bitlist' and isinstance(v, tuple) and v[0] == 'bits':
            return self.mix_in_length(self.merkleize(self.pack_bits(v[1]), self.chunk_count(t)), len(v[1]))
        if t[0] == 'list' and ref.is_basic(t[1]) and isinstance(v, list):
            return self.mix_in_length(self.merkleize(self.pack(t[1], v), self.chunk_count(t)), len(v))
        return P.hash_tree_root(self, t, v, L)


for c in (Swap, Double, NoTerminator, Dense, DenseCount, Bits256, Msb, Delimiter, NoLimit, BigEndian, NoLength,
          SelectorPlusOne, Compact, NoActive, UnpackedV, UnpackedL, UnpackedP, ChunkLimit):
    print(f'{c.__name__:16}', count(c))

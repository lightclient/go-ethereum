"""hash_tree_root under Hasher.shake256_320, written from the texts only: the SSZ specification
(simple-serialize.md), EIP-7916, EIP-7495, EIP-8016, EIP-8526, EIP-6493. Each function quotes its
sentences. A profile (H, BYTES_PER_CHUNK) is a parameter, so that the structure can be compared with
remerkleable in the SHA-256 profile.

Types:  ('uint', bits) ('byte',) ('boolean',) ('vector', t, N) ('list', t, N) ('plist', t)
        ('bitvector', N) ('bitlist', N) ('pbitlist',) ('container', ((name, t), ...))
        ('pcontainer', (0/1, ...), ((name, t), ...)) ('union', (t or None, ...))
        ('cunion', ((selector, t), ...))
Values: int, bool, list of values, list of bools, (selector, value or None)
"""
import hashlib


class Illegal(Exception):
    pass


class NotAValue(Exception):
    pass


class LimitError(Exception):
    pass


BASIC = ('uint', 'byte', 'boolean')


def is_basic(t):
    return t[0] in BASIC


def size_of(b):
    """`size_of(B)`: the length, in bytes, of the serialized form of the basic type."""
    return b[1] // 8 if b[0] == 'uint' else 1


def serialize_basic(b, v):
    if b[0] == 'boolean':
        # assert value in (True, False); return b"\x01" if value is True else b"\x00"
        if v is not True and v is not False:
            raise NotAValue('boolean')
        return b'\x01' if v is True else b'\x00'
    if type(v) is not int or v < 0 or v >= 2 ** (8 * size_of(b)):
        raise NotAValue('uint')
    return v.to_bytes(size_of(b), 'little')  # value.to_bytes(N // BITS_PER_BYTE, "little")


def next_pow_of_two(i):
    """the next power of 2 of `i`, if not already a power of 2, with 0 mapping to 1"""
    p = 1
    while p < i:
        p *= 2
    return p


class Profile:
    def __init__(self, H, bytes_per_chunk):
        self.H = H
        self.C = bytes_per_chunk
        self.zeros = [bytes(self.C)]

    # EIP-8526: Given `a` and `b` of at most `BYTES_PER_CHUNK` bytes each, right-pad each with zeroes
    # to `BYTES_PER_CHUNK` bytes and return `H(a + b)`.
    def hash(self, a, b):
        assert len(a) <= self.C and len(b) <= self.C
        return self.H(a + bytes(self.C - len(a)) + b + bytes(self.C - len(b)))

    def zero_root(self, depth):
        while len(self.zeros) <= depth:
            self.zeros.append(self.hash(self.zeros[-1], self.zeros[-1]))
        return self.zeros[depth]

    # EIP-8526 chunk_count(type)
    def chunk_count(self, t):
        k = t[0]
        if is_basic(t):
            return 1
        if k in ('bitlist', 'bitvector'):
            return (t[1] + 8 * self.C - 1) // (8 * self.C)
        if k in ('list', 'vector'):
            if is_basic(t[1]):
                n = self.C // size_of(t[1])
                return (t[2] + n - 1) // n
            return t[2]
        if k == 'container':
            return len(t[1])
        raise ValueError(k)  # "`chunk_count` is not called with" the progressive types and unions

    # EIP-8526 pack(values)
    def pack(self, b, values):
        n = self.C // size_of(b)
        groups, rest = [], list(values)
        while rest:  # the last group can hold fewer, and no values give no group
            groups.append(rest[:n])
            rest = rest[n:]
        out = []
        for g in groups:
            data = b''.join(serialize_basic(b, v) for v in g)
            out.append(data + bytes(self.C - len(data)))
        return out

    # pack_bits(bits): get `bitfield_bytes` by packing them in bytes and aligning to the start. The
    # length-delimiting bit for bitlists is excluded. Then return `pack(bitfield_bytes)`.
    def pack_bits(self, bits):
        array = [0] * ((len(bits) + 7) // 8)
        for i in range(len(bits)):
            array[i // 8] |= int(bits[i]) << (i % 8)
        return self.pack(('byte',), array)

    def merkleize(self, chunks, limit=None, literal=False):
        # if no limit: pad to next_pow_of_two(len(chunks)); if limit >= len(chunks): to
        # next_pow_of_two(limit); if limit < len(chunks): raise an error
        if limit is None:
            width = next_pow_of_two(len(chunks))
        elif limit >= len(chunks):
            width = next_pow_of_two(limit)
        else:
            raise LimitError('input exceeds limit')
        if literal:
            level = list(chunks) + [bytes(self.C)] * (width - len(chunks))
            while len(level) > 1:
                level = [self.hash(level[2 * i], level[2 * i + 1]) for i in range(len(level) // 2)]
            return level[0]
        # "virtually for memory efficiency"
        depth = width.bit_length() - 1
        level = list(chunks)
        for d in range(depth):
            if len(level) % 2:
                level.append(self.zero_root(d))
            level = [self.hash(level[2 * i], level[2 * i + 1]) for i in range(len(level) // 2)]
        return level[0] if level else self.zero_root(depth)

    # EIP-7916 merkleize_progressive(chunks, num_leaves=1)
    def merkleize_progressive(self, chunks, num_leaves=1, literal=False):
        if len(chunks) == 0:
            return bytes(self.C)  # a zeroed chunk
        a = self.merkleize(chunks[:num_leaves], num_leaves, literal)
        b = self.merkleize_progressive(chunks[num_leaves:], num_leaves * 4, literal)
        return self.hash(a, b)

    # mix_in_length: "uint256" little-endian serialization
    def mix_in_length(self, root, length):
        return self.hash(root, length.to_bytes(32, 'little'))

    # mix_in_selector: "uint8" serialization
    def mix_in_selector(self, root, selector):
        return self.hash(root, selector.to_bytes(1, 'little'))

    # EIP-7495: hash(root, merkleize(pack_bits(active_fields), limit=1))
    def mix_in_active_fields(self, root, active_fields):
        return self.hash(root, self.merkleize(self.pack_bits(active_fields), limit=1))

    def hash_tree_root(self, t, v, literal=False):
        k = t[0]
        L = literal
        def htr(t, v):
            return self.hash_tree_root(t, v, L)
        if is_basic(t):
            return self.merkleize(self.pack(t, [v]))
        if k == 'vector':
            if not isinstance(v, list) or len(v) != t[2]:
                raise NotAValue('vector')
            if is_basic(t[1]):
                return self.merkleize(self.pack(t[1], v), literal=L)
            return self.merkleize([htr(t[1], e) for e in v], literal=L)
        if k == 'list':
            if not isinstance(v, list) or len(v) > t[2]:
                raise NotAValue('list')
            if is_basic(t[1]):
                return self.mix_in_length(self.merkleize(self.pack(t[1], v), self.chunk_count(t), L), len(v))
            return self.mix_in_length(self.merkleize([htr(t[1], e) for e in v], self.chunk_count(t), L), len(v))
        if k == 'plist':
            if not isinstance(v, list):
                raise NotAValue('plist')
            if is_basic(t[1]):
                return self.mix_in_length(self.merkleize_progressive(self.pack(t[1], v), 1, L), len(v))
            return self.mix_in_length(self.merkleize_progressive([htr(t[1], e) for e in v], 1, L), len(v))
        if k in ('bitvector', 'bitlist', 'pbitlist'):
            if not isinstance(v, tuple) or v[0] != 'bits':
                raise NotAValue('bits')
            bits = v[1]
            if k == 'bitvector':
                if len(bits) != t[1]:
                    raise NotAValue('bitvector')
                return self.merkleize(self.pack_bits(bits), self.chunk_count(t), L)
            if k == 'bitlist':
                if len(bits) > t[1]:
                    raise NotAValue('bitlist')
                return self.mix_in_length(self.merkleize(self.pack_bits(bits), self.chunk_count(t), L), len(bits))
            return self.mix_in_length(self.merkleize_progressive(self.pack_bits(bits), 1, L), len(bits))
        if k in ('container', 'pcontainer'):
            fields = t[-1]
            if not isinstance(v, tuple) or v[0] != 'fields' or len(v[1]) != len(fields):
                raise NotAValue('container')
            roots = [htr(ft, fv) for (_, ft), fv in zip(fields, v[1])]
            if k == 'container':
                return self.merkleize(roots, literal=L)
            # field_roots contains hash_tree_root(field) for each active position and a zeroed chunk
            # for each inactive position
            it = iter(roots)
            field_roots = [next(it) if a else bytes(self.C) for a in t[1]]
            return self.mix_in_active_fields(self.merkleize_progressive(field_roots, 1, L), t[1])
        if k == 'union':
            if not isinstance(v, tuple) or v[0] != 'union':
                raise NotAValue('union')
            _, selector, value = v
            if selector >= len(t[1]):
                raise NotAValue('selector')
            option = t[1][selector]
            if value is None:
                # "if value.value is None: assert value.selector == 0"
                if option is not None or selector != 0:
                    raise NotAValue('None')
                return self.mix_in_selector(bytes(self.C), 0)
            if option is None:
                raise NotAValue('value of None')
            return self.mix_in_selector(htr(option, value), selector)
        if k == 'cunion':
            if not isinstance(v, tuple) or v[0] != 'union' or v[2] is None:
                raise NotAValue('cunion')
            _, selector, value = v
            options = dict(t[1])
            if selector not in options:
                raise NotAValue('selector')
            return self.mix_in_selector(htr(options[selector], value), selector)
        raise ValueError(k)


# "Illegal types" of the SSZ specification, EIP-7495 and EIP-8016, and the rules of "Union".
def illegal(t, max_active=320, union_options=128, compat=True, inner=True):
    """The reasons for which the type is illegal, an empty list if it is legal."""
    out = []
    kw = dict(max_active=max_active, union_options=union_options, compat=compat, inner=inner)
    k = t[0]
    children = []
    if k == 'vector':
        if t[2] == 0:
            out.append('empty vector')
        children = [t[1]]
    elif k == 'bitvector':
        if t[1] == 0:
            out.append('empty bitvector')
    elif k in ('list', 'plist'):
        children = [t[1]]
    elif k == 'container':
        if len(t[1]) == 0:
            out.append('container without fields')
        children = [f for _, f in t[1]]
    elif k == 'pcontainer':
        active, fields = t[1], t[2]
        if len(fields) == 0:
            out.append('progressive container without fields')
        if len(active) > max_active:
            out.append('too many active_fields')
        if len(active) and active[-1] == 0:
            out.append('active_fields end in 0')
        if sum(active) != len(fields):
            out.append('count of 1')
        children = [f for _, f in fields]
    elif k == 'union':
        if any(o is None for o in t[1][1:]):
            out.append('None not first')
        if len(t[1]) == 0:
            out.append('union without options')
        if len(t[1]) >= 1 and t[1][0] is None and len(t[1]) < 2:
            out.append('only None')
        if union_options is not None and len(t[1]) > union_options:
            out.append('selectors above 127')
        children = [o for o in t[1] if o is not None]
    elif k == 'cunion':
        if len(t[1]) == 0:
            out.append('compatible union without options')
        if any(not 1 <= s <= 127 for s, _ in t[1]):
            out.append('selector range')
        if len({s for s, _ in t[1]}) != len(t[1]):
            out.append('not a dict')  # `{selector: type}` cannot have a key twice
        if compat:
            opts = [o for _, o in t[1]]
            for i in range(len(opts)):
                for j in range(i):
                    if not compatible(opts[i], opts[j]):
                        out.append('incompatible options')
                        break
        children = [o for _, o in t[1]]
    if inner:
        for c in children:
            if illegal(c, **kw):
                out.append('illegal inner type')
                break
    return out


# "Compatible Merkleization" of the SSZ specification and EIP-8016
def compatible(a, b):
    if a == b:
        return True  # Types are compatible with themselves.
    u8 = (('byte',), ('uint', 8))
    if a in u8 and b in u8:
        return True
    if a[0] != b[0]:
        return False
    k = a[0]
    if k in ('bitlist', 'bitvector'):
        return a[1] == b[1]
    if k in ('list', 'vector'):
        return a[2] == b[2] and compatible(a[1], b[1])
    if k == 'plist':
        return compatible(a[1], b[1])
    if k == 'container':
        return [n for n, _ in a[1]] == [n for n, _ in b[1]] and all(
            compatible(x, y) for (_, x), (_, y) in zip(a[1], b[1]))
    if k == 'pcontainer':
        def at(t):
            it = iter(t[2])
            return {i: next(it) for i, x in enumerate(t[1]) if x}
        fa, fb = at(a), at(b)
        shared = set(fa) & set(fb)
        for i in shared:
            if fa[i][0] != fb[i][0] or not compatible(fa[i][1], fb[i][1]):
                return False
        na = {n for i, (n, _) in fa.items() if i not in shared}
        nb = {n for i, (n, _) in fb.items() if i not in shared}
        allb = {n for n, _ in fb.values()}
        alla = {n for n, _ in fa.values()}
        return not (na & allb) and not (nb & alla)
    if k == 'cunion':
        opts = [o for _, o in a[1]] + [o for _, o in b[1]]
        return all(compatible(x, y) for x in opts for y in opts)
    return False  # All other types are incompatible.


def shake256_320(data):
    return hashlib.shake_256(data).digest(40)


SHAKE = Profile(shake256_320, 40)
SHA = Profile(lambda d: hashlib.sha256(d).digest(), 32)


# EIP-6493
def compute_signing_hash(object_root, domain):
    assert len(object_root) == 40 and len(domain) == 40
    # SigningData(object_root, domain).encode_bytes(): a container of two fixed-size fields
    return shake256_320(b'\x81' + object_root + domain)


def compute_ssz_sig_hash(object_root, domain_type):
    assert len(domain_type) == 4
    return compute_signing_hash(object_root, domain_type + b'\x00' * 36)


def hash_tree_root(t, v, **rules):
    """The root, or None if the type is illegal or the value is not of the type."""
    if illegal(t, **rules):
        return None
    try:
        return SHAKE.hash_tree_root(t, v)
    except (NotAValue, LimitError):
        return None

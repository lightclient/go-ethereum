"""The helper functions of the specification against the reference, one by one."""
import hashlib, os, random
import ref
from ref import SHAKE as P
from diff import run

r = random.Random(7)
h = lambda b: b.hex() or '-'
bs = lambda b: ''.join('1' if x else '0' for x in b) or '-'
rb = lambda n: bytes(r.randrange(256) for _ in range(n))
total = 0


def check(name, lines, want):
    global total
    got = run(lines)
    bad = [(l, g, w) for l, g, w in zip(lines, got, want) if g != w]
    total += len(bad)
    print(f'{name}: {len(lines)} cases, {len(bad)} differences')
    for b in bad[:3]:
        print('   ', str(b)[:300])


# SHAKE256 (FIPS 202 through hashlib/OpenSSL)
lines, want = [], []
for n in list(range(0, 420)) + [543, 544, 545, 680, 1000, 4096]:
    m = rb(n)
    for d in (40, r.choice([0, 1, 32, 135, 136, 137, 271, 272, 273, 500])):
        lines.append(f'shake {d} {h(m)}')
        want.append(h(hashlib.shake_256(m).digest(d)))
    lines.append(f'h320 {h(m)}')
    want.append(hashlib.shake_256(m).hexdigest(40))
check('SHAKE256 of 0 to 419 bytes and more, several output lengths', lines, want)

# hash(a, b): every pair of lengths up to 40
lines, want = [], []
for a in range(41):
    for b in range(41):
        x, y = rb(a), rb(b)
        lines.append(f'hash {h(x)} {h(y)}')
        want.append(P.hash(x, y).hex())
        assert P.hash(x, y) == hashlib.shake_256(x.ljust(40, b'\0') + y.ljust(40, b'\0')).digest(40)
check('hash(a, b) for every pair of lengths of 0 to 40 bytes', lines, want)


def mk(cs, limit):
    try:
        return P.merkleize(cs, limit, literal=True).hex()
    except ref.LimitError:
        return 'none'


# merkleize: every number of chunks and every limit up to 40, padded literally in the reference
lines, want = [], []
for n in range(41):
    cs = [rb(40) for _ in range(n)]
    body = ' '.join([str(n)] + [h(c) for c in cs])
    lines.append('mk ' + body)
    want.append(mk(cs, None))
    for limit in list(range(41)) + [63, 64, 65, 127, 128, 129, 1000, 1024, 1025]:
        lines.append(f'mkl {limit} {body}')
        want.append(mk(cs, limit))
check('merkleize for 0 to 40 chunks, without a limit and with limits of 0 to 40 and up to 1025', lines, want)

# merkleize_progressive: every number of chunks up to 400, then the next boundary (341 + 1024 = 1365)
lines, want = [], []
for n in list(range(400)) + [1364, 1365, 1366]:
    cs = [rb(40) for _ in range(n)]
    lines.append(' '.join(['mp', str(n)] + [h(c) for c in cs]))
    want.append(P.merkleize_progressive(cs, literal=True).hex())
check('merkleize_progressive for 0 to 399 and 1364 to 1366 chunks', lines, want)

# pack: every size, 0 to 3 chunks and one element more
lines, want = [], []
for b in (('boolean',), ('byte',), ('uint', 8), ('uint', 16), ('uint', 32), ('uint', 64), ('uint', 128), ('uint', 256)):
    s = ref.size_of(b)
    for n in range(3 * (40 // s) + 2):
        vs = [r.choice([0, 1, 256 ** s - 1, r.randrange(256 ** s)]) if b[0] != 'boolean' else r.random() < .5 for _ in range(n)]
        lines.append(' '.join(['pack', str(s), str(n)] + [str(int(v)) for v in vs]))
        want.append(' '.join(c.hex() for c in P.pack(b, vs)))
check('pack for every basic type, 0 elements to 3 chunks and 1 element', lines, want)

lines, want = [], []
for n in range(1000):
    v = [r.random() < .5 for _ in range(n)]
    lines.append('packbits ' + bs(v))
    want.append(' '.join(c.hex() for c in P.pack_bits(v)))
check('pack_bits for 0 to 999 bits', lines, want)

big = [2 ** k + d for k in range(1, 300) for d in (-1, 0, 1)] + [r.randrange(2 ** r.randint(1, 300)) for _ in range(2000)]
lines, want = [], []
for b in (('byte',), ('uint', 16), ('uint', 32), ('uint', 64), ('uint', 128), ('uint', 256)):
    for n in list(range(2000)) + big:
        lines.append(f'ccb {ref.size_of(b)} {n}')
        want.append(str(P.chunk_count(('list', b, n))))
for n in list(range(5000)) + big:
    lines.append(f'ccbits {n}')
    want.append(str(P.chunk_count(('bitlist', n))))
check('chunk_count for N of 0 to 1999 (bits: 4999), powers of two up to 2**299 and their neighbours, random N', lines, want)

lines, want = [], []
for n in list(range(70000)) + big:
    lines.append(f'depth {n}')
    p = ref.next_pow_of_two(n)
    want.append(str(p.bit_length() - 1))
check('next_pow_of_two as depthFor for 0 to 69999, powers of two up to 2**299 and their neighbours, random', lines, want)
assert [ref.next_pow_of_two(i) for i in (0, 1, 2, 3, 4, 6, 9)] == [1, 1, 2, 4, 4, 8, 16]  # "Examples"

root = rb(40)
ns = list(range(300)) + [2 ** 32, 2 ** 63, 2 ** 64 - 1, 2 ** 64, 2 ** 128 + 5, 2 ** 256 - 1]
check('mix_in_length', [f'mixlen {h(root)} {n}' for n in ns], [P.mix_in_length(root, n).hex() for n in ns])
ns = range(256)
check('mix_in_selector for every uint8', [f'mixsel {h(root)} {n}' for n in ns], [P.mix_in_selector(root, n).hex() for n in ns])
lines, want = [], []
for n in range(330):
    a = [r.randint(0, 1) for _ in range(n)]
    lines.append(f'mixaf {h(root)} {bs(a)}')
    try:
        want.append(P.mix_in_active_fields(root, a).hex())
    except ref.LimitError:
        want.append('none')
check('mix_in_active_fields for 0 to 329 entries (an error above 320)', lines, want)

lines, want = [], []
for _ in range(300):
    o, d, dt = rb(40), rb(40), rb(4)
    lines += [f'sign {h(o)} {h(d)}', f'sig {h(o)} {h(dt)}']
    want += [ref.compute_signing_hash(o, d).hex(), ref.compute_ssz_sig_hash(o, dt).hex()]
o, d = '11' * 40, '22334455' + '66' * 36
lines += [f'sign {o} {d}', f'sig {o} 22334455']
want += ['540f60754e9ca8011d7e9a23beeac1be9f038f0563ed6d397152f56b95d86584f226a633970078b8',
         '179e83318fdbda5c9b724f81414a1b9fc9ebeba9ac1730f59872fe2c36ae1f2e0e87a57bcd958fc7']
check('compute_signing_hash and compute_ssz_sig_hash, with both test vectors of EIP-6493', lines, want)
print('differences:', total)

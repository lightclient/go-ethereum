"""Large limits, through the evaluator that is proved equal to Spec.hashTreeRoot (`fast`), against the
reference; and `fast` against `htr` on the cases that both can evaluate."""
import random
import ref, gen
from gen import U, BYTE, BOOL, ft, fv
from diff import run

r = random.Random(11)
comps = [('vector', BYTE, 40), ('vector', U(64), 6), ('container', (('a', U(8)), ('b', U(256)))), ('plist', BYTE),
         ('list', U(16), 2 ** 33), ('bitlist', 2 ** 20), ('union', (None, U(8)))]
limits = sorted({2 ** k + d for k in list(range(9, 67)) + [128, 256] for d in (-1, 0, 1)}
                | {5 * 2 ** k + d for k in range(9, 66, 5) for d in (-1, 0, 1)}
                | {r.randrange(2 ** k) + 400 for k in range(10, 66)})
cases = []
for lim in limits:
    for b in gen.BASICS:
        per = 40 // ref.size_of(b)
        for n in (0, per, r.randint(0, 5 * per)):
            cases.append((('list', b, lim), [gen.rnd_basic(r, b) for _ in range(n)]))
    for c in comps:
        for n in (0, 1, 5):
            cases.append((('list', c, lim), [gen.value(r, c) if c[0] not in ('list', 'bitlist') else
                                             gen.value(r, c, r.randint(0, 50)) for _ in range(n)]))
    for n in (0, 1, 319, 320, 321, 700):
        if n > lim:
            continue
        cases.append((('bitlist', lim), ('bits', gen.rnd_bits(r, n))))
out = run([f'fast {ft(t)} {fv(v)}' for t, v in cases])
bad = [(t, v, o) for (t, v), o in zip(cases, out) if o != 'true ' + ref.SHAKE.hash_tree_root(t, v).hex()]
print('limits up to 2**256 + 1:', len(limits), 'limits,', len(cases), 'cases, differences:', len(bad), str(bad[:1])[:300])

e = list(gen.edges(r))
a = run([f'fast {ft(t)} {fv(v)}' for t, v in e])
b = run([f'htr {ft(t)} {fv(v)}' for t, v in e])
print('fast against htr:', len(e), 'cases, differences:', sum(x.split()[:2] != y.split()[:2] for x, y in zip(a, b)))

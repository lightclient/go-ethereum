"""SszType.legal against the lists of illegal types, on all small types and on every nesting of them."""
import collections, itertools
import ref, gen
from gen import U, BYTE, BOOL, ft
from diff import run

BAD = ('vector', U(8), 0)
elems = [U(8), U(64), ('list', U(8), 0), ('bitvector', 1), BAD, ('bitvector', 0), ('container', ())]
F = lambda ts: tuple((f'f{i}', t) for i, t in enumerate(ts))

types = [BOOL, BYTE] + [U(n) for n in (8, 16, 32, 64, 128, 256)] + [('pbitlist',)]
types += [('vector', e, n) for e in elems for n in (0, 1, 2)]
types += [('list', e, n) for e in elems for n in (0, 1, 2)]
types += [('plist', e) for e in elems]
types += [(k, n) for k in ('bitvector', 'bitlist') for n in (0, 1, 2, 256, 320, 321)]
types += [('container', F(ts)) for n in range(4) for ts in itertools.product(elems[:6], repeat=n)]
for n in range(8):
    for a in itertools.product((0, 1), repeat=n):
        types += [('pcontainer', a, F([U(8)] * m)) for m in range(n + 2)]
types += [('pcontainer', (0, 1, 1), F(ts)) for ts in itertools.product(elems, repeat=2)]
for n in (255, 256, 257, 319, 320, 321, 322, 640):
    for a in ([1] * n, [0] * (n - 1) + [1], [1] * (n - 1) + [0]):
        types += [('pcontainer', tuple(a), F([U(8)] * m)) for m in (sum(a) - 1, sum(a), sum(a) + 1)]
types += [('union', o) for n in range(6) for o in itertools.product((None, U(8), U(8), BAD)[:4:1], repeat=n)]
for n in (127, 128, 129, 130, 255, 256, 257):
    types += [('union', (U(8),) * n), ('union', (None,) + (U(8),) * (n - 1)), ('union', (U(8),) * (n - 1) + (None,))]
sels = (0, 1, 2, 126, 127, 128, 129, 255, 256, 257, 383)
types += [('cunion', tuple((s, U(8)) for s in ss)) for n in range(4) for ss in itertools.product(sels, repeat=n)]
types += [('cunion', ((1, a), (2, b))) for a in elems for b in elems]
types += [('cunion', tuple((s, U(8)) for s in range(lo, hi))) for lo, hi in ((1, 128), (0, 128), (1, 129), (2, 128))]


def nestings(t):
    yield ('vector', t, 1)
    yield ('list', t, 3)
    yield ('plist', t)
    yield ('container', F([U(8), t]))
    yield ('pcontainer', (0, 1, 1), F([t, U(8)]))
    yield ('pcontainer', (1, 0, 1), F([U(8), t]))
    yield ('union', (None, t))
    yield ('union', (U(16), t))
    yield ('union', (t, U(16)))
    yield ('cunion', ((1, t),))
    yield ('cunion', ((1, U(8)), (5, t)))


types = list(dict.fromkeys(types))
one = [n for t in types if len(ft(t)) < 1500 for n in nestings(t)]
two = [m for t in types[::7] if len(ft(t)) < 60 for n in nestings(t) for m in nestings(n)]
for name, ts in (('small types', types), ('one level around them', one), ('two levels around every seventh', two)):
    out = run([f'legal {ft(t)}' for t in ts])
    bad, strict, why = [], collections.Counter(), collections.Counter()
    for t, o in zip(ts, out):
        reasons = ref.illegal(t, compat=False)
        for x in reasons or ['legal']:
            why[x] += 1
        if (o == 'true') != (not reasons):
            bad.append((t, o, reasons))
        if o == 'true' and ref.illegal(t, compat=True):
            strict['legal in Lean, incompatible options'] += 1
        if o == 'true' and ref.illegal(t, compat=False, max_active=256):
            strict['legal in Lean, more than 256 active_fields'] += 1
        if o == 'false' and not ref.illegal(t, compat=False, union_options=256):
            strict['illegal in Lean, 129 to 256 union options'] += 1
    print(f'{name}: {len(ts)} types, {len(bad)} differences; reasons {dict(why)}')
    print('   where the lists read strictly differ:', dict(strict))
    for b in bad[:5]:
        print('   ', str(b)[:300])

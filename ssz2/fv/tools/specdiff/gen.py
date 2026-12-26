"""Types, values and non-values for the comparison: edge cases (deterministic) and random ones."""
import random
from ref import size_of, is_basic

U = lambda n: ('uint', n)
BYTE, BOOL = ('byte',), ('boolean',)
BASICS = [BOOL, BYTE, U(8), U(16), U(32), U(64), U(128), U(256)]


# --- the format of SpecEval.lean ---

def fb(b):
    return ''.join('1' if x else '0' for x in b) or '-'


def ft(t):
    k = t[0]
    if k == 'boolean':
        return 'bool'
    if k == 'byte':
        return 'u8'
    if k == 'uint':
        return f'u{t[1]}'
    if k == 'vector':
        return f'vec {t[2]} {ft(t[1])}'
    if k == 'list':
        return f'list {t[2]} {ft(t[1])}'
    if k == 'plist':
        return f'plist {ft(t[1])}'
    if k == 'bitvector':
        return f'bv {t[1]}'
    if k == 'bitlist':
        return f'bl {t[1]}'
    if k == 'pbitlist':
        return 'pbl'
    if k == 'container':
        return ' '.join([f'con {len(t[1])}'] + [ft(f) for _, f in t[1]])
    if k == 'pcontainer':
        return ' '.join([f'pcon {fb(t[1])} {len(t[2])}'] + [ft(f) for _, f in t[2]])
    if k == 'union':
        return ' '.join([f'un {len(t[1])}'] + ['none' if o is None else 'some ' + ft(o) for o in t[1]])
    if k == 'cunion':
        return ' '.join([f'cu {len(t[1])}'] + [f'{s} {ft(o)}' for s, o in t[1]])
    raise ValueError(k)


def fv(v):
    if v is True:
        return 't'
    if v is False:
        return 'f'
    if isinstance(v, int):
        return f'n {v}'
    if isinstance(v, list):
        if v and all(type(x) is int and x < 256 for x in v):
            return 'x ' + bytes(v).hex()
        return ' '.join([f's {len(v)}'] + [fv(x) for x in v])
    if v[0] == 'bits':
        return 'b ' + fb(v[1])
    if v[0] == 'fields':
        return ' '.join([f'c {len(v[1])}'] + [fv(x) for x in v[1]])
    if v[0] == 'union':
        return f'U {v[1]} ' + ('none' if v[2] is None else 'some ' + fv(v[2]))
    raise ValueError(v)


# --- random values of a type ---

def rnd_basic(r, t):
    if t == BOOL:
        return r.random() < 0.5
    m = 2 ** (8 * size_of(t))
    return r.choice([0, 1, m - 1, m // 2, r.randrange(m), r.randrange(m), r.randrange(m)])


def rnd_bits(r, n):
    c = r.random()
    if c < 0.1:
        return [False] * n
    if c < 0.2:
        return [True] * n
    if c < 0.4 and n:
        s = {r.randrange(n) for _ in range(3)} | {n - 1}
        return [i in s for i in range(n)]
    return [r.random() < 0.5 for _ in range(n)]


def value(r, t, length=None):
    k = t[0]
    if is_basic(t):
        return rnd_basic(r, t)
    if k == 'vector':
        return [value(r, t[1]) for _ in range(t[2])]
    if k == 'list':
        n = length if length is not None else r.choice([0, 1, t[2], r.randint(0, t[2]), r.randint(0, t[2])])
        n = min(n, t[2], 60 if not is_basic(t[1]) else 500)
        return [value(r, t[1]) for _ in range(n)]
    if k == 'plist':
        if length is None:
            per = 40 // size_of(t[1]) if is_basic(t[1]) else 1
            length = r.choice([0, 1, per, per + 1, 5 * per, 5 * per + 1, r.randint(0, 7 * per), r.randint(0, 7 * per)])
        return [value(r, t[1]) for _ in range(length)]
    if k == 'bitvector':
        return ('bits', rnd_bits(r, t[1]))
    if k == 'bitlist':
        n = length if length is not None else r.choice([0, t[1], r.randint(0, t[1])])
        return ('bits', rnd_bits(r, min(n, t[1])))
    if k == 'pbitlist':
        n = length if length is not None else r.choice([0, 1, 8, 319, 320, 321, 1600, 1601, r.randint(0, 2000)])
        return ('bits', rnd_bits(r, n))
    if k in ('container', 'pcontainer'):
        return ('fields', [value(r, f) for _, f in t[-1]])
    if k == 'union':
        s = r.randrange(len(t[1]))
        return ('union', s, None if t[1][s] is None else value(r, t[1][s]))
    if k == 'cunion':
        s, o = r.choice(t[1])
        return ('union', s, value(r, o))
    raise ValueError(k)


# --- random legal types ---

names = [f'f{i}' for i in range(400)]


def compatible_variant(r, t):
    """A type that is compatible with t: byte for uint8, at any depth."""
    k = t[0]
    if t in (BYTE, U(8)):
        return r.choice([BYTE, U(8)])
    if k == 'vector' or k == 'list':
        return (k, compatible_variant(r, t[1]), t[2])
    if k == 'plist':
        return (k, compatible_variant(r, t[1]))
    if k == 'container':
        return (k, tuple((n, compatible_variant(r, f)) for n, f in t[1]))
    return t


def rtype(r, depth):
    basics = r.random()
    if depth == 0 or basics < 0.25:
        if basics < 0.6 or depth > 0:
            return r.choice(BASICS)
        k = r.choice(['bitvector', 'bitlist', 'pbitlist'])
    else:
        k = r.choice(['vector', 'list', 'plist', 'bitvector', 'bitlist', 'pbitlist', 'container',
                      'pcontainer', 'union', 'cunion'])
    if k == 'vector':
        e = rtype(r, depth - 1)
        per = 40 // size_of(e) if is_basic(e) else 1
        return (k, e, r.choice([1, 2, 3, per, per + 1, 2 * per, r.randint(1, 5 * per + 2)]))
    if k == 'list':
        e = rtype(r, depth - 1)
        per = 40 // size_of(e) if is_basic(e) else 1
        return (k, e, r.choice([0, 1, 2, per, per + 1, 4 * per, 4 * per + 1, r.randint(0, 9 * per + 2),
                                2 ** r.randint(0, 9)]))
    if k == 'plist':
        return (k, rtype(r, depth - 1))
    if k == 'bitvector':
        return (k, r.choice([1, 7, 8, 9, 255, 256, 257, 319, 320, 321, 640, 641, r.randint(1, 1500)]))
    if k == 'bitlist':
        return (k, r.choice([0, 1, 8, 9, 256, 257, 319, 320, 321, 640, 641, r.randint(0, 1500)]))
    if k == 'pbitlist':
        return (k,)
    if k == 'container':
        return (k, tuple((names[i], rtype(r, depth - 1)) for i in range(r.randint(1, 6))))
    if k == 'pcontainer':
        n = r.randint(1, 9)
        a = [r.randint(0, 1) for _ in range(n - 1)] + [1]
        return (k, tuple(a), tuple((names[i], rtype(r, depth - 1)) for i in range(sum(a))))
    if k == 'union':
        n = r.randint(1, 5)
        o = [rtype(r, depth - 1) for _ in range(n)]
        if r.random() < 0.4:
            o = [None] + o
        return (k, tuple(o))
    if k == 'cunion':
        o = rtype(r, depth - 1)
        sel = sorted(r.sample(range(1, 128), r.randint(1, 4)), key=lambda _: r.random())
        return (k, tuple((s, compatible_variant(r, o)) for s in sel))
    raise ValueError(k)


# --- edge cases ---

def around(xs, lo=0):
    return sorted({y for x in xs for y in (x - 1, x, x + 1) if y >= lo})


def pats(r, n):
    return [[False] * n, [True] * n] + ([[i == j for i in range(n)] for j in sorted({0, n // 2, n - 1})] if n else []) \
        + [[r.random() < 0.5 for _ in range(n)]]


def edges(r, big=True):
    for b in BASICS:
        per = 40 // size_of(b)
        mx = 2 ** (8 * size_of(b))
        for v in ([False, True] if b == BOOL else [0, 1, mx - 1, mx // 2, mx // 256 or 1, r.randrange(mx)]):
            yield b, v
        counts = set(around([0, per, 2 * per, 3 * per, 4 * per, 5 * per, 8 * per, 16 * per, 17 * per])) | {per // 2}
        for n in sorted(counts):
            vs = [rnd_basic(r, b) for _ in range(n)]
            if n:
                yield ('vector', b, n), vs
            for lim in sorted({n, n + 1, n + per - 1, n + per, 2 * n + 1, 2 ** n.bit_length(), 33 * per}):
                if lim >= n:
                    yield ('list', b, lim), vs
        for c in (0, 1, 5, 21, 85) + ((341,) if big else ()):
            for n in sorted({x for m in (c - 1, c, c + 1) for x in around([m * per])}):
                yield ('plist', b), [rnd_basic(r, b) for _ in range(n)]
    for n in list(range(1, 20)) + around([256, 320, 640, 960, 1280, 1600, 2560, 5120]):
        for p in pats(r, n):
            yield ('bitvector', n), ('bits', p)
            for lim in sorted({n, n + 1, n + 319, n + 320, 2 * n + 7}):
                yield ('bitlist', lim), ('bits', p)
    for lim in (0, 1, 2, 7, 8, 9, 319, 320, 321, 640, 641, 1280, 1281):
        yield ('bitlist', lim), ('bits', [])
        yield ('list', U(64), lim), []
        yield ('list', ('vector', BYTE, 41), lim), []
    for n in [0, 1, 7, 8, 9] + around([256, 320, 5 * 320, 21 * 320] + ([85 * 320] if big else [])):
        for p in pats(r, n):
            yield ('pbitlist',), ('bits', p)
    for n in list(range(1, 35)) + [63, 64, 65]:
        t = ('container', tuple((names[i], r.choice(BASICS)) for i in range(n)))
        yield t, value(r, t)
    for n in range(1, 8):
        for m in range(2 ** (n - 1)):
            a = [m >> i & 1 for i in range(n - 1)] + [1]
            t = ('pcontainer', tuple(a), tuple((names[i], r.choice(BASICS)) for i in range(sum(a))))
            yield t, value(r, t)
    for n in around([5, 21, 85, 256]) + [319, 320]:
        for a in ([1] * n, [0] * (n - 1) + [1], [i % 2 for i in range(n - 1)] + [1],
                  [r.randint(0, 1) for _ in range(n - 1)] + [1]):
            t = ('pcontainer', tuple(a), tuple((names[i], r.choice(BASICS)) for i in range(sum(a))))
            yield t, value(r, t)
    for n in (1, 2, 3, 64, 127, 128):
        for none in (False, True):
            if none and n == 1:
                continue
            o = tuple(None if none and i == 0 else r.choice(BASICS + [('bitlist', 9), ('plist', BYTE)]) for i in range(n))
            for s in sorted({0, 1, n // 2, n - 1} & set(range(n))):
                yield ('union', o), ('union', s, None if o[s] is None else value(r, o[s]))
    comps = [('vector', BYTE, 1), ('vector', BYTE, 40), ('vector', BYTE, 41), ('vector', U(64), 6), ('list', U(32), 11),
             ('plist', U(128)), ('bitvector', 1), ('bitvector', 321), ('bitlist', 400), ('pbitlist',),
             ('container', (('a', U(8)),)), ('container', (('a', U(8)), ('b', U(256)), ('c', BOOL))),
             ('pcontainer', (1,), (('a', U(8)),)), ('pcontainer', (0, 1, 0, 0, 1, 1), (('a', U(8)), ('b', BOOL), ('c', U(128)))),
             ('union', (None, U(16))), ('union', (U(16), U(16))), ('cunion', ((1, U(64)), (127, U(64)))),
             ('cunion', ((9, ('container', (('a', U(8)),))), (2, ('container', (('a', BYTE),))),))]
    for c in comps:
        for n in (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 17, 20, 21, 22):
            vs = [value(r, c) for _ in range(n)]
            if n:
                yield ('vector', c, n), vs
            yield ('plist', c), vs
            for lim in sorted({n, n + 1, 2 * n + 1, 32, 33}):
                if lim >= n:
                    yield ('list', c, lim), vs
        yield ('container', (('x', c),)), ('fields', [value(r, c)])
        yield ('union', (c,)), ('union', 0, value(r, c))
        yield ('union', (None, c)), ('union', 1, value(r, c))
        yield ('cunion', ((77, c),)), ('union', 77, value(r, c))


# --- values that are not of the type ---

def nonvalues(r, t, v):
    """Values near v that are not values of t, and a few that may be."""
    k = t[0]
    out = [True, 0, [], ('bits', []), ('fields', []), ('union', 0, None), ('union', 0, 0), ('union', 1, True)]
    if is_basic(t):
        if t != BOOL:
            m = 2 ** (8 * size_of(t))
            out += [m, m + 1, m * 256, True, False]
        else:
            out += [0, 1, 2]
        out += [[v], ('fields', [v])]
        return out
    if k in ('vector', 'list', 'plist'):
        out += [v + [value(r, t[1])], v[:-1], ('fields', v)]
        if k == 'list':
            out += [[value(r, t[1]) for _ in range(t[2] + x)] for x in (0, 1, 2) if t[2] < 300]
        if v:
            i = r.randrange(len(v))
            for w in nonvalues(r, t[1], v[i]) if r.random() < 0.3 or is_basic(t[1]) else []:
                out.append(v[:i] + [w] + v[i + 1:])
        if t[1] == BOOL:
            out.append(('bits', v))
        return out
    if k in ('bitvector', 'bitlist', 'pbitlist'):
        bits = v[1]
        out += [('bits', bits + [True]), ('bits', bits + [False]), ('bits', bits[:-1]), list(bits)]
        if k == 'bitlist' and t[1] < 3000:
            out += [('bits', [True] * (t[1] + x)) for x in (0, 1, 8, 320)]
        return out
    if k in ('container', 'pcontainer'):
        f = v[1]
        out += [('fields', f + [0]), ('fields', f[:-1]), list(f), ('fields', f[::-1])]
        i = r.randrange(len(f))
        for w in nonvalues(r, t[-1][i][1], f[i])[:12]:
            out.append(('fields', f[:i] + [w] + f[i + 1:]))
        return out
    if k in ('union', 'cunion'):
        sels = {0, 1, 2, 3, 127, 128, 255, 256, v[1], v[1] + 1, v[1] + 128, v[1] + 256}
        out += [('union', s, v[2]) for s in sorted(sels)] + [('union', s, None) for s in sorted(sels)]
        out.append(v[2])
        if v[2] is not None:
            o = t[1][v[1]] if k == 'union' else dict(t[1])[v[1]]
            out += [('union', v[1], w) for w in nonvalues(r, o, v[2])[:12]]
        return [x for x in out if x is not None]
    raise ValueError(k)

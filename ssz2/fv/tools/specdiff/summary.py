"""SSZ specification, "Summaries and expansions": replacing a nested composite value by its root, held in
Bytes40, does not change the root of the whole."""
import random
import ref, gen
from gen import BYTE, ft, fv
from diff import run

r = random.Random(5)
R = ('vector', BYTE, 40)
pairs = []
while len(pairs) < 4000:
    c = gen.rtype(r, 2)
    if ref.is_basic(c) or ref.illegal(c) or len(ft(c)) > 1500:
        continue
    v = gen.value(r, c)
    root = list(ref.SHAKE.hash_tree_root(c, v))
    k = r.choice(['container', 'pcontainer', 'vector', 'list', 'plist', 'union', 'cunion'])
    other = gen.rtype(r, 1)
    w = gen.value(r, other)
    def make(t, x):
        if k == 'container':
            return ('container', (('a', other), ('b', t), ('c', other))), ('fields', [w, x, w])
        if k == 'pcontainer':
            return ('pcontainer', (1, 0, 0, 1), (('a', other), ('b', t))), ('fields', [w, x])
        if k == 'vector':
            return ('vector', t, 3), [x, x, x]
        if k == 'list':
            return ('list', t, 5), [x, x]
        if k == 'plist':
            return ('plist', t), [x] * 6
        if k == 'union':
            return ('union', (None, other, t)), ('union', 2, x)
        return ('cunion', ((9, t),)), ('union', 9, x)
    pairs.append((make(c, v), make(R, root)))
a = run([f'htr {ft(t)} {fv(v)}' for (t, v), _ in pairs])
b = run([f'htr {ft(t)} {fv(v)}' for _, (t, v) in pairs])
print(len(pairs), 'pairs, differences:', sum(x != y or not x.startswith('true') for x, y in zip(a, b)))

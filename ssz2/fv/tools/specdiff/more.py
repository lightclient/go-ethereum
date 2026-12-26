"""More random types and values, other seeds, deeper types."""
import random, sys
import ref, gen
from gen import ft, fv
from diff import compare
bad = 0
for seed in range(int(sys.argv[1]), int(sys.argv[2])):
    r = random.Random(1000 + seed)
    cs, nv = [], []
    for i in range(3000):
        t = gen.rtype(r, 1 + i % 4)
        if ref.illegal(t) or len(ft(t)) > 4000:
            continue
        for _ in range(2):
            v = gen.value(r, t)
            if len(str(v)) < 60000:
                cs.append((t, v))
        if i % 6 == 0 and len(str(v)) < 4000:
            nv += [(t, w) for w in gen.nonvalues(r, t, v)]
    bad += len(compare(f'seed {seed} values', cs)) + len(compare(f'seed {seed} non-values', nv))
print('differences:', bad)

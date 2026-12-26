"""active_fields of 1 to 321 entries, four patterns each: root and legality."""
import random
import ref, gen
from diff import compare

r = random.Random(3)
cases = []
for n in range(1, 322):
    for a in ([1] * n, [0] * (n - 1) + [1], [i % 2 for i in range(n - 1)] + [1], [r.randint(0, 1) for _ in range(n - 1)] + [1]):
        t = ('pcontainer', tuple(a), tuple((f'f{i}', r.choice(gen.BASICS)) for i in range(sum(a))))
        cases.append((t, gen.value(r, t)))
compare('active_fields of 1 to 321 entries', cases)

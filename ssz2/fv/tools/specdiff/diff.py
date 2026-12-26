"""The specification (native SpecEval) against the reference: roots, refusals and legality."""
import os, random, subprocess, sys, collections, time
import ref, gen
from gen import ft, fv

BIN = os.environ['SPECEVAL']  # the program of lean/tests/SpecEval.lean; scripts/spec-diff.sh sets it


def run(lines):
    p = subprocess.run([BIN], input='\n'.join(lines) + '\n', capture_output=True, text=True)
    out = p.stdout.splitlines()
    assert p.returncode == 0 and len(out) == len(lines), (p.returncode, p.stderr[-500:], len(out), len(lines))
    assert not any(l.startswith('ERROR') for l in out), [l for l in out if l.startswith('ERROR')][:3]
    return out


def compare(name, cases, **rules):
    cases = list(cases)
    t0 = time.time()
    out = run([f'htr {ft(t)} {fv(v)}' for t, v in cases])
    stats, bad = collections.Counter(), []
    for (t, v), line in zip(cases, out):
        legal, root, raw = line.split(' ')
        want_legal = not ref.illegal(t, compat=False, **rules)
        want = ref.hash_tree_root(t, v, compat=False, **rules)
        want = 'none' if want is None else want.hex()
        stats['root' if want != 'none' else 'no root'] += 1
        if (legal == 'true') != want_legal or root != want:
            bad.append((t, v, legal, want_legal, root, want))
        if legal == 'true' and raw != root:
            bad.append((t, v, 'merkleRoot differs'))
    print(f'{name}: {len(cases)} cases, {dict(stats)}, {len(bad)} differences, {time.time() - t0:.1f} s', flush=True)
    for b in bad[:5]:
        print('   ', str(b)[:400])
    return bad


if __name__ == '__main__':
    r = random.Random(1)
    e = list(gen.edges(r))
    kinds = collections.Counter(t[0] for t, _ in e)
    bad = compare('edge values', e)
    print('  by kind:', dict(kinds))
    small = [(t, v) for t, v in e if len(str(v)) < 4000]
    bad += compare('non-values of the edge types', [(t, w) for t, v in small[::3] for w in gen.nonvalues(r, t, v)])
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 4000
    rt = []
    for i in range(n):
        t = gen.rtype(r, 1 + i % 3)
        if ref.illegal(t) or len(ft(t)) > 3000:
            continue
        for _ in range(3):
            v = gen.value(r, t)
            if len(str(v)) < 200000:
                rt.append((t, v))
    bad += compare('random types and values', rt)
    print('  by kind:', dict(collections.Counter(t[0] for t, _ in rt)))
    nv = [(t, w) for t, v in rt[::4] if len(str(v)) < 5000 for w in gen.nonvalues(r, t, v)]
    bad += compare('non-values of the random types', nv)
    sys.exit(1 if bad else 0)

"""The specification on the reference corpus of the Go package (850 cases with the roots of an
independent transcription, and the vectors of EIP-8141 and EIP-8250 among them)."""
import collections, glob, json, os, sys
import ref
from gen import ft, fv
from diff import run

D = sys.argv[1]


def ty(t):
    k = t['kind']
    if k == 'uint':
        return ('uint', t['bits'])
    if k == 'boolean':
        return ('boolean',)
    if k == 'vector':
        return (k, ty(t['elem']), t['length'])
    if k == 'list':
        return (k, ty(t['elem']), t['limit'])
    if k == 'progressive_list':
        return ('plist', ty(t['elem']))
    if k == 'bitvector':
        return (k, t['length'])
    if k == 'bitlist':
        return (k, t['limit'])
    if k == 'progressive_bitlist':
        return ('pbitlist',)
    if k == 'container':
        return (k, tuple((f['name'], ty(f['type'])) for f in t['fields']))
    if k == 'progressive_container':
        return ('pcontainer', tuple(t['active_fields']), tuple((f['name'], ty(f['type'])) for f in t['fields']))
    if k == 'union':
        return (k, tuple(None if o is None else ty(o) for o in t['options']))
    if k == 'compatible_union':
        return ('cunion', tuple((int(s), ty(o)) for s, o in t['options'].items()))
    raise ValueError(k)


def val(t, v):
    k = t[0]
    if k == 'uint':
        return int(v)
    if k == 'boolean':
        return v
    if k in ('vector', 'list', 'plist'):
        if t[1] == ('uint', 8):
            return list(bytes.fromhex(v[2:]))
        return [val(t[1], x) for x in v]
    if k in ('bitvector', 'bitlist', 'pbitlist'):
        return ('bits', [c == '1' for c in v])
    if k in ('container', 'pcontainer'):
        assert list(v) == [n for n, _ in t[-1]]
        return ('fields', [val(f, v[n]) for n, f in t[-1]])
    if k == 'union':
        o = t[1][v['selector']]
        return ('union', v['selector'], None if o is None else val(o, v['value']))
    if k == 'cunion':
        return ('union', v['selector'], val(dict(t[1])[v['selector']], v['value']))


cases, names = [], []
for f in sorted(glob.glob(D + '/*.json')):
    for c in json.load(open(f))['cases']:
        t = ty(c['type'])
        cases.append((t, val(t, c['value']), c['root'][2:]))
        names.append((os.path.basename(f), c['name']))
out = run([f'fast {ft(t)} {fv(v)}' for t, v, _ in cases])
bad, per = [], collections.Counter()
for (t, v, want), o, (f, n) in zip(cases, out, names):
    mine = ref.hash_tree_root(t, v)
    per[f] += 1
    if o != f'true {want}' or mine is None or mine.hex() != want:
        bad.append((n, o, want, mine and mine.hex()))
print(len(cases), 'cases', dict(per), 'differences:', len(bad))
for b in bad[:10]:
    print('  ', b)
lims = [t for t, _, _ in cases if t[0] == 'list']
print('largest limit:', max(t[2] for t in lims), ' largest active_fields:',
      max([len(t[1]) for t, _, _ in cases if t[0] == 'pcontainer'] or [0]))

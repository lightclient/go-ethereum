"""Every quotation in the doc comments of the three Spec files: is it in one of the texts, word for word?"""
import os, re
S = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../texts/')
texts = {n: open(S + p).read() for n, p in {
    '8526': 'eip-8526.md', '7916': 'eip-7916.md', '7495': 'eip-7495.md',
    '8016': 'eip-8016.md', '6493': 'eip-6493.md', 'ssz': 'simple-serialize.md'}.items()}
def norm(s):
    s = re.sub(r'\[([^\]]*)\]\((?:\.|http|#)[^)]*\)', r'\1', s)   # links
    s = re.sub(r'(?m)^\s*(?:--|\*|-|\d+\.)\s+', ' ', s)            # comment markers, bullets
    s = re.sub(r'\s+', ' ', s)
    return s.lower().strip()
nt = {k: norm(v) for k, v in texts.items()}
for f in ('Hash', 'Merkle', 'Ssz'):
    src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), f'../../lean/FvSsz2/Spec/{f}.lean')).read()
    for m in re.finditer(r'"((?:[^"]|"uint256"|"uint8")*)"', src):
        q = m.group(1)
        if q.startswith('uint'): continue
        n = norm(q).rstrip('.,')
        where = [k for k, v in nt.items() if n in v]
        line = src.count('\n', 0, m.start()) + 1
        print(('ok  ' if where else 'MISS'), f'{f}:{line}', where, '' if where else repr(re.sub(r'\s+', ' ', q)))

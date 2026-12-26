"""The reference against every expected value of the "Test Cases" of EIP-8526 and EIP-6493, read from
the texts themselves."""
import os, re, hashlib
import ref
from ref import SHAKE as P, SHA

S = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../texts/')
U = lambda n: ('uint', n)
BV = lambda t, n: ('vector', t, n)
bits = lambda s, n: ('bits', [k in s for k in range(n)])
A = BV(U(64), 6)
B = BV(U(128), 5)
C = ('bitvector', 577)
D = ('list', BV(('byte',), 80), 4)
E = ('container', (('x', U(64)),))
F = ('list', U(64), 9)
G = BV(U(256), 3)
H = ('bitlist', 577)
I = ('plist', U(256))
J = ('pbitlist',)
Square = ('pcontainer', (1, 0, 1), (('side', U(16)), ('color', U(8))))
Circle = ('pcontainer', (0, 1, 1), (('radius', U(16)), ('color', U(8))))
K = ('union', (None, U(64)))
L = ('cunion', ((1, Square), (2, Circle)))
sq = ('fields', [1, 2])
three = {0, 256, 320}

text = open(S + 'eip-8526.md').read()
env = {'Hasher': type('Hasher', (), {'shake256_320': staticmethod(ref.shake256_320)})}
n_nodes = 0
last = {}
for line in text.splitlines():
    m = re.match(r'\| `(\d+)` \| `(.*)` \| `([0-9a-f]+)` \|$', line)
    if m:
        g, comp, want = m.groups()
        name, _, expr = comp.rpartition(' = ') if re.match(r'^\w+ = ', comp) else ('', '', comp)
        if name:
            name, expr = comp.split(' = ', 1)
        got = eval(expr, env)
        if name:
            env[name] = got
        assert got.hex() == want, (g, comp)
        n_nodes += 1
print('nodes of the tables, computed as the tables say:', n_nodes)

cases = {
    '4b8d49e8c364fec34f884a018c1886fe97eaac0fb68f4c50df9c88c82d17dfb12c08c90ec5841ebd': (B, [1, 2, 3, 4, 5]),
    'e469c66c2c0dcc9cc80c6b9a93db9e4c2282ff2fb3d6a34b9a33a2c96ca2173bff0fbfadeb8b788f': (D, [list(range(80))]),
    '3d39c44e3a67974c80711572ac457d9f7d532265ab549436105113033d541d9bf76a1c3f66360930': (F, [1, 2, 3, 4, 5, 6]),
    '840c79dc9ee4c2a963c24fe0df9959599487d60d8a4f8c6534d5bef8cf0401650438609c60d67460': (H, bits(three, 577)),
    'cdc2e51953ba909eea00328a4d870707b5c3407ed33dd0a58759d0a406661e5379b4738d67c44ed4': (Square, sq),
    'b516c8f362fc2f816a36b40a83184f675ae33b261f60199c5a04fac7a85b858be6f45d22bfbb4b69': (K, ('union', 1, 1)),
    'e0ba061b2cfabf115e5dc6385ef6cb07a720bc9fd7392b7f27788183dacbd49b9ea9457368fe3adf': (A, [1, 2, 3, 4, 5, 6]),
    '1c5d47c0c5c84cad68e87016f81762da0cac30c9ef32c2f968a4a80ec5719f880596214245d5c919': (C, bits(three, 577)),
    '5aa47a6cc1181945fb9ccec08782030cbd1d85469edb636cd2bbe12228769246ad827dd3bf024749': (D, []),
    'b9de43be23ea0b4056026192fd00b00f2399193bcbf9c72c2aec006b80cbf7a266015fbb2c74182f': (G, [1, 2, 3]),
    '95f95044f85bd866b2acad61852750b5bfe39fc298cc9367189df221e54a13b72ee52b412c4003c3': (H, bits((), 0)),
    '5059cc77c3f7eeb15ee0a4233082ebafdfda9cf3415f135e7ed6007c21afe21367ca7dc7219fd112': (I, [1, 2, 3, 4, 5, 6]),
    '108b35c628beb68e3fc0f712c86a03cf654800bec2087ac7fcbd747fc79df2e110886cf01ae91cca': (J, bits(three, 321)),
    '3fd5b3d00199ccfb8dfbc4ab62cbf3e02dc57259676372adec3b43e2c007d1cce903d5ab95bb688c': (L, ('union', 1, sq)),
}
for want, (t, v) in cases.items():
    assert want in text
    assert not ref.illegal(t)
    for literal in (False, True):
        assert P.hash_tree_root(t, v, literal).hex() == want, t
same = 'e23705e003f45d695b63c3e87ab8fdc8226b493e61c42df923cc0f03b553aaafeb3e73f6eebbc399'
for t, v in ((I, []), (K, ('union', 0, None)), (J, bits((), 0))):
    assert P.hash_tree_root(t, v).hex() == same
one = '01' + '00' * 39
assert P.hash_tree_root(E, ('fields', [1])).hex() == one and P.hash_tree_root(U(64), 1).hex() == one
assert SHA.hash_tree_root(U(64), 1).hex() == '01' + '00' * 31
print('roots of EIP-8526:', len(cases) + 3 + 3)

t6493 = open(S + 'eip-6493.md').read()
o, d = bytes([0x11]) * 40, bytes.fromhex('22334455' + '66' * 36)
o_root = P.hash_tree_root(('vector', ('byte',), 40), list(o))
assert o_root == o
a, b = ref.compute_signing_hash(o_root, d).hex(), ref.compute_ssz_sig_hash(o_root, d[:4]).hex()
assert a in t6493 and b in t6493
print('EIP-6493:', a, b)

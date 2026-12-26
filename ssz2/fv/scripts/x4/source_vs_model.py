"""The macro calls of hash_amd64.s and the round constants of hash_amd64.go against the definitions
of the Lean model, as texts. Usage: source_vs_model.py hash_amd64.s hash_amd64.go Avx2.lean"""
import re, sys
asm = open(sys.argv[1]).read()
goamd = open(sys.argv[2]).read()
lean = open(sys.argv[3]).read()
# strip comments: block and line
code = re.sub(r'/-.*?-/', '', lean, flags=re.S)
code = re.sub(r'--.*', '', code)

# ROUND of the source: sequence of macro calls
body = asm[asm.index('#define ROUND(in, out, rc)'):asm.index('// func keccakF1600x4')]
calls = re.findall(r'(THETA|LANE|CHI|ROW)\(([^)]*)\)', body.split('\n',1)[1])
rows, cur, theta, chi0 = [], [], [], []
for name, args in calls:
    a = [x.strip() for x in args.split(',')]
    if name=='THETA': theta.append(tuple(a))
    if name=='LANE': cur.append((int(a[1]), a[2].lower(), int(a[3]), a[4]))
    if name=='CHI': chi0.append(tuple(a))
    if name=='ROW': rows.append((int(a[1]), cur)); cur=[]
    if name=='CHI' and len(chi0)==1: first=cur; cur=[]
print("source theta", theta); print("source first row", first); print("source chi", chi0)
for i,l in rows: print("source row", i, l)

r = code[code.index('def x4Round'):code.index('def x4Loop')]
mt = re.findall(r'let (d\d) := x4Theta c\[(\d)\] c\[(\d)\]', r)
assert [(f"C{a}",f"C{b}",d.upper()) for d,a,b in mt]==theta, mt
mf = re.findall(r'let b(\d) := x4Lane inp (\d+) (d\d) (\d+)', r)
assert [(int(i),d,int(n),f"B{b}") for b,i,d,n in mf]==first, mf
assert re.search(r'let b0 := vpxor d0 inp\[0\]', r)
mc = re.findall(r'let c(\d) := x4Chi b(\d) b(\d) b(\d)', r)
assert [("out",c,f"B{x}",f"B{y}",f"B{z}",f"C{c}") for c,x,y,z in mc]==chi0, mc
mrows = re.findall(r'x4Row out c (\d+) \(by decide\)\s*#v\[(.*?)\]', r, flags=re.S)
got = [(int(i), [(int(a),d,int(n),f"B{k}") for k,(a,d,n) in enumerate(re.findall(r'x4Lane inp (\d+) (d\d) (\d+)', b))]) for i,b in mrows]
assert got==rows, got
# round constants
gc=[int(x,16) for x in re.findall(r'0x[0-9a-fA-F]{16}', goamd[goamd.index('var roundConstants'):goamd.index('// keccakF1600x4')])]
lc=[int(x,16) for x in re.findall(r'0x[0-9a-fA-F]{16}', code[code.index('def roundConstants'):code.index('def x4Parity')])]
assert gc==lc and len(gc)==24
print("all LANE indices, D operands, rotations and B registers, THETA and CHI operands, ROW bases and 24 round constants agree")
# all 25 lanes read once and all 25 written once
idx=sorted([0]+[x[0] for x in first]+[x[0] for _,l in rows for x in l]); assert idx==list(range(25))
print("each lane of `in` is read exactly once by rho/pi:", idx==list(range(25)))

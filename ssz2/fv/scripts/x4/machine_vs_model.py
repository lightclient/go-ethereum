"""One pass through the machine code of keccakF1600x4 on symbolic lanes, in Intel operand order
(destination first), against the terms of the Lean model (its definitions re-read from the source)."""
import re,sys
sys.setrecursionlimit(100000)
lines=[l.split('\t') for l in open(sys.argv[1]) if re.match(r'\s+[0-9a-f]+:\t',l)]
prog=[(int(a.strip()[:-1],16), i.strip()) for a,i in lines]
# hash-consed terms, with ^ and | commutative
tab={}
def mk(*t):
    return tab.setdefault(t,(len(tab),t))
def xor(a,b): a,b=sorted((a,b),key=lambda t:t[0]); return mk('xor',a[0],b[0])
def or_(a,b): a,b=sorted((a,b),key=lambda t:t[0]); return mk('or',a[0],b[0])
def andn(notted,b): return mk('andn',notted[0],b[0])
def add(a,b): a,b=sorted((a,b),key=lambda t:t[0]); return mk('add',a[0],b[0])
def sll(n,a): return mk('sll',n,a[0])
def srl(n,a): return mk('srl',n,a[0])
def bc(x): return mk('broadcast',x[0])
A=[mk('a',i) for i in range(25)]; RC=[mk('rc',i) for i in range(24)]

mem={}; reads=[]; writes=[]
for i in range(25): mem[('rsi',32*i)]=A[i]
Y={}
def addr(op):
    m=re.search(r'\[(\w+)(?:\+0x([0-9a-f]+))?\]',op); return (m[1], int(m[2] or '0',16))
def rd(op):
    if 'PTR' in op:
        b,o=addr(op)
        if b=='rbx': assert o%8==0; return RC[(rbx+o)//8]
        assert o%32==0 and 0<=o<800,(b,o)
        reads.append((b,o))
        if (b,o) not in mem: raise SystemExit(f'READ OF UNINITIALIZED FRAME {b}+{o}')
        return mem[(b,o)]
    return Y[op]
def step(ins):
    global rbx,rcx
    name,_,ops=ins.partition(' '); ops=[o.strip() for o in ops.split(',')]
    if name=='vmovdqu':
        if 'PTR' in ops[0]:
            b,o=addr(ops[0]); assert b in('rsi','rdi') and o%32==0 and 0<=o<800; mem[(b,o)]=Y[ops[1]]; writes.append((b,o))
        else: Y[ops[0]]=rd(ops[1])
    elif name=='vpxor': Y[ops[0]]=xor(rd(ops[1]),rd(ops[2]))
    elif name=='vpor': Y[ops[0]]=or_(rd(ops[1]),rd(ops[2]))
    elif name=='vpandn': Y[ops[0]]=andn(rd(ops[1]),rd(ops[2]))
    elif name=='vpaddq': Y[ops[0]]=add(rd(ops[1]),rd(ops[2]))
    elif name=='vpsllq': Y[ops[0]]=sll(int(ops[2],16),rd(ops[1]))
    elif name=='vpsrlq': Y[ops[0]]=srl(int(ops[2],16),rd(ops[1]))
    elif name=='vpbroadcastq': Y[ops[0]]=bc(rd(ops[1]))
    elif name=='add' and ops[0]=='rbx': rbx+=int(ops[1],16)
    elif name=='dec': rcx-=1
    else: raise SystemExit('unknown '+ins)
rbx=0; rcx=None
start=next(k for k,(a,i) in enumerate(prog) if i.startswith('vmovdqu ymm0'))
pre=[i for a,i in prog[:start]]
print('prologue:',pre)
jne=next(k for k,(a,i) in enumerate(prog) if i.startswith('jne'))
target=int(prog[jne][1].split()[1],16)
loop=next(k for k,(a,i) in enumerate(prog) if a==target)
print('loop from',hex(target),'to',hex(prog[jne][0]),jne-loop,'instructions; after it:',[i for a,i in prog[jne+1:]])

# ---- the model, re-read from the Lean source
code=open(sys.argv[2]).read()
code=re.sub(r'/-.*?-/','',code,flags=re.S); code=re.sub(r'--.*','',code)
r=code[code.index('def x4Round'):code.index('def x4Loop')]
def theta(l,rr): tmp=add(rr,rr); d=srl(63,rr); d=or_(d,tmp); return xor(d,l)
def lane(a,i,d,n): b=xor(d,a[i]); tmp=sll(n,b); b=srl(64-n,b); return or_(b,tmp)
def chi(ba,bb,bc_): return xor(andn(bb,bc_),ba)
def round_(inp,c,rc):
    d={}
    for dn,a,b in re.findall(r'let (d\d) := x4Theta c\[(\d)\] c\[(\d)\]',r): d[dn]=theta(c[int(a)],c[int(b)])
    b={0:xor(d['d0'],inp[0])}
    for bn,i,dn,n in re.findall(r'let b(\d) := x4Lane inp (\d+) (d\d) (\d+)',r): b[int(bn)]=lane(inp,int(i),d[dn],int(n))
    nc={}
    for cn,x,y,z in re.findall(r'let c(\d) := x4Chi b(\d) b(\d) b(\d)',r): nc[int(cn)]=chi(b[int(x)],b[int(y)],b[int(z)])
    nc[0]=xor(nc[0],bc(rc)); out={i:nc[i] for i in range(5)}
    for base,body in re.findall(r'x4Row out c (\d+) \(by decide\)\s*#v\[(.*?)\]',r,flags=re.S):
        B=[lane(inp,int(i),d[dn],int(n)) for i,dn,n in re.findall(r'x4Lane inp (\d+) (d\d) (\d+)',body)]
        for k in range(5):
            e=chi(B[k],B[(k+1)%5],B[(k+2)%5]); out[int(base)+k]=e; nc[k]=xor(nc[k],e)
    return [out[i] for i in range(25)],[nc[i] for i in range(5)]
def parity(a,x): return xor(xor(xor(xor(a[x],a[x+5]),a[x+10]),a[x+15]),a[x+20])

# ---- run both for all 12 iterations, comparing state, frame and parity registers after each
for k in range(start,loop): step(prog[k][1])
rcx=12; m=list(A); c=[parity(m,x) for x in range(5)]
assert all(Y[f'ymm{x}']==c[x] for x in range(5)); print('PARITY of the five columns agrees')
it=0
while True:
    wrote=set(); w0=len(writes)
    for k in range(loop,jne): step(prog[k][1])
    f,c=round_(m,c,RC[2*it]); m,c=round_(f,c,RC[2*it+1])
    assert [mem[('rsi',32*i)] for i in range(25)]==m, it
    assert [mem[('rdi',32*i)] for i in range(25)]==f, it
    assert [Y[f'ymm{x}'] for x in range(5)]==c, it
    it+=1
    if rcx==0: break
print('iterations',it,'rounds',2*it,'final rbx offset',rbx,'terms',len(tab))
print('state, frame and parity agree symbolically after every iteration; no frame lane is read before it is written')
print('memory touched: rsi/rdi offsets', min(o for b,o in reads+writes),'..',max(o for b,o in reads+writes)+31)

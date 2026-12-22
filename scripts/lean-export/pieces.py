"""Split the zero tests of long polynomials into pieces.

usage: pieces.py <table dir> <polynomials.json> <ladder.json> ps|sp <size> <out.json> <us per polynomial, JSON>
The polynomials are those computed by Lean. For every piece of <size> consecutive terms the normal form
after the substitutions is written; the sum of these normal forms must be zero."""
import json,sys
tab,polys,lad,side,size,out,uss=sys.argv[1:]; size=int(size); uss=json.loads(uss)
rd=lambda f:json.load(open(f)); dj=lambda p:{tuple(w):c for c,w in p}
L=rd(lad); l,r,n0=L['l'],L['r'],L['n0']
pos=list(range(404,456))+list(range(457,525))+[456,78,79,80,81,82]
if side=='ps': nA,nC,n1,M,nc,act=255,1393,1648,rd(tab+'/MS.json')+[[[24,[[1,[254]]]]] if a==23 else [] for a in range(29)]+rd(tab+'/MSinf.json'),29,{255+pos[k]:k for k in range(126)}; vA,vC='ValsU','ValsV'
else: nA,nC,n1,M,nc,act=1393,255,1648,rd(tab+'/MP.json'),35,{**{1393+8+k:k for k in range(120)},1393+254:120}; vA,vC='ValsV','ValsU'
T={}
for c,k in act.items():
    for a in range(nc):
        if k*nc+a<len(M): T[(n1+a,c)]={tuple(w)+(n1+i,):e for i,p in M[k*nc+a] for e,w in p}
E={int(a):dj(p) for a,p in rd(f'{tab}/{vA}.json')}
E.update({nA+int(a):{tuple(x+nA for x in w):c for c,w in p} for a,p in rd(f'{tab}/{vC}.json')})
E.update({s['n']:dj(s['P']) for s in L['steps'] if s['kind']=='val'})
def padd(p,q,c=1):
    for w,e in q.items():
        x=p.get(w,0)+c*e
        if x: p[w]=x
        else: p.pop(w,None)
    return p
memo={}
def nfw(w):
    if w in memo: return memo[w]
    v=list(w); i=0
    while i+1<len(v):
        if l[v[i+1]]==v[i]: del v[i]; i=max(i-1,0)
        elif r[v[i]]==v[i+1]: del v[i+1]
        else: i+=1
    v=tuple(v); z=None
    for i in range(len(v)-1):
        t=T.get((v[i],v[i+1]))
        if t is not None:
            z={}
            for x,e in t.items(): padd(z,nfw(v[:i]+x+v[i+2:]),e)
            break
    memo[w]=z if z is not None else {v:1}
    return memo[w]
def nf(p):
    z={}
    for w,c in p.items(): padd(z,nfw(w),c)
    return z
def sub(a,p):
    z={}
    for w,c in p.items():
        q={():c}
        for b in w: q={u+v:x*y for u,x in q.items() for v,y in (E[a] if b==a else {(b,):1}).items()}
        padd(z,q)
    return z
res=[]
for p,us in zip(rd(polys),uss):
    qs=[]; tot={}
    for i in range(0,len(p),size):
        q={}
        for c,w in p[i:i+size]: padd(q,{tuple(w):c})
        q=nf(q)
        for a in us: q=nf(sub(a,q))
        qs.append(q); padd(tot,q)
    print(len(p),'terms',len(qs),'pieces, normal forms',[len(q) for q in qs],'sum',len(tot)); assert not tot
    res.append([[[c,list(w)] for w,c in sorted(q.items(),key=lambda t:(len(t[0]),t[0]))] for q in qs])
json.dump(res,open(out,'w'),separators=(',',':'))

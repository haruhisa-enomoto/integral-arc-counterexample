from exps import *
import itertools
G={'t':(4,5,0),'tInv':(5,4,0),'tHomL':(5,5,-1),'tHomR':(4,4,-1),'tHom2':(4,5,-2)}
def words(a,b,dg,n):
    out=[]
    def go(w,v,e):
        if v==b and e==dg: out.append(tuple(w))
        if len(w)==n: return
        for x,(l,r,g) in G.items():
            if l==v and e+g>=dg: go(w+[x],r,e+g)
    go([],a,0); return out
TH={'tHom3':{('tHomL','tHomL','tInv'):1,('tHomL','tInv','tHomR'):-1,('tInv','tHom2','tInv'):1,('tInv','tHomR','tHomR'):1}}
from eng import D as DD,DEG
import m as EM
def dd(p): # plain differential on t-words
    return EM.add({},{}) if not p else d0(p)
def d0(p):
    r={}
    for w,c in p.items():
        s=1
        for i,a in enumerate(w):
            for v,e in ({} if a=='t' else DD[a]).items():
                x=tuple(b for b in w[:i]+v+w[i+1:] if not isE(b)) or v; r[x]=r.get(x,0)+s*c*e
                if not r[x]: del r[x]
            s*=-1 if G[a][2]%2 else 1
    return r
def sub3(p,S_):
    r={}
    for w,c in p.items():
        q={():c}
        for a in w:
            q={u+(a,):x for u,x in q.items()} if a not in S_ else {u+v:x*y for u,x in q.items() for v,y in S_[a].items()}
        for u,x in q.items():
            r[u]=r.get(u,0)+x
            if not r[u]: del r[u]
    return r
assert d0(TH['tHom3'])==DD['tHom3']
def integral(x): return all(c==int(c) for c in x.values())
for n,(a,b) in (('tHom4',(5,5)),('tHom5',(4,4))):
    tg=sub3(DD[n],TH)
    for N_ in (4,5,6):
        ws=words(a,b,DEG[n],N_); x=lin({(w,()):v for w in ws if (v:=d0({w:1}))},tg)
        if x is not None and integral(x): TH[n]={w:int(c) for (w,_),c in x.items()}; break
    print(n,N_,TH.get(n))
KB={}
names=['K(h|tInv)','K(h|tHomL)','K(e|tHomR)','K(e|tHom2)','K(h|tHom3)','K(h|tHom4)','K(e|tHom5)']
def cands(l,r,dg,n):
    out=[]
    for x,v in (('e',4),('h',5)):
        for g1 in range(0,dg-1,-1):
            for u in words(l,v,g1,n):
                for w in words(v,r,dg-g1,n):
                    if len(u)+len(w)<=n: out.append(u+('@'+x,)+w)
    return out
def expandK(p):
    r={}
    for w,c in p.items():
        q={():c}
        for a in w:
            s_=KB.get(a) or TH.get(a)
            q={u+(a,):x for u,x in q.items()} if s_ is None else {u+v:x*y for u,x in q.items() for v,y in s_.items()}
        for u,x in q.items():
            r[u]=r.get(u,0)+x
            if not r[u]: del r[u]
    return EM.N(r)
for k in names:
    tg=expandK(MD[k]); assert not dM(tg),k
    for n in (2,3,4,5,6):
        cs=set()
        for w in cands(*MV[k],MDEG[k],n):
            for v in EM.N({w:1}): cs.add(v)
        cols={(w,()):v for w in sorted(cs) if (v:=dM({w:1}))}
        x=lin(cols,tg)
        if x is not None and integral(x): KB[k]={w:int(c) for (w,_),c in x.items()}; break
    else: print(k,'FAIL'); break
    assert dM(KB[k])==tg; print(k,n,len(cols),sh(KB[k],30))
pickle.dump((TH,KB),open('base.pkl','wb'))

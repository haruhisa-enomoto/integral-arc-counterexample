from spy import *
import spy, time
W,KS_,TH_,RC_,DF_,COST_,TM_,gn,gs=pickle.load(open('lad.pkl','rb')); spy.W=W; KS.update(KS_); TH.update(TH_); RC.update(RC_); spy.DF=DF=DF_
PA,PIM=DAT['PA'],DAT['PIM']; nS=29
labs=C.names[8:128]+['eta']
shr=lambda r:[{tuple(a+W.nA for a in w):c for w,c in q.items()} for q in r]
MSr=jl('MS')
def rw(r): 
    o=[{} for _ in range(nS)]
    for i,p in r: o[i]={tuple(a+W.nA for a in w):c for w,c in dj(p).items()}
    return o
NP={l:[rw(MSr[k*nS+a]) for a in range(nS)] for k,l in enumerate(labs[:120])}
NP['eta']=[[{} for _ in range(nS)] for _ in range(nS)]; NP['eta'][cs['e']][cs['h']]={(W.nA+C.ix['eta'],):1}
dP_=[rw(r) for r in jl('MSd')]
def star(r,M):
    o={}
    for b,p in r.items():
        for i,q in enumerate(M[b]):
            if q: padd(o.setdefault(i,{}),W.mul(p,q))
    return {i:p for i,p in o.items() if p}
def radd(r,s,c=1):
    for i,p in s.items(): padd(r.setdefault(i,{}),p,c)
    return r
def enR(F): return {cs[b]:q for b,p in F.items() if (q:=enW(p))}
PI={v:enR(PIM[v]) for v in range(8)}; F={l:enR(PA.get(l,{})) for l in labs}
li={l:i for i,l in enumerate(labs)}; ldeg={l:C.deg[C.ix[l]] for l in labs}; lt={l:C.l[C.ix[l]] for l in labs}; ls={l:C.r[C.ix[l]] for l in labs}; ve={C.ix['e%d'%i]:i for i in range(8)}
out=[]
def test(nm,r):
    for i,z in r.items():
        if z:
            ok,u,t,zz=expandz(z); out.append((t,nm,scells[i],u))
            if not ok: print('BAD',nm,scells[i],len(z),W.show(zz))
for v in range(8):
    r={i:W.d(p) for i,p in PI[v].items()}; radd(r,star(PI[v],dP_),-1); test(('pi',v),r)
def foxw(w):
    if not w: return {}
    if isE(w[0]): return foxw(w[1:])
    r=F[w[0]]
    for a in w[1:]:
        if not isE(a): r=star(r,NP[a])
    r={i:dict(p) for i,p in r.items()}
    return radd(r,{i:W.mul({(A.ix[w[0]],):1},p) for i,p in foxw(w[1:]).items()},SGZ(ldeg[w[0]]))
Dl={l:{tuple(C.names[a] for a in w):c for w,c in C.D[C.ix[l]].items()} for l in labs}
t0=time.time()
for l in labs:
    dg=ldeg[l]; r={i:W.d(p) for i,p in F[l].items()}
    radd(r,star(F[l],dP_),-SGZ(dg-1)); radd(r,star(PI[ve[lt[l]]],NP[l]),-1); radd(r,{i:W.mul({(A.ix[l],):1},p) for i,p in PI[ve[ls[l]]].items()})
    for w,c in Dl[l].items(): radd(r,foxw(w),c)
    test(l,r)
print('labels',len(labs),'F terms',sum(len(p) for f in F.values() for p in f.values()),'needing expansion',len(out),'%.1fs'%(time.time()-t0))
for t,nm,c,u in sorted(out,key=lambda t:-t[0])[:14]: print(t,nm,c,len(u))

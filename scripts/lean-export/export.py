"""write the ladder and the label rows of P tensor S for Lean"""
from lab import *
KL=pickle.load(open('ka_last.pkl','rb')); pr={w:c for w,c in KL['prim'].items() if 'U.zeta' not in w}
KS['K(p0r|U.mu0)']={}
KS[T0]={(val(T0,enW(pr),enW(MD[T0])),):1}
PI={v:enR(PIM[v]) for v in PIM}; F={l:enR(PA[l]) for l in labs}
names=[x.replace('@','cell') if x[0]=='@' else x for x in W.names]
json.dump(dict(n0=W.n0,names=names,deg=W.deg,l=W.l,r=W.r,D=[js(p) for p in W.D],steps=W.steps),open('psLadder.json','w'),separators=(',',':'))
def foxw(w):
    if not w: return {}
    if isE(w[0]): return foxw(w[1:])
    r=F[w[0]]
    for a in w[1:]:
        if not isE(a): r=star(r,NP[a])
    r={i:dict(p) for i,p in r.items()}
    return radd(r,{i:W.mul({(A.ix[w[0]],):1},p) for i,p in foxw(w[1:]).items()},SGZ(L[w[0]]['deg'] if w[0]!='eta' else -1))
us={}; cost=0
for k,l in enumerate(labs):
    dg=L[l]['deg']; src,tgt=int(L[l]['src']),int(L[l]['tgt']); r={i:W.d(p) for i,p in F[l].items()}
    radd(r,star(F[l],dP_),-SGZ(dg-1)); radd(r,star(PI[tgt],NP[l]),-1); radd(r,{i:W.mul({(A.ix[l],):1},p) for i,p in PI[src].items()})
    for w,c in D[l].items(): radd(r,foxw(w),c)
    for i,z in r.items():
        if z:
            ok,u,t,zz=expandz(z); assert ok,(l,i); us[(k,i)]=u; cost+=t
for v in PI:
    r={i:W.d(p) for i,p in PI[v].items()}; radd(r,star(PI[v],dP_),-1); assert not any(r.values())
row=lambda r:[[i,js(p)] for i,p in sorted(r.items()) if p]
json.dump(dict(F=[row(F[l]) for l in labs],pi=[row(PI[v]) for v in range(8)],us=[[k,i,u] for (k,i),u in sorted(us.items())],labs=labs),open('psLab.json','w'),separators=(',',':'))
print('steps',len(W.steps),'letters',len(W.names),'label expansions',cost,[(labs[k],i,len(u)) for (k,i),u in us.items()])

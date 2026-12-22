from psy import *
base_(); go(STEPS)
s_=pickle.load(open('stG.pkl','rb')); PA,PIM=s_['PA'],s_['PIM']
cellsP=list(pidx); cp={b:i for i,b in enumerate(cellsP)}
labs=[a for a in A.names[8:128]]+['eta']; lk={l:i for i,l in enumerate(labs)}
def rowsP(ent):
    r=[{} for _ in cellsP]
    for (j,i),p in ent.items(): r[cp[j]][cp[i]]={tuple(a+W.nA for a in w):c for w,c in encP(C,vn,p).items()}
    return r
NP={l:rowsP(Pimg[l]) for l in labs}; dP_=rowsP(predd)
def star(r,M):
    o={}
    for b,p in r.items():
        for i,q in M[b].items(): padd(o.setdefault(i,{}),W.mul(p,q))
    return {i:p for i,p in o.items() if p}
def radd(r,s,c=1):
    for i,p in s.items(): padd(r.setdefault(i,{}),p,c)
    return r
KA={}
def enR(F): return {cp[b]:q for b,p in F.items() if (q:=enW(p))}
T0='KA(rel3S_2|e)'
if __name__=='__main__':
    used=[l for l in PA if any(T0 in w for p in PA[l].values() for w in p)]; print('last letter used in',used)
    if T0 not in KS: # placeholder: a letter with the target differential
        tg=enW(MD[T0]); n=len(W.names); g,l,r=next(iter({(sum(W.deg[a] for a in w)-1,W.l[w[0]],W.r[w[-1]]) for w in tg})); W.new(T0,g,l,r,tg); KS[T0]={(n,):1}
    PI={v:enR(PIM[v]) for v in PIM}; F={l:enR(PA[l]) for l in labs}
    tot=0; exps_=[]
    def test(nm,r):
        global tot
        for i,z in r.items():
            if z:
                ok,u,t,zz=expandz(z); exps_.append((t,nm,cellsP[i],[W.names[a] for a in u]))
                if not ok: print('BAD',nm,cellsP[i],W.show(zz))
    for v in PI:
        r={i:W.d(p) for i,p in PI[v].items()}; radd(r,star(PI[v],dP_),-1); test('pi%d'%v,r)
    def foxw(w):
        if not w: return {}
        if isE(w[0]): return foxw(w[1:])
        r=F[w[0]]
        for a in w[1:]:
            if not isE(a): r=star(r,NP[a])
        r={i:dict(p) for i,p in r.items()}
        s=SGZ(L[w[0]]['deg'] if w[0]!='eta' else -1)
        return radd(r,{i:W.mul({(A.ix[w[0]],):1},p) for i,p in foxw(w[1:]).items()},s)
    for l in labs:
        dg=L[l]['deg']; src,tgt=int(L[l]['src']),int(L[l]['tgt'])
        r={i:W.d(p) for i,p in F[l].items()}
        radd(r,star(F[l],dP_),-SGZ(dg-1)); radd(r,star(PI[tgt],NP[l]),-1)
        radd(r,{i:W.mul({(A.ix[l],):1},p) for i,p in PI[src].items()})
        for w,c in D[l].items(): radd(r,foxw(w),c)
        test(l,r)
    print('F terms',sum(len(p) for f in F.values() for p in f.values()),'needing expansion',len(exps_)); print(sorted(exps_,key=lambda t:-t[0])[:12])

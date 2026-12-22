from spy import *
import time
TT,KB=pickle.load(open('../ps/base.pkl','rb')); TH.update(TT)
def th6():
    G={'t':(4,5,0),'tInv':(5,4,0),'tHomL':(5,5,-1),'tHomR':(4,4,-1),'tHom2':(4,5,-2)}
    D0=DAT['D']; isE=lambda a:a in('e4','e5')
    def d0(p):
        r={}
        for w,c in p.items():
            s=1
            for i,a in enumerate(w):
                for v,e in ({} if a=='t' else D0[a]).items():
                    x=tuple(b for b in w[:i]+v+w[i+1:] if not isE(b)) or v; padd(r,{x:s*c*e})
                s*=-1 if G[a][2]%2 else 1
        return r
    ws=[]
    def go(w,v,e):
        if v==5 and e==-4 and w: ws.append(tuple(w))
        if len(w)==7: return
        for x,(l,r,g) in G.items():
            if l==v and e+g>=-4: go(w+[x],r,e+g)
    go([],4,0)
    tg={('t','tHom4'):1,('tHom2','tHomL'):1,('tHom5','t'):1,('tHomR','tHom2'):-1}
    def sub(p):
        r={}
        for w,c in p.items():
            q={():c}
            for a in w: q={u+v:x*y for u,x in q.items() for v,y in (TH[a] if a in TH else {(a,):1}).items()}
            padd(r,q)
        return r
    tg=sub(tg); print('tHom6 target',len(tg),d0(tg))
    import sys; sys.path.insert(0,'.')
    import io,contextlib
    with contextlib.redirect_stdout(io.StringIO()): from n12 import linsolve
    for n in (4,5,6,7):
        W_=[w for w in ws if len(w)<=n]; eq={}
        for i,w in enumerate(W_):
            for u,c in d0({w:1}).items(): eq.setdefault(u,[{},0])[0][i]=c
        for u,c in tg.items(): eq.setdefault(u,[{},0])[1]=c
        x=linsolve([tuple(e) for e in eq.values()],len(W_))
        if x: TH['tHom6']={w:int(c) for w,c in zip(W_,x) if c}; assert all(c==int(c) for c in x); print('tHom6',n,TH['tHom6']); return
    raise Exception
th6(); base_()
lm=lambda p:{tuple(A.ix[L0[a]] for a in w):c for w,c in p.items()}   # label words -> V letters
def setK(x,p=None):
    tg=enW(MD[x]); p=enW(KB[x]) if p is None else p
    z=padd(W.d(p),tg,-1)
    if not p: assert not z; KS[x]={}; return
    KS[x]=one(val(x,p,tg))
for x in ('K(h|tInv)','K(e|tHomR)'): setK(x)
xs=lambda n,known:enW({w:c for w,c in MD[n].items() if w[-1] not in known})
def retract(fn,names,groups,m,dgN):
    """groups: (test number, size); the system Tot is solved by column steps, letters are read off by P"""
    R=pickle.load(open(fn,'rb')); NN,I,Pr=R['NN'],R['I'],R['P']; N_=len(NN); n=len(I)
    X=[{w:SGZ(dgN[l])*c for w,c in xs(NN[l],NN).items()} for l in range(N_)]
    Y=[{} for _ in range(n)]
    for a in range(n):
        for l in range(N_):
            if I[a][l]: padd(Y[a],W.mul(lm(I[a][l]),X[l]))
    S={}; o=0; return_=[]
    off=[]
    for t,M_ in groups:
        q=len(TM[t][0]); off.append((o,q)); X_=[]
        for a in range(q):
            z=dict(Y[o+a])
            for b,s in S.items():
                if M_ and M_[a][b]: padd(z,W.mul(lm(M_[a][b]),s),-1)
            X_.append(z)
        k=step('col',t,m,W.nA+C.ix['e4'],X_,['%s%d_%d'%(names,o,a) for a in range(q)])
        for a in range(q): S[o+a]=one(k+a)
        o+=q
    tgt=None
    for l in range(N_):
        p={}
        for a in range(n):
            if Pr[l][a]: padd(p,W.mul(lm(Pr[l][a]),S[a]))
        KS[NN[l]]=p
    # the values, in an order in which the targets are known
    vals={x:KS.pop(x) for x in NN}; todo=list(NN)
    while todo:
        for x in list(todo):
            if any(w[-1] in todo for w in MD[x]): continue
            if len(vals[x])==1 and len(next(iter(vals[x])))==1 and abs(next(iter(vals[x].values())))==1 and not padd(W.d(vals[x]),enW(MD[x]),-1): KS[x]=vals[x]
            else: KS[x]=one(val(x,vals[x],enW(MD[x])))
            todo.remove(x)
import io,contextlib
with contextlib.redirect_stdout(io.StringIO()): import tot,n5
TOT=tot.Tot[2]; T5_=n5.M5
retract('tot.pkl','ka',[(2,None)]*3+[(1,[TOT[24+5*j+a] for a in range(5)]) for j in range(4)],-1,tot.dgN)
print('KA done',len(W.names),len(W.steps),max(COST))
retract('tot5.pkl','ki',[(2,None),(1,[T5_[8+a] for a in range(5)])],-2,n5.dg5)
print('KI done',len(W.names),len(W.steps),max(COST)); BAD=[x for x in KS if x in MD and padd(W.d(KS[x]),enW(MD[x]),-1)]; print('letters with other differential',BAD)
# the comparison of gamma
gn=['G.p0[0]','G.p0[1]','G.p1[0]']+['G.g0[%d,%s]'%(k,p) for k in range(3) for p in [a[7:-1] for a in A.names if a.startswith('G.g0[0,')]]+['G.g1[%d,%s]'%(k,p) for k in range(2) for p in [a[7:-1] for a in A.names if a.startswith('G.g1[0,')]]
assert set(gn)==set(DAT['GE']),(len(gn),len(DAT['GE'])); gi={A.ix[vn(g)]:i for i,g in enumerate(gn)}; gs=[-1 if neg(g) else 1 for g in gn]
print('cells of the comparison',len(gn))

dgG=[-1-DAT['DEG'][g] for g in gn]  # m = 0: deg g = m - 1 - dg + 1
# letter g = gs * table letter; d g_p = sgn_p (X_p - sum De_pq g_q)
FIX={A.ix['GN.c1[1]']}; assert FIX<=set(DF)
DeG=[[{} for _ in gn] for _ in gn]
for p,g in enumerate(gn):
    Dg={}
    for w,c in A.D[A.ix[vn(g)]].items():
        j=next((j for j,a in enumerate(w) if a in FIX),None)
        padd(Dg,{w:c} if j is None else W.mul(W.mul({w[:j]:1} if j else {(A.l[w[0]],):1},DF[w[j]]),{w[j+1:]:c} if w[j+1:] else {(A.r[w[j]],):c}))
    for w,c in Dg.items():
        if w[-1] in gi: DeG[p][gi[w[-1]]][w[:-1] or (A.l[w[-1]],)]=-SGZ(dgG[p])*c*gs[p]*gs[gi[w[-1]]]
        else: assert not any(a in gi for a in w),(g,A.names[w[-1]])
vG=[A.l[A.ix[vn(g)]] for g in gn]
TM[3]=(dgG,vG,DeG); assert all(A.deg[A.ix[vn(g)]]==DAT['DEG'][g] for g in gn)
A_d=lambda p:W.d(p)
bad=0
for a in range(138):
    for b in range(138):
        z={w:SGZ(dgG[a])*c for w,c in A_d(DeG[a][b]).items()} if DeG[a][b] else {}
        for i in range(138):
            if DeG[a][i] and DeG[i][b]: padd(z,W.mul(DeG[a][i],DeG[i][b]))
        if z and not expandz(z)[0]: bad+=1
print('De^2 bad',bad,'entries',sum(len(x) for r in DeG for x in r))
t0=time.time()
X=[]
for p,g in enumerate(gn):
    v=enW({(g,'@e'):1}); padd(v,enW(DAT['GE'][g]),-1); X.append(v)
m=1+DAT['DEG'][gn[0]]-1+dgG[0]
k=step('col',3,DAT['DEG'][gn[0]]+dgG[0],W.nA+C.ix['e4'],X,['KW|'+g for g in gn])
for i,g in enumerate(gn): KS['KW|'+g]={(k+i,):SGZ(dgG[i])}
print('gamma done',len(W.names),len(W.steps),'X',sum(map(len,X)),max(COST),'%.1fs'%(time.time()-t0))
pickle.dump((W,KS,TH,RC,DF,COST,TM,gn,gs),open('lad.pkl','wb'))

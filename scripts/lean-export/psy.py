"""P tensor S: union table with the letters of gamma kept, explicit values used only where needed."""
from exps import *
import time
TH,KB=pickle.load(open('base.pkl','rb'))
A=eta1(Tab(P+'U.json')); C=Tab(P+'V.json')
cellsS=list(sidx); ci={a:i for i,a in enumerate(cellsS)}
dj=lambda p:{tuple(w):c for c,w in p}
jl=lambda n:json.load(open(n+'.json'))
assert jl('SuccIdx')==cellsS
M={}; acts={}; nS=29
for k,r in enumerate(jl('MS')): M.setdefault(A.names[8+k//nS],[]).append([(i,dj(p)) for i,p in r])
LAM=['U.dInf','U.lam3','U.lam2','U.mu2','U.mu0']
for k,r in enumerate(jl('MSinf')): M.setdefault(LAM[k//nS],[]).append([(i,dj(p)) for i,p in r])
M['eta']=[[] for _ in cellsS]; M['eta'][ci['e']]=[(ci['h'],{(A.ix['eta'],):1})]
ACT=A.names[8:128]+['eta']+LAM
for x in ACT: acts[C.ix[x]]=x
de=[[(i,dj(p)) for i,p in r] for r in jl('MSd')]
W=Union(A,C,acts,M,de,[sidx[a]['deg'] for a in cellsS],[A.ix['e%d'%sidx[a]['base']] for a in cellsS],[C.ix['e%d'%sidx[a]['vert']] for a in cellsS])
DF={a:dj(p) for a,p in jl('ValsU')}; DF.update({W.nA+a:{tuple(W.nA+b for b in w):c for w,c in dj(p).items()} for a,p in jl('ValsV')})
W.steps=[]; COST=[]
def expand1(z,first,cap=10**6):
    used=[]; tot=len(z)
    while z:
        ds={a for w in z for a in w if a in DF}
        if not ds: return None,used,tot,z
        b_={a for a in ds if a<W.n0}; a=max(b_) if first and b_ else max(ds); used.append(a); r={}
        for w,c in z.items():
            if a not in w: padd(r,{w:c}); continue
            q={():c}
            for b in w: q={u+v:x*y for u,x in q.items() for v,y in (DF[a] if b==a else {(b,):1}).items()}
            tot+=len(q)
            for u,x in q.items(): padd(r,W.nfw(u),x)
        z=r
        if tot>cap: return None,used,tot,z
    return True,used,tot,z
def expandz(z,cap=10**6):
    a,b=expand1(z,True,cap),expand1(z,False,cap)
    if a[0] and b[0]: return min(a,b,key=lambda t:t[2])
    return a if a[0] else b
def testmat(k,T,off):
    J=json.load(open(P+k+'.json')); n=len(J['deg']); L0=json.load(open(P+'L.json'))['names']
    return J['deg'],[T.ix[L0[a]]+off for a in J['v']],[[{tuple(T.ix[L0[a]]+off for a in w):c for c,w in J['L'][i*n+j]} for j in range(n)] for i in range(n)]
# tests by number: (file, side)
TESTS=[('T0','A'),('T1','A'),('T2','A'),('T2','C'),('T3','C'),('T4','C'),('T7','C'),('T8','C'),('T10','C')]
TM=[testmat(k,A if s=='A' else C,0 if s=='A' else W.nA) for k,s in TESTS]
RT={'q1z':4,'q0i':5,'tri20':6,'tri21':7,'vi':8}; CT={'p0z':1,'p1i':2}
def step(kind,t,m,v,X,names):
    """one row or column for the test t; X in the order of the test"""
    dg,f,De=TM[t]; q=len(dg); n=len(W.names); us=[]
    for l in range(q):
        for w in X[l]:
            assert w and sum(W.deg[a] for a in w)==(m+dg[l] if kind=='row' else m-dg[l]),(names[l],'deg')
            assert (W.l[w[0]],W.r[w[-1]])==((v,f[l]) if kind=='row' else (f[l],v)),(names[l],'cut',W.show({w:1}))
        if kind=='row':
            z=W.d(X[l])
            for i in range(q): padd(z,W.mul(X[i],De[i][l]),-SGZ(m))
        else:
            z={w:SGZ(dg[l])*c for w,c in W.d(X[l]).items()}
            for i in range(q): padd(z,W.mul(De[l][i],X[i]))
        u=[]; tt=0
        if z:
            ok,u,tt,zz=expandz(z); assert ok,(names[l],'not closed',tt,W.show(zz))
        us.append(u); COST.append((tt,names[l]))
    for l in range(q): W.new(names[l],m-1+(dg[l] if kind=='row' else -dg[l]),v if kind=='row' else f[l],f[l] if kind=='row' else v,{})
    for l in range(q):
        z=dict(X[l])
        for i in range(q):
            if kind=='row': padd(z,W.mul({(n+i,):1},De[i][l]),-SGZ(m))
            else: padd(z,W.mul(De[l][i],{(n+i,):1}),-1)
        W.D[n+l]=z if kind=='row' else {w:SGZ(dg[l])*c for w,c in z.items()}
    W.steps.append(dict(kind=kind,n=n,t=t,m=m,v=v,X=[js(x) for x in X],us=us)); return n
def val(name,p,tgt):
    g,l,r=next(iter({(sum(W.deg[a] for a in w),W.l[w[0]],W.r[w[-1]]) for w in p}))
    z=padd(W.d(p),tgt,-1); u=[]; tt=0
    if z:
        ok,u,tt,zz=expandz(z); assert ok,(name,'target',tt,W.show(zz))
    n=len(W.names); W.new(name,g,l,r,tgt); DF[n]=p; COST.append((tt,name))
    W.steps.append(dict(kind='val',n=n,P=js(p),us=u)); return n
from union import js
KS={}; phs={}; LT={}
def enW(p):
    r={}
    for w,c in p.items():
        q={():c}; left=True
        for a in w:
            if a[0]=='@': t={(W.n1+ci[a[1:]],):1}; left=False
            elif a in KS: t=KS[a]; left=False
            elif a in TH:
                t={}
                for u,e in TH[a].items():
                    s={():e}
                    for x in u: s={y+z:f*g for y,f in s.items() for z,g in (LT[x] if left and x in LT else {((A if left else C).ix[x]+W.nA*(not left),):1}).items()}
                    padd(t,s)
            elif a in phs: t={(phs[a],):1}
            elif left and a in LT: t=LT[a]
            else:
                f,T=(un,A) if left else (vn,C); t={(T.ix[f(a)]+(0 if left else W.nA),):-1 if neg(a) else 1}
            q={u+v:x*y for u,x in q.items() for v,y in t.items()}
        padd(r,q)
    return W.nf(r)
def base_():
    e4,e5,t=(A.ix[x] for x in ('e4','e5','t')); one=lambda *w:{w:1}
    n=step('row',0,1,e5,[{},{(e5,):-1}],['tInv','tHomL']); LT['tInv']=one(n); LT['tHomL']=one(n+1)
    n2=step('row',0,0,e4,[{(t,n):1,(e4,):-1},{(t,n+1):1}],['tHomR','-tHom2']); LT['tHomR']=one(n2); LT['tHom2']={(n2+1,):-1}
    c4=W.nA+C.ix['e4']; n=step('row',3,1,c4,[{},{},{(c4,):-1}],['ph_20','ph_21','ph_22'])
    for i in range(3): phs['ph_2%d'%i]=n+i
    for x in BASE:
        if '|U.' in x: assert not enW(MD[x]),x; KS[x]={}
    for x in KB: KS[x]={(val(x,enW(KB[x]),enW(MD[x])),):1}
def go(steps):
    for q,s in enumerate(steps):
        if s[0]=='def':
            p=enW(s[2])
            if len(p)==0 or (len(p)==1 and len(next(iter(p)))==1 and abs(next(iter(p.values())))==1): KS[s[1]]=p
            else: KS[s[1]]={(val(s[1],p,enW(s[3])),):1}
        else:
            kind,name,test,m,v,X=s; cols,_=(TESTR if kind=='row' else TESTC)[test]; t=(RT if kind=='row' else CT)[test]; J=TM[t][0]
            f=cols[next(iter(cols))][1]-J[0]; assert [x[1]-f for x in cols.values()]==J
            ns=['%s_%s'%(name,l) for l in cols]
            vv=A.ix['e%d'%v] if kind=='row' else W.nA+C.ix['e%d'%v]
            sg=1
            if kind=='col' and f: raise AssertionError('shifted column test')
            n=step(kind,t,m+f,vv,[enW(X[l]) for l in cols],ns)
            for i,x in enumerate(ns): KS[x]={(n+i,):1}
if __name__=='__main__':
    print('letters',W.nA,W.nC,W.nc,'facts',len(DF)); base_(); go(STEPS); print('steps',len(W.steps),'letters',len(W.names),'X',sum(len(x) for s in W.steps for x in s.get('X',[s.get('P',[])])),'exp',sum(c[0] for c in COST),max(COST))

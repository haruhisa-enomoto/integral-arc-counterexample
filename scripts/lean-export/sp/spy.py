"""S tensor P: union of V (left) and U with the pin (right) over the 35 cells of P"""
import json,pickle,re,sys,time
from union import Tab,Union,padd,js,sgz as SGZ
P='../'; jl=lambda n:json.load(open(n+'.json')); dj=lambda p:{tuple(w):c for c,w in p}
def eta1(A):
    i=A.n; A.names=A.names+['eta']; A.deg=A.deg+[-1]; A.l=A.l+[A.ix['e4']]; A.r=A.r+[A.ix['e5']]
    A.D=A.D+[{(A.ix['g'],):1,(A.ix['t'],):-1}]; A.ix['eta']=i; A.n+=1; return A
A=Tab(P+'V.json'); C=eta1(Tab(P+'U.json')); DAT=pickle.load(open('all.pkl','rb')); MD=DAT['MD']
Lj=jl(P+'L'); L0=Lj['names']
cells=jl('PredIdx'); ci={a:i for i,a in enumerate(cells)}; nP=35; scells=jl('SuccIdx'); cs={a:i for i,a in enumerate(scells)}
info={a:(DAT['MDEG']['@'+a],)+tuple(DAT['MV']['@'+a]) for a in cells}  # -deg, base, vert
M={}; 
for k,r in enumerate(jl('MP')): M.setdefault((C.names[8+k//nP] if k//nP<120 else 'eta'),[]).append([(i,dj(p)) for i,p in r])
assert len(M)==121 and all(len(v)==35 for v in M.values()),(len(M),{len(v) for v in M.values()})
acts={C.ix[x]:x for x in M}
de=[[(i,dj(p)) for i,p in r] for r in jl('MPd')]
W=Union(A,C,acts,M,de,[-info[a][0] for a in cells],[A.ix['e%d'%info[a][1]] for a in cells],[C.ix['e%d'%info[a][2]] for a in cells])
DF={a:dj(p) for a,p in jl('ValsV')}; DF.update({W.nA+a:{tuple(W.nA+b for b in w):c for w,c in dj(p).items()} for a,p in jl('ValsU')})
COST=[]
def un(a):
    m=re.match(r'Gs\.p0\[(\d),(\w)\]$',a)
    if m: return 'N.c0[%s,%d]'%(m.group(1),'xyr'.index(m.group(2)))
    if a.startswith('Gs.p1'): return 'N.c1'+a[5:]
    if a.startswith('Gs.'): return 'G.'+a[3:]
    if a.startswith('Ns.'): return 'D.'+a[3:]
    if a.startswith('Is('):
        c,x=a[3:-1].split('|'); return 'X.%s[](%s|e)'%({'U.lam3':'l3','U.lam2':'l2','U.dInf':'dI','U.mu2':'m2','U.mu0':'m0'}[x],c)
    return a
def vn(a):
    if a.startswith('G.p0['): return 'GN.c0'+a[4:]
    if a.startswith('G.p1['): return 'GN.c1'+a[4:]
    if a.startswith('N.'): return 'N3.'+a[2:]
    return a
def neg(a): return a.startswith(('Gs.p1[','G.p1[')) or bool(re.match(r'Gs\.p0\[\d,r\]$',a))
isE=lambda a:len(a)==2 and a[0]=='e' and a[1].isdigit()
TH={'tHom3':{('tHomL','tHomL','tInv'):1,('tHomL','tInv','tHomR'):-1,('tInv','tHom2','tInv'):1,('tInv','tHomR','tHomR'):1}}
KS={}; RC={}   # RC: letters tInv.. on the right side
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
    J=jl(P+k); n=len(J['deg'])
    return J['deg'],[T.ix[L0[a]]+off for a in J['v']],[[{tuple(T.ix[L0[a]]+off for a in w):c for c,w in J['L'][i*n+j]} for j in range(n)] for i in range(n)]
TM=[testmat('T0',A,0),testmat('T5',A,0),testmat('T6',A,0),None,testmat('T0',C,W.nA)]
def step(kind,t,m,v,X,names):
    dg,f,De=TM[t]; q=len(dg); n=len(W.names); us=[]
    for l in range(q):
        for w in X[l]:
            assert w and sum(W.deg[a] for a in w)==(m+dg[l] if kind=='row' else m-dg[l]),(names[l],'deg',W.show({w:1}),sum(W.deg[a] for a in w),m,dg[l])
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
    (g,l,r),=sorted({(sum(W.deg[a] for a in w),W.l[w[0]],W.r[w[-1]]) for w in p}) if len({(sum(W.deg[a] for a in w),W.l[w[0]],W.r[w[-1]]) for w in p})==1 else [None]*2
    z=padd(W.d(p),tgt,-1); u=[]; tt=0
    if z:
        ok,u,tt,zz=expandz(z); assert ok,(name,'target',len(z),tt,W.show(zz))
    n=len(W.names); W.new(name,g,l,r,tgt); DF[n]=p; COST.append((tt,name))
    W.steps.append(dict(kind='val',n=n,P=js(p),us=u)); return n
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
                    for x in u: s={y+z:f*g for y,f in s.items() for z,g in enW1(x,left).items()}
                    padd(t,s)
            else: t=enW1(a,left)
            q={u+v:x*y for u,x in q.items() for v,y in t.items()}
        padd(r,q)
    return W.nf(r)
def enW1(a,left):
    if not left and a in RC: return RC[a]
    f,T=(vn,A) if left else (un,C); return {(T.ix[f(a)]+(0 if left else W.nA),):-1 if neg(a) else 1}
def one(n): return {(n,):1}
def base_():
    e4,e5,t=(W.nA+C.ix[x] for x in ('e4','e5','t'))
    n=step('row',4,1,e5,[{},{(e5,):-1}],['r.tInv','r.tHomL']); RC['tInv']=one(n); RC['tHomL']=one(n+1)
    n2=step('row',4,0,e4,[{(t,n):1,(e4,):-1},{(t,n+1):1}],['r.tHomR','r.-tHom2']); RC['tHomR']=one(n2); RC['tHom2']={(n2+1,):-1}

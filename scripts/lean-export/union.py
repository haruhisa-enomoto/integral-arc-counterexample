"""Union table in Python: letters of A (through pt), of C (through blk), cells; same rewriting as Lean."""
import json,sys
def sgz(m): return 1 if m%2==0 else -1
class Tab:
    def __init__(s,path):
        d=json.load(open(path)); s.names=d['names']; s.deg=d['deg']; s.l=d['l']; s.r=d['r']
        s.D=[{tuple(w):c for c,w in p} for p in d['D']]; s.ix={n:i for i,n in enumerate(s.names)}; s.n=len(s.names)
def padd(p,q,c=1):
    for w,e in q.items():
        x=p.get(w,0)+c*e
        if x: p[w]=x
        else: p.pop(w,None)
    return p
def psub(p,s):
    """substitute letters by polynomials"""
    if not any(a in s for w in p for a in w): return p
    r={}
    for w,c in p.items():
        q={():c}
        for a in w: 
            t=s.get(a)
            q={u+(a,):x for u,x in q.items()} if t is None else {u+v:x*y for u,x in q.items() for v,y in t.items()}
        padd(r,q)
    return r
class Union:
    def __init__(s,A,C,act,M,delta,dg,base,vert):
        """act: C letter -> matrix key; M[key][a] = list of (i,poly in A); base/vert letters"""
        s.A,s.C=A,C; s.nA,s.nC,s.nc=A.n,C.n,len(dg); s.n1=s.nA+s.nC; s.n0=s.n1+s.nc
        sh=lambda p:{tuple(a+s.nA for a in w):c for w,c in p.items()}
        s.names=['u:'+x for x in A.names]+['v:'+x for x in C.names]+['@%d'%i for i in range(s.nc)]
        s.deg=A.deg+C.deg+[-d for d in dg]; s.l=A.l+[s.nA+x for x in C.l]+list(base); s.r=A.r+[s.nA+x for x in C.r]+[s.nA+v for v in vert]
        s.D=[dict(p) for p in A.D]+[sh(p) for p in C.D]
        cells=lambda r,c=1:{w+(s.n1+i,):c*e for i,p in r for w,e in p.items()}
        s.D+=[cells(delta[a],-sgz(dg[a])) for a in range(s.nc)]
        s.T={}
        for c,k in act.items():
            for a in range(s.nc): s.T[(s.n1+a,s.nA+c)]=cells(M[k][a])
        s.memo={}; s.dm={}; s.steps=[]
    def nfw(s,w):
        """normal form of a word"""
        if w in s.memo: return s.memo[w]
        v=list(w); i=0
        while i+1<len(v):
            if s.l[v[i+1]]==v[i]: del v[i]; i=max(i-1,0)
            elif s.r[v[i]]==v[i+1]: del v[i+1]
            else: i+=1
        v=tuple(v); r=None
        for i in range(len(v)-1):
            t=s.T.get((v[i],v[i+1]))
            if t is not None:
                r={}
                for x,e in t.items(): padd(r,s.nfw(v[:i]+x+v[i+2:]),e)
                break
        if r is None: r={v:1}
        s.memo[w]=r; return r
    def nf(s,p):
        r={}
        for w,c in p.items(): padd(r,s.nfw(w),c)
        return r
    def d(s,p):
        r={}
        for w,c in p.items():
            g=1
            for i,a in enumerate(w):
                for v,e in s.D[a].items(): padd(r,s.nfw(w[:i]+v+w[i+1:]),c*g*e)
                g*=sgz(s.deg[a])
        return r
    def mul(s,p,q):
        r={}
        for u,a in p.items():
            for v,b in q.items(): padd(r,s.nfw(u+v),a*b)
        return r
    def new(s,name,deg,l,r,D): s.names.append(name); s.deg.append(deg); s.l.append(l); s.r.append(r); s.D.append(D)
    def show(s,p,n=6): return ' '.join('%+d*%s'%(c,'.'.join(s.names[a] for a in w)) for w,c in list(p.items())[:n])+(' ..%d'%len(p) if len(p)>n else '')
    def solve(s,kind,names,m,ld,rd,lc,rc,L,R,X,contr):
        p,q,n=len(ld),len(rd),len(s.names)
        for j in range(p):
            for l in range(q):
                for w in X[j][l]:
                    assert w and sum(s.deg[a] for a in w)==m+rd[l]-ld[j],(names[j][l],'deg',s.show({w:1}),m,rd[l],ld[j])
                    assert s.l[w[0]]==lc[j] and s.r[w[-1]]==rc[l],(names[j][l],'cut',s.show({w:1}))
                z={}
                for i in range(p): padd(z,s.mul(L[j][i],X[i][l]))
                padd(z,s.d(X[j][l]),sgz(ld[j]))
                for i in range(q): padd(z,s.mul(X[j][i],R[i][l]),-sgz(m))
                assert not z,('not closed',names[j][l],s.show(z))
        for j in range(p):
            for i in range(q): s.new(names[j][i],m-1+rd[i]-ld[j],lc[j],rc[i],{})
        at=lambda j,i:{(n+j*q+i,):1}
        for j in range(p):
            for l in range(q):
                z=dict(X[j][l])
                for i in range(p): padd(z,s.mul(L[j][i],at(i,l)),-1)
                for i in range(q): padd(z,s.mul(at(j,i),R[i][l]),-sgz(m))
                s.D[n+j*q+l]={w:sgz(ld[j])*c for w,c in z.items()}
        s.steps.append(dict(kind=kind,n=n,p=p,q=q,m=m,ld=ld,rd=rd,lc=lc,rc=rc,contr=contr,L=[js(x) for r in L for x in r],
            R=[js(x) for r in R for x in r],X=[js(x) for r in X for x in r]))
    def define(s,name,p,tgt=None):
        assert p,name
        ww={(sum(s.deg[a] for a in w),s.l[w[0]],s.r[w[-1]]) for w in p}; assert len(ww)==1,(name,ww,[s.show({w:1}) for w in p][:8])
        (g,l,r),=ww; D=s.d(p)
        if tgt is not None:
            z=padd(s.nf(tgt),D,-1); assert not z,(name,'target differs',s.show(z))
            D=tgt
        s.new(name,g,l,r,D); s.steps.append(dict(kind='def',n=len(s.names)-1,P=js(p)))
def js(p): return [[int(c),list(w)] for w,c in sorted(p.items(),key=lambda t:(len(t[0]),t[0]))]

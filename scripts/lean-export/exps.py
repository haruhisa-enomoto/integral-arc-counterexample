import io,contextlib,json,re,sys,pickle
with contextlib.redirect_stdout(io.StringIO()):
    from fin import *
    division(); finish()
from union import Tab,Union,padd,psub,sgz as SGZ
P='../'
def eta1(A):
    """table of U with the pin"""
    i=A.n; A.names=A.names+['eta']; A.deg=A.deg+[-1]; A.l=A.l+[A.ix['e4']]; A.r=A.r+[A.ix['e5']]
    A.D=A.D+[{(A.ix['g'],):1,(A.ix['t'],):-1}]; A.ix['eta']=i; A.n+=1; return A
def tinv(A):
    e4,e5,t=A.ix['e4'],A.ix['e5'],A.ix['t']; n=A.n
    for i,(nm,dg,l,r) in enumerate((('tInv',0,e5,e4),('tHomL',-1,e5,e5),('tHomR',-1,e4,e4),('tHom2',-2,e4,e5))):
        assert nm not in A.ix; A.names.append(nm); A.deg.append(dg); A.l.append(l); A.r.append(r); A.ix[nm]=n+i
    I,L_,R_,H=n,n+1,n+2,n+3
    A.D+=[{},{(I,t):1,(e5,):-1},{(t,I):1,(e4,):-1},{(R_,t):1,(t,L_):-1}]; A.n+=4; return A
A=tinv(eta1(Tab(P+'U.json'))); C=Tab(P+'V.json')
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
miss=set()
def enc(T,f,w):
    r=[]
    for a in w:
        b=f(a)
        if b not in T.ix: miss.add((('u:' if T is A else 'v:')+a)); return None
        r.append(T.ix[b])
    return tuple(r)
def neg(a): return a.startswith(('Gs.p1[','G.p1[')) or bool(re.match(r'Gs\.p0\[\d,r\]$',a))
def encP(T,f,p): return {enc(T,f,w):c*(-1)**sum(map(neg,w)) for w,c in p.items()}
cellsS=list(sidx); ci={a:i for i,a in enumerate(cellsS)}

"""the 12 letters KA as a retract of a column system built from 3 T6 and 4 T5"""
import sys,json,pickle,itertools
from fractions import Fraction
from union import Tab,padd,sgz
P='../'; L=Tab(P+'L.json'); N=8
def nfw(w):
    v=list(w); i=0
    while i+1<len(v):
        if L.l[v[i+1]]==v[i]: del v[i]; i=max(i-1,0)
        elif L.r[v[i]]==v[i+1]: del v[i+1]
        else: i+=1
    return tuple(v)
def mul(p,q):
    r={}
    for u,a in p.items():
        for v,b in q.items(): padd(r,{nfw(u+v):a*b})
    return r
def d(p):
    r={}
    for w,c in p.items():
        g=1
        for i,a in enumerate(w):
            for v,e in L.D[a].items(): padd(r,{nfw(w[:i]+v+w[i+1:]):c*g*e})
            g*=sgz(L.deg[a])
    return r
def test(k):
    J=json.load(open(P+k+'.json')); n=len(J['deg'])
    return J['deg'],J['v'],[[{tuple(w):c for c,w in J['L'][i*n+j]} for j in range(n)] for i in range(n)]
T5=test('T5'); T6=test('T6')
sh=lambda p:' '.join('%+d*%s'%(c,'.'.join(L.names[a] for a in w)) for w,c in p.items()) or '0'
g=lambda s:{tuple(L.ix[x] for x in s.split('.')):1}
def dd2(T):
    dg,v,De=T; n=len(dg); bad=0
    for a in range(n):
        for b in range(n):
            z={w:sgz(dg[a])*c for w,c in d(De[a][b]).items()}
            for i in range(n): padd(z,mul(De[a][i],De[i][b]))
            bad+=bool(z)
    return bad
# which sign convention do the tests use: De^2 + sgn d(De) = 0
print('T5',dd2(T5),'T6',dd2(T6))
arrows=[i for i in range(8,128)]
from functools import lru_cache
@lru_cache(None)
def words(l,r,dg,n):
    """words in labels from vertex l to r, degree dg, at most n letters"""
    out=[]
    if l==r and dg==0: out.append((l,))
    def go(w,v,e):
        if w and v==r and e==dg: out.append(tuple(w))
        if len(w)==n: return
        for a in arrows:
            if L.l[a]==v and e+L.deg[a]>=dg: go(w+[a],L.r[a],e+L.deg[a])
    go([],l,0); return out
def linsolve(eqs,nv):
    """eqs: list of (dict var->coef, rhs)"""
    piv={}
    for e,b in eqs:
        e=dict(e); b=Fraction(b)
        while True:
            h=next((v for v in e if v in piv),None)
            if h is None: break
            c=e[h]; pe,pb=piv[h]
            for v,x in pe.items():
                y=e.get(v,0)-c*x
                if y: e[v]=y
                else: e.pop(v,None)
            b-=c*pb
        if not e:
            if b: return None
            continue
        h=min(e,key=lambda v:(abs(abs(e[v])-1),-v)); c=Fraction(e[h]); piv[h]=({v:Fraction(x)/c for v,x in e.items()},b/c)
        # keep reduced
        pe,pb=piv[h]
        for k,(qe,qb) in list(piv.items()):
            if k!=h and h in qe:
                c=qe[h]
                for v,x in pe.items():
                    y=qe.get(v,0)-c*x
                    if y: qe[v]=y
                    else: qe.pop(v,None)
                piv[k]=(qe,qb-c*pb)
    s=[Fraction(0)]*nv
    for k,(e,b) in piv.items(): s[k]=b
    return s
def chain(S,T,pin,sh_=0,n=3):
    """matrices F: S -> T of degree sh_, F[t][s], with T F = (sign) F S; pin: fixed entries {(t,s):poly}"""
    var=[]; 
    for t in range(len(T[0])):
        for s in range(len(S[0])):
            if (t,s) in pin: continue
            for w in words(T[1][t],S[1][s],sh_+S[0][s]-T[0][t],n): var.append((t,s,w))
    eq={}
    def put(t,s,p,v):
        for w,c in p.items():
            e=eq.setdefault((t,s,w),[{},0])
            if v is None: e[1]-=c
            else:
                e[0][v]=e[0].get(v,0)+c
                if not e[0][v]: del e[0][v]
    def eff(t,s,p,v):
        put(t,s,{w:sgz(T[0][t])*c for w,c in d(p).items()},v)
        for a in range(len(T[0])):
            if T[2][a][t]: put(a,s,mul(T[2][a][t],p),v)
        for b in range(len(S[0])):
            if S[2][s][b]: put(t,b,{w:-sgz(sh_)*c for w,c in mul(p,S[2][s][b]).items()},v)
    for i,(t,s,w) in enumerate(var): eff(t,s,{w:1},i)
    for (t,s),p in pin.items(): eff(t,s,p,None)
    x=linsolve([tuple(e) for e in eq.values()],len(var))
    if x is None: return None
    F=[[dict(pin.get((t,s),{})) for s in range(len(S[0]))] for t in range(len(T[0]))]
    for v,(t,s,w) in zip(x,var):
        if v: F[t][s][w]=v
    return F
def show(F):
    for i,r in enumerate(F):
        for j,p in enumerate(r):
            if p: print('  ',i,j,' '.join('%+s*%s'%(c,'.'.join(L.names[a] for a in w)) for w,c in p.items()))
if __name__=='__main__':
    tx=chain(T6,T5,{(1,3):g('kron_1_true'),(0,1):g('e1'),(0,2):{}}); print('x'); show(tx or [])
    ty=chain(T6,T5,{(1,3):g('kron_1_false'),(0,2):g('e1'),(0,1):{}}); print('y'); show(ty or [])
    pickle.dump((tx,ty),open('theta.pkl','wb'))

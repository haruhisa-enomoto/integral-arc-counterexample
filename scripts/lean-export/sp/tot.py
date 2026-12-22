"""N12 -> Tot -> N12 with composite 1"""
from n12 import *
tx=chain(T6,T5,{(1,3):g('kron_1_true')},1,2); ty=chain(T6,T5,{(1,3):g('kron_1_false')},1,2)
d_=pickle.load(open('../mi/spfinal.pkl','rb')); MD=d_['MD']
NN=['KA(abv_2_%d|e)'%k for k in range(3)]+['KA(abvR_2_%d|e)'%j for j in range(4)]+['KA(rel3_%d|e)'%k for k in range(2)]+['KA(rel3S_%d|e)'%k for k in range(3)]
dgN=[-1]*3+[0]*4+[0]*2+[1]*3; vN=[3]*3+[2]*4+[1]*2+[0]*3
De=[[{} for _ in NN] for _ in NN]
for l,n in enumerate(NN):
    assert d_['MV'][n][0]==vN[l] and d_['MDEG'][n]==-2-dgN[l]
    for w,c in MD[n].items():
        if w[-1] in NN: De[l][NN.index(w[-1])][tuple(L.ix[x] for x in w[:-1])]=-sgz(dgN[l])*c
N12=(dgN,vN,De); print('N12 d2',dd2(N12))
Y=3; sy=[1,-1,-1,0]; sx=[0,1,1,1]
off=lambda j:24+5*j
n=44; dg=T6[0]*3+T5[0]*4; v=T6[1]*3+T5[1]*4; M=[[{} for _ in range(n)] for _ in range(n)]
for k in range(3):
    for a in range(8):
        for b in range(8): M[8*k+a][8*k+b]=T6[2][a][b]
for j in range(4):
    for a in range(5):
        for b in range(5): M[off(j)+a][off(j)+b]=T5[2][a][b]
    for k,th,s in ((j,ty,sy[j]),(j-1,tx,sx[j])):
        if s and 0<=k<3:
            for a in range(5):
                for b in range(8): M[off(j)+a][8*k+b]={w:int(s*c) for w,c in th[a][b].items()}
Tot=(dg,v,M); print('Tot d2',dd2(Tot))
def chain2(S,T,n,post=None,target=None):
    """F: S->T with F post = target (extra linear condition)"""
    var=[(t,s,w) for t in range(len(T[0])) for s in range(len(S[0])) for w in words(T[1][t],S[1][s],S[0][s]-T[0][t],n)]
    eq={}
    def put(k,p,v):
        for w,c in p.items():
            e=eq.setdefault(k+(w,),[{},0]); e[0][v]=e[0].get(v,0)+c
            if not e[0][v]: del e[0][v]
    for i,(t,s,w) in enumerate(var):
        p={w:1}; put(('d',t,s),{u:sgz(T[0][t])*c for u,c in d(p).items()},i)
        for a in range(len(T[0])):
            if T[2][a][t]: put(('d',a,s),mul(T[2][a][t],p),i)
        for b in range(len(S[0])):
            if S[2][s][b]: put(('d',t,b),{u:-c for u,c in mul(p,S[2][s][b]).items()},i)
        if post:
            for b in range(len(post[0])):
                if post[s][b]: put(('p',t,b),mul(p,post[s][b]),i)
    if post:
        for t,r in enumerate(target):
            for b,p in enumerate(r):
                for w,c in p.items(): eq.setdefault(('p',t,b,w),[{},0])[1]+=c
    x=linsolve([tuple(e) for e in eq.values()],len(var))
    if x is None: return None
    F=[[{} for _ in S[0]] for _ in T[0]]
    for c,(t,s,w) in zip(x,var):
        if c: F[t][s][w]=int(c) if c==int(c) else c
    return F
if __name__=='__main__':
    one=[[({(v_,):1} if a==b else {}) for b in range(12)] for a,v_ in enumerate(vN)]
    # i with pinned diagonal: select through a projection with the unit entries
    sel=[[{} for _ in range(44)] for _ in range(12)]
    for k in range(3): sel[k][8*k+3]={(3,):1}
    for j in range(4): sel[3+j][off(j)+1]={(2,):1}
    # inclusion by the transposed elimination: solve F with pins
    import n12
    pin={(8*k+3,kk):({(3,):1} if k==kk else {}) for k in range(3) for kk in range(3)}
    for j in range(4):
        for jj in range(4): pin[(off(j)+1,3+jj)]={(2,):1} if j==jj else {}
    for nn in (1,2,3):
        I=chain(N12,Tot,pin,0,nn)
        if I: break
    print('i',nn,bool(I)); show(I or [])
    if I:
        for nn in (1,2,3):
            Pr=chain2(Tot,N12,nn,I,one)
            if Pr: break
        print('p',nn,bool(Pr)); show(Pr or [])
        I=[[{w:int(c) for w,c in p.items()} for p in r] for r in I]
        pickle.dump(dict(NN=NN,I=I,P=Pr,Tot=Tot,off=[off(j) for j in range(4)]),open('tot.pkl','wb'))

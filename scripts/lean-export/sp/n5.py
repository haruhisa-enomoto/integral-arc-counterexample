"""the five letters KI as a retract of T6 + T5"""
from tot import *
m_=pickle.load(open('all.pkl','rb')); MD=m_['MD']
N5N=['KI(dInf)','KI(lam3)','KI(lam2)','KI(mu2)','KI(mu0)']; v5=[4,3,2,1,0]; dg5=[-3-m_['MDEG'][n] for n in N5N]; print(dg5)
# signs: letter = sign * unknown, chosen so that the unit pins work
De=[[{} for _ in N5N] for _ in N5N]
for l,n in enumerate(N5N):
    for w,c in MD[n].items():
        if w[-1] in N5N: De[l][N5N.index(w[-1])][tuple(L.ix[x] for x in w[:-1])]=-sgz(dg5[l])*c
N5=(dg5,v5,De); print('N5 d2',dd2(N5)); show(De)
tx=chain(T6,T5,{(1,3):g('kron_1_true')},1,2)
n=13; M5=[[{} for _ in range(n)] for _ in range(n)]
for a in range(8):
    for b in range(8): M5[a][b]=T6[2][a][b]
for a in range(5):
    for b in range(5): M5[8+a][8+b]=T5[2][a][b]
    for b in range(8): M5[8+a][b]={w:int(c) for w,c in tx[a][b].items()}
Tot5=(T6[0]+T5[0],T6[1]+T5[1],M5); print('Tot5',dd2(Tot5))
if __name__=='__main__':
    for s in (1,-1):
        for nn in (1,2,3):
            I=chain(N5,Tot5,{(7,0):{(4,):s}},0,nn)
            if I: break
        print(s,nn,bool(I))
        if I:
            show(I); one=[[({(v_,):1} if a==b else {}) for b in range(5)] for a,v_ in enumerate(v5)]
            for nn in (1,2,3):
                Pr=chain2(Tot5,N5,nn,I,one)
                if Pr: break
            print('p',nn,bool(Pr)); show(Pr or [])
            if Pr: pickle.dump(dict(NN=N5N,I=[[{w:int(c) for w,c in p.items()} for p in r] for r in I],P=Pr),open('tot5.pkl','wb')); break

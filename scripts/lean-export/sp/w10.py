"""effect on rel6* of replacing F by F + D(W), W a homotopy on the non-strict gamma cells"""
import r6atoms; r6atoms.install()
from g15 import *
for l,f in [('rel6_2','r62.pkl')]+[('rel6S_%d'%j,'rel6S_%d.pkl'%j) for j in range(5)]: PA[l]={'h':pickle.load(open(f,'rb'))}
PA['rel6_0']={'h':go('rel6_0')}; PA['rel6_1']={'h':go('rel6_1')}
isG=lambda x:x.startswith('G.')
allG=[a for a in raw if a.startswith('G.g')]
top=lambda g:g in NS or g.startswith('G.g1[2') or g.startswith('G.g0[3')
A={g:{w:c for w,c in raw[g].items() if any(isG(x) for x in w)} for g in allG}
bad=[(g,w) for g in allG if top(g) for w in A[g] if any(isG(x) and not top(x) for x in w)]
print('g cells',len(allG),'strict',sum(map(top,allG)),'strict eq sees free cells:',len(bad),bad[:2])
print('NS not top',[g for g in NS if not (g.startswith('G.g1[2') or g.startswith('G.g0[3'))][:20])
DL=lambda g:'KQ|'+g; WL=lambda g:'KW|'+g
free=[g for g in allG if not top(g)]
for g in free:
    for n,dg in ((DL(g),deg(g)),(WL(g),deg(g)-1)): MV[n]=(lr(g)[0],4); MDEG[n]=dg
def sub(p,f,sg=False):
    q={}
    for w,c in p.items():
        i=next(i for i,x in enumerate(w) if isG(x))
        if top(w[i]): continue
        s=(-1)**(sum(deg(x) for x in w[:i])) if sg else 1
        tl=tuple(x for x in w[i+1:] if x!='@e' and not isE(x)); tl=() if tl==('@h',) else tl[:-1] if tl and tl[-1]=='@h' else tl
        q=add(q,{w[:i]+(f(w[i]),)+tl:c*s})
    return q
for g in free:
    MD[DL(g)]=sub(A[g],DL); MD[WL(g)]=add({(DL(g),):1},sub(A[g],WL,True),-1)
dw.cache_clear(); nf.cache_clear()
print('d2 of W',sum(1 for g in free if dM(dM({(WL(g),):1}))),'of Q',sum(1 for g in free if dM(dM({(DL(g),):1}))))
CO={}; COA={}
for l in ['rel6_%d'%i for i in range(3)]+['rel6S_%d'%i for i in range(5)]:
    T0=rhsP(l,PA)['h']; TG={w:c for w,c in T0.items() if any(isG(x) for x in w)}
    two=[w for w in TG if sum(map(isG,w))>1]
    TG={w:c for w,c in TG.items() if not top(next(x for x in w if isG(x)))}
    ex=sub(TG,DL); co=sub(TG,WL,True); 
    P2={k:dict(v) for k,v in PA.items()}
    for j,q in CO.items(): P2[j]['h']=add(PA[j]['h'],q)
    ch=add(rhsP(l,P2)['h'],T0,-1) if CO and l.startswith('rel6S') else {}
    r=add(dM(co),add(ex,ch),-1)
    COA[l]=co
    if l.startswith('rel6_'): CO[l]=co
    print(l,'G terms',len(TG),'double',len(two),'corr',len(co),'EXACT' if not r else ('rest %d '%len(r)+sh(r,6)[:500]))

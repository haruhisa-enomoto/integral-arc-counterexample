"""the 138-cell test in the conventions of predRelTotal"""
from spy import jl,dj,A,W,padd,DAT,SGZ,info,cells
MPr=jl('MP'); MPd_=jl('MPd'); P=lambda k,a,i:next((dj(p) for x,p in MPr[k*35+a] if x==i),{})
dl=lambda a,i:next((dj(p) for x,p in MPd_[a] if x==i),{})
ng=lambda p:{w:-c for w,c in p.items()}
lab=lambda n:A.ix[n]; xP,yP=lab('kron_0_true'),lab('kron_0_false'); ix0=__import__('spy').C.names
K=lambda n:ix0.index(n)-8
H1,H0,XR,YR=(K(n) for n in ('h1','h0','kron_1_true','kron_1_false'))
pc=lambda p:4+p if p<12 else p-8
def eH(p): return P(H1,2,pc(p)) if p<12 else P(H1,3,pc(p)) if p<24 else ng(P(H0,0,pc(p)))
def rm(p,q):
    a,b=min(p//12,2),min(q//12,2)
    if a==b: return dl(pc(p),pc(q)) if a<2 else ng(dl(pc(p),pc(q)))
    if b==2: return P(YR,pc(p),pc(q)) if a==0 else ng(P(XR,pc(p),pc(q)))
    return {}
def dec(j): return ('0',j,0) if j<2 else ('1',0,0) if j==2 else ('m',(j-3)//37,(j-3)%37) if j<114 else ('t',(j-114)//12,(j-114)%12)
L_=lambda a,p:W.mul({(a,):1},p)
ev={v:A.ix['e%d'%v] for v in range(8)}
base=lambda p:info[cells[pc(p)]][1]
def prD(j,i):
    (s,a,p),(t,b,q)=dec(j),dec(i)
    if s=='0':
        if t=='1': return {((yP if a==0 else xP),):-1}
        if t=='m': return L_(xP,eH(q)) if a==b else L_(yP,eH(q)) if (a,b)==(1,2) else {}
        if t=='t' and a==b: h=P(H1,1,4+q); return h if a==0 else ng(h)
        return {}
    if s=='1': return P(H1,2,4+q) if t=='t' and b==0 else {}
    if s=='m':
        if t=='m': return ng(rm(p,q)) if a==b else {}
        if t=='t':
            o={(ev[base(p)],):1}
            if (a,b) in ((0,0),(1,1)) and 12<=p<24 and p-12==q: return o if a==0 else ng(o)
            if (a,b) in ((1,0),(2,1)) and p==q: return o
        return {}
    return dl(4+p,4+q) if t=='t' and a==b else {}
def deg(j):
    s,a,p=dec(j); d=lambda c:-info[cells[c]][0]
    return 2 if s=='0' else 1 if s=='1' else 1+(d(pc(p)) if p<24 else d(pc(p))+rr) if s=='m' else d(4+p)
rr=-1
def vtx(j):
    s,a,p=dec(j); return 0 if s=='0' else 1 if s=='1' else base(p) if s=='m' else base(p)
if __name__=='__main__':
    import pickle,io,contextlib
    with contextlib.redirect_stdout(io.StringIO()): import sprun
    from sprun import DeG,gn,dgG,vG
    sg=[None]*138; bad=[]
    DL=[[prD(j,i) for i in range(138)] for j in range(138)]
    for s0 in range(138):
        if sg[s0] is None:
            sg[s0]=1; st=[s0]
            while st:
                j=st.pop()
                for i in range(138):
                    for (a,b) in ((j,i),(i,j)):
                        x,y=DL[a][b],DeG[a][b]
                        if bool(x)!=bool(y): bad.append((gn[a],gn[b],W.show(x),W.show(y))); continue
                        if not x: continue
                        e=1 if x==y else -1 if x==ng(y) else 0
                        if not e: bad.append((gn[a],gn[b],W.show(x),W.show(y))); continue
                        if sg[i] is None: sg[i]=sg[j]*e; st.append(i)
                        elif sg[i]*sg[j]!=e: bad.append(('sign',gn[a],gn[b]))
    print('bad',len(bad),bad[:6]); import collections; print(collections.Counter((g[:6],s) for g,s in zip(gn,sg)))
    print([ (gn[j],deg(j),dgG[j]) for j in range(138) if deg(j)-dgG[j]!=deg(0)-dgG[0]][:10], deg(0)-dgG[0], [j for j in range(138) if ev[vtx(j)]!=vG[j]])
    pickle.dump((DL,sg,[deg(j) for j in range(138)]),open('ptest.pkl','wb'))

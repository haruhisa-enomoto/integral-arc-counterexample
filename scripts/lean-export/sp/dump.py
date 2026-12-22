"""all data of S tensor P in one file"""
import io,contextlib
with contextlib.redirect_stdout(io.StringIO()):
    import w8
    from w8 import *
    from w10 import COA,WL,DL,A as GA,free
W9=pickle.load(open('w9.pkl','rb'))
sp=pickle.load(open('spfinal.pkl','rb')); GE=dict(sp['GE'])
PR=lambda n,b:W9[(n,b)]
def strip(p,g): return {w:c for w,c in p.items() if not (g in w)}
def subG(p):
    """replace the cells G.* by explicit values, right factor @e stays"""
    while True:
        h=next((w for w in p if any(x in GE or x in ('G.p1[1]','G.p0[2]') for x in w)),None)
        if h is None: return p
        p=dict(p); c=p.pop(h); i=next(i for i,x in enumerate(h) if x in GE or x in ('G.p1[1]','G.p0[2]')); x=h[i]
        if x in GE:
            tl=tuple(y for y in h[i+1:] if not isE(y)); 
            if tl[:1]==('@e',): tl=tl[1:]
            elif tl[:1]==('t',) : tl=('t',)+tl[2:]
            p=add(p,N({h[:i]+v+tl:e for v,e in GE[x].items()}),c)
        else: p=add(p,N({h[:i]+v+h[i+1:]:e for v,e in (PN['C11'] if x=='G.p1[1]' else PN['C02']).items()}),c)
T1=dM({('G.g1[0,r0a_0]','@e'):1})
def chkGE(g,l):
    z=add(subG(dM(GE[g])),subG(N({w+('@e',):c for w,c in raw[g].items()})),-1); print(g,len(GE[g]),'defect',len(z),sh(z,5)[:300]); return not z
GE['G.p1[0]']=add(PR('Gs.p1[0]','p0'),{('G.p1[0]','@e'):1}); GE['G.p1[0]']=add(GE['G.p1[0]'],{('@p0','Gs.p1[0]'):1},-1)
print(chkGE('G.p1[0]',1))
for k in (0,1):
    r=N({('@p1r','Gs.p0[%d,r]'%k):1,(xP,'@p0','Gs.p0[%d,x]'%k):1,(yP,'@p0','Gs.p0[%d,y]'%k):1})
    s=add(PR('Gs.p0[%d,r]'%k,'p1r'),add(lm({(xP,):1},PR('Gs.p0[%d,x]'%k,'p0')),lm({(yP,):1},PR('Gs.p0[%d,y]'%k,'p0'))))
    g='G.p0[%d]'%k; e=s[(g,'@e')]; print(g,e); s=add(s,{(g,'@e'):e},-1); GE[g]={w:e*c for w,c in add(r,s,-1).items()}
    print(chkGE(g,1))
bad=[g for g in GE if g.startswith('G.g') and add(subG(dM(GE[g])),subG(N({w+('@e',):c for w,c in raw[g].items()})),-1)]
print('bad g',bad, len(GE))
PA=sp['PA']; 
for l,q in COA.items(): PA[l]={'h':add(PA[l]['h'],q)}
pickle.dump(dict(MD={k:v for k,v in MD.items()},MDEG=MDEG,MV=MV,PA=PA,PIM=PIM,GE=GE,PN=PN,raw=dict(raw),D=dict(eng.D),DEG=dict(eng.DEG),GS=pickle.load(open('snorm.pkl','rb')),NS=NS,NS2=NS2),open('../sp/all.pkl','wb'))

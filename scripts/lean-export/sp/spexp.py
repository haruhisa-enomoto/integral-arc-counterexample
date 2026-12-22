"""write the ladder and the rows of S tensor P for Lean; run ptest.py before"""
import pickle,json
import io,contextlib
import spy
DL,sg,dgL=pickle.load(open('ptest.pkl','rb'))
src=open('sprun.py').read().split('\ndgG=')[0]
src=src.replace("retract('tot.pkl'","TM[0:5]=TM[0:5]\nretract('tot.pkl'")
exec(compile(src,'sprun','exec'))
RN={1:0,2:1,3:2,4:3}   # numbers of the tests in Lean
TM[3]=(dgL,[A.l[A.ix[vn(g)]] for g in gn],DL)
X=[]
for p,g in enumerate(gn):
    v=enW({(g,'@e'):1}); padd(v,enW(DAT['GE'][g]),-1); X.append({w:c*sg[p] for w,c in v.items()})
k=step('col',3,DAT['DEG'][gn[0]]+dgL[0],W.nA+C.ix['e4'],X,['KW|'+g for g in gn])
for i,g in enumerate(gn): KS['KW|'+g]={(k+i,):SGZ(dgL[i])*sg[i]}
# Lean keeps the vertex letter of an identity entry in the differential of a new letter
RAW={}
for j in range(138):
    new={}
    for w,c in X[j].items(): padd(new,{w:c})
    for i in range(138): padd(new,{w+(k+i,):c for w,c in DL[j][i].items()},-1)
    RAW[k+j]={w:c*SGZ(dgL[j]) for w,c in new.items()}
for s in W.steps:
    if 't' in s: s['t']=RN[s['t']]
pickle.dump((W,KS,TH,RC,DF,COST,TM,gn,gs),open('lad.pkl','wb'))
src=open('splab.py').read(); exec(compile(src,'splab','exec'))
OUT='./'
json.dump(dict(n0=W.n0,names=[x.replace('@','cell') if x[0]=='@' else x for x in W.names],deg=W.deg,l=W.l,r=W.r,D=[js(p) for p in [RAW.get(a,q) for a,q in enumerate(W.D)]],steps=W.steps),open(OUT+'spLadder.json','w'),separators=(',',':'))
row=lambda r:[[i,js(p)] for i,p in sorted(r.items()) if p]
lix={l:i for i,l in enumerate(labs)}
us=[[lix[nm],scells.index(c),u] for t,nm,c,u in out]
json.dump(dict(F=[row(F[l]) for l in labs],pi=[row(PI[v]) for v in range(8)],us=us,labs=labs),open(OUT+'spLab.json','w'),separators=(',',':'))
print('steps',len(W.steps),'letters',len(W.names),'n0',W.n0,'nA',W.nA,'us',us)
print('tests used',[s.get('t','v') for s in W.steps])
for v in range(8): print(v,[(i,scells[i],js(p)) for i,p in PI[v].items()])

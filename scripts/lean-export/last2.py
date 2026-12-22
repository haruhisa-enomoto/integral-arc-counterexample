from lab import *
KL=pickle.load(open('ka_last.pkl','rb')); pr=KL['prim']
def try_(pr):
    p=enW(pr); z=padd(W.d(p),enW(MD[T0]),-1); ok,u,t,zz=expandz(z,cap=3*10**6)
    return p,z,ok,u,t,zz
if __name__=='__main__':
    miss_=sorted({a for w in pr for a in w if a[0]!='@' and a not in KS and a not in TH and a not in phs and a not in LT and not (a in C.ix or vn(a) in C.ix or un(a) in A.ix)}); print('missing names',miss_)
    q={w:c for w,c in pr.items() if 'U.zeta' not in w}
    if not miss_ or miss_==['U.zeta']:
        p,z,ok,u,t,zz=try_(q); print(len(p),len(z),ok,t,len(zz)); print(W.show(zz,20))

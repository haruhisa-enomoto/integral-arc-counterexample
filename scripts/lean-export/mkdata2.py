import sys; sys.path.insert(0,'.')
from psy import *
PI=jl('PredIdx'); j=lambda l:', '.join(map(str,l))
p='PSLab.lean'; s=open(p).read()
s=s.replace('BASE',j([C.ix['e%d'%pidx[a]['base']] for a in PI])).replace('VERT',j([pidx[a]['vert'] for a in PI])).replace('DEG',j([pidx[a]['deg'] for a in PI]))
open(p,'w').write(s); L0=json.load(open(P+'L.json')); print(L0['names'].index('g')-8,L0['names'].index('t')-8)

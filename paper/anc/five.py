"""Five-state counterexample. Enumerate positive rows and test marginal products.
All sizes fixed. Largest table 15625 rows times 52 one-byte attributes.
The output histogram gives exact coefficients in the basis 1, sqrt(5).
"""
from itertools import product, permutations
from collections import defaultdict, Counter
from math import prod
from operator import itemgetter
from fractions import Fraction

def mul(x,y):
    a,b=x
    c,d=y
    return (a*c+5*b*d,a*d+b*c)
def plus(x,y):
    return (x[0]+y[0],x[1]+y[1])
def check_table(columns,rows,atoms,target):
    assert len(rows)<=15625 and len(columns)<=60
    assert len(set(columns))==len(columns)
    inds={c:i for i,c in enumerate(columns)}
    # Each listed element in rows is (tuple of labels as bytes, numerator in Z[sqrt(5)]).
    assert len({r for r,w in rows})==len(rows)
    assert all(len(r)==len(columns) and w[0]>0 and w[0]**2>5*w[1]**2 for r,w in rows)
    def proj(cols):
        ix=[inds[k] for k in cols]
        d=defaultdict(lambda:(0,0))
        pick=itemgetter(*ix) if ix else None
        for r,w in rows:
            v=pick(r) if pick else ()
            d[v]=plus(d[v],w)
        if len(ix)==1: return {(v,):w for v,w in d.items()}
        return dict(d)
    def holds(atom):
        a,b,c=atom
        assert len(a+b+c)==len(set(a+b+c))
        # All three conditional tables are built directly. Check rectangles including missing cells.
        ac,bc,abc,mc=proj(c+a),proj(c+b),proj(c+a+b),proj(c)
        l=len(c)
        by=defaultdict(list)
        for z,v in bc.items(): by[z[:l]].append((z[l:],v))
        for z,w in ac.items():
            for bval,val in by[z[:l]]:
                if mul(w,val)!=mul(mc[z[:l]],abc.get(z+bval,(0,0))):return False
        return True
    for atom in atoms: assert holds(atom),atom
    assert not holds(target)
    return proj

def compile_ci(symbols,pairs,determinations):
    cols=tuple(s+i for s in symbols for i in '01')
    atoms=[]
    for s in symbols:
        rest=tuple(t for t in cols if t[:-1]!=s)
        for i in (0,1): atoms.append(((s+str(i),),rest,(s+str(1-i),)))
    for a,b in pairs: atoms.append((tuple(t+'0' for t in a),tuple(t+'0' for t in b),()))
    for x,y,z in determinations: atoms.append(((z+'0',),(z+'1',),(x+'0',y+'0')))
    return cols,atoms
def rational():
    letters=[]; pairs=[]; determinations=[]
    for i in ('a','b'):
        X,Y,Z,R,Q=(i+j for j in 'xyzrq')
        D=['']+[i+'d'+str(j) for j in range(1,5)]
        S=['']+[i+'s'+str(j) for j in range(1,5)]
        letters.extend([X,Y,Z,R,Q]+D[1:]+S[1:])
        pairs.extend([((X,),(Y,)),((X,Y),(Z,))])
        lat=[(X,Y,D[1]),(Y,Z,Q),(X,Z,R),(D[1],Z,S[1]),(X,Q,S[1]),(R,Y,S[1])]
        for j in range(2,5):
            lat.extend([(D[j-1],Q,S[j]),(X,Y,D[j])])
            determinations.extend([(S[j-1],Y,S[j]),(S[j],Z,D[j])])
        determinations.append((D[4],Q,R))
        for t in lat:
            for j in range(3):
                x,y,z=t[j:]+t[:j]
                determinations.append((x,y,z))
                pairs.append(((x,),(y,)))
    pairs.extend([(('ax','bx'),('ay','by')),(('ad1',),('bd1',))])
    cols,prem=compile_ci(letters,pairs,determinations)
    def block(x,y,z):
        return [x,y,z,(x+z)%5,(y+z)%5]+[(x+j*y)%5 for j in range(1,5)]+[(x+j*y+z)%5 for j in range(1,5)]
    def weight(j):return [(12,0),(7,1),(7,-1),(7,-1),(7,1)][j%5]
    rows=[]
    assert 5**6*len(cols)<1_000_000
    for x,y,z,u,v,w in product(range(5),repeat=6):
        numer=mul(weight(x-u),weight(2*(y-v)))
        rows.append((bytes(k for a in block(x,y,z)+block(u,v,w) for k in (a,a)),numer))
    proj=check_table(cols,rows,prem,(('ad20',),('bd20',),()))
    assert proj(())[()]==(1000000,0)
    assert set(proj(('ad10','bd10')).values())=={(40000,0)}
    md=proj(('ad20','bd20'))
    assert all(md[t,t]==(45000,0) for t in range(5))
    print('p=5',len(cols),'attributes',len(rows),'rows',len(prem),'premises (with repeats), all pass. Target fails.')
    print('D2 numerator histogram / 1000000',sorted(Counter(md.values()).items()))

if __name__ == '__main__':
    rational()

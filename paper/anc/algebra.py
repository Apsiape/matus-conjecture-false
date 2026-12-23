"""Algebraic cross-checks. No joint probability tables. Linear maps,
cyclotomic convolution, permutation sets and tropical slice matching."""
from itertools import product,permutations,combinations
from collections import Counter
from fractions import Fraction

def rank(m,p):
    a=[list(v) for v in m]
    j=0
    for i in range(len(a[0])):
        t=next((k for k in range(j,len(a)) if a[k][i]%p),None)
        if t is None:continue
        a[t],a[j]=a[j],a[t]
        u=pow(a[j][i],-1,p)
        for k in range(j+1,len(a)):
            scale=a[k][i]*u%p
            a[k]=[(x-scale*y)%p for x,y in zip(a[k],a[j])]
        j+=1
    return j

def cube(p):
    # Coordinates are coefficients of x,y,z. Full-rank pairs are uniform.
    x,y,z=(1,0,0),(0,1,0),(0,0,1)
    q,r=(0,1,1),(1,0,1)
    d=lambda j:(1,j,0)
    s=lambda j:(1,j,1)
    lat=[(x,y,d(1)),(y,z,q),(x,z,r),(x,q,s(1)),(y,r,s(1)),(z,d(1),s(1))]
    assert rank([x,y,z],p)==3
    for j in range(2,p):
        lat.extend([(x,y,d(j)),(d(j-1),q,s(j))])
        assert rank([s(j-1),y,s(j)],p)==rank([s(j-1),y],p)==2
        assert rank([z,s(j),d(j)],p)==rank([z,s(j)],p)==2
    assert rank([d(p-1),q,r],p)==rank([d(p-1),q],p)==2
    for t in lat:
        assert rank(t,p)==2 and all(rank(pair,p)==2 for pair in combinations(t,2))
    # Work in Q[t]/(1+t+...+t^(p-1)). 4*p times the law of the coordinate difference.
    def dist(k,a):
        v=Counter({0:4}); v[(k*a)%p]+=1; v[(-k*a)%p]+=1
        return v
    def conv(j,u):
        v=Counter()
        for b in range(p):
            for i,m in dist(1,u-j*b).items():
                for k,n in dist(2,b).items():
                    v[(i+k)%p]+=m*n
        # Divide by (4*p)^2, then by p for one output cell.
        return tuple(Fraction(v[i]-v[p-1],16*p**3) for i in range(p-1))
    exceptional=[]
    for j in range(1,p):
        cells=[conv(j,u) for u in range(p)]
        if len(set(cells))>1:
            exceptional.append(j)
            assert cells[0]==(Fraction(9,8*p*p),)+(0,)*(p-2)
        else:
            assert cells[0]==(Fraction(1,p*p),)+(0,)*(p-2)
        if p==5 and j==2:
            # Coordinates of sqrt(5) in the basis 1,t,t^2,t^3 are -1,0,-2,-2.
            assert all(a[1]==0 and a[2]==a[3] for a in cells)
            h=Counter((int(1000000*(a[0]-a[2]/2)),int(-500000*a[2])) for a in cells for _ in range(p))
            assert h==Counter({(45000,0):5,(38750,1250):10,(38750,-1250):10})
            print('cyclotomic p=5 numerator histogram / 1000000',sorted(h.items()))
    assert exceptional==[2,p-2]
    print('p',p,'Latin triples per copy',len(lat),'exceptional nonzero multipliers',exceptional)
def affine(n):
    # Rows of binary block maps rather than observations.
    basis=[[int(i==j) for j in range(3*n)] for i in range(3*n)]
    x,y,z=[basis[i*n:(i+1)*n] for i in range(3)]
    def minus(a,b):return [[(u-v)%2 for u,v in zip(c,d)] for c,d in zip(a,b)]
    perms=list(permutations(range(n)))
    def form(a,b,s):return minus(b,[a[s.index(i)] for i in range(n)])
    for s in perms:
        for a,b in ((x,y),(y,z),(x,z)):
            f=form(a,b,s)
            assert rank(a+b+f,2)==2*n
            assert all(rank(u+v,2)==2*n for u,v in combinations((a,b,f),2))
        for t in perms:
            u=tuple(t[i] for i in s)
            pair=form(x,y,s)+form(y,z,t)
            assert rank(pair,2)==rank(pair+form(x,z,u),2)==2*n
    e,w=perms[0],perms[-1]
    bit=form(x,y,w)[:1]
    assert rank(form(x,y,e)+bit,2)==n+1 and rank(form(x,y,w)+bit,2)==n
    print('binary map rank checks, Sym',n,'products',len(perms)**2)
    # Normalizer reconstruction via the actual subsets of the permutation group.
    def perm(s,h):
        return tuple(h^sum(((v>>i)&1)<<s[i] for i in range(n)) for v in range(2**n))
    def compose(g,f):return tuple(g[i] for i in f)
    sets={s:{perm(s,h) for h in range(2**n)} for s in perms}
    assert len(set().union(*sets.values()))==len(perms)*2**n
    for s,t in product(perms,repeat=2):
        assert {compose(a,b) for a in sets[s] for b in sets[t]}==sets[compose(s,t)]
    print('normalizer cosets checked:',len(sets),'each size',2**n)
def tropical():
    # Exponent coordinate 0=unit, 1=h, 2=d, 9=infinity. Match allowed B-slices.
    def tensor(u,v):return 9 if max(u,v)==9 else min(2,u+v)
    def outer(u,v):return tuple(tensor(x,y) for x in u for y in v)
    def scale(c,u):return tuple(tensor(c,z) for z in u)
    for vals,expected in [((0,9),(45,0)),((0,1,2,9),(2093,84)),((0,1,2),(641,60))]:
        slices=[]
        for w in product(vals,repeat=4):
            rows=tuple(map(min,(w[:2],w[2:])))
            cols=tuple(map(min,w[:2],w[2:]))
            if outer(rows,cols)==scale(min(w),w):
                slices.append((w,rows,cols))
        yes=no=0
        for (l,u,s),(r,v,t) in product(slices,repeat=2):
            marg=tuple(map(min,u,v));total=min(marg)
            if total==9:continue
            if scale(min(l),marg)!=scale(total,u) or scale(min(r),marg)!=scale(total,v):continue
            yes+=1
            if outer(marg,s)!=scale(total,l) or outer(marg,t)!=scale(total,r):no+=1
        assert (yes,no)==expected
        print('tropical slices',len(slices),'matching pairs',yes,'violations',no)
    w=(1,2,2,1)
    assert scale(1,w)==outer((1,1),(1,1)) and scale(0,w)!=outer((0,0),(1,1))
if __name__=='__main__':
    for p in (5,7,11,13,17,19):cube(p)
    for n in (2,3):affine(n)
    tropical()

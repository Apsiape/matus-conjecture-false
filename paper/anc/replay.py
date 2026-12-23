"""Finite instance of the two-path construction, in two representations.
Run with python -I -B replay.py. No external libraries or file inputs.
The input is the circle triangulated as the boundary of a triangle.
The generator goes once around its barycentric six-cycle. Quotient C2.
"""
from fractions import Fraction
from itertools import combinations, product
from functools import lru_cache

M = 6
D = 2**27                 # t = 1/D
Q = 4                     # group elements times two signs
STATES = range(Q)
CELLS = tuple(product(STATES,repeat=2))
LAYER = 2*6*3
NV = LAYER*(M+1)
# No joint array. At most 36 sites/layer * 7 layers, degree 27.
# Include fresh variables and probes conservatively. Budget pair dictionaries
# at 4 kiB per unordered pair, triple index sets at 512 B per triple,
# and 80 MB of small containers/interpreter allowance.
n_bound = NV+2*M+7
m_bound = NV*27*26//2+10*M+32
bytes_bound = 4096*n_bound*(n_bound-1)//2+512*m_bound+80_000_000
assert bytes_bound < 900_000_000
print('allocation guard:', n_bound, 'variables,',m_bound,'triples,',bytes_bound,'bytes')

def vertex(layer,side,face,copy):
    return layer*36+side*18+face*3+copy

def face(i):
    return i//3%6

def layer(i):
    return i//36

def paths():
    a=[vertex(0,0,0,0)]
    b=a.copy()
    for step in range(1,M+1):
        a.append(vertex(step-1,1,0,0))
        b.append(vertex(step-1,1,(step if step%2 else step-1),1))
        a.append(vertex(step,0,0,0))
        b.append(vertex(step,0,step%6,int(step<M)))
    assert len(set(a+b)) == 4*M
    return a,b

# Method I. On the two difference vectors represent each partial permutation
# by the image of each basis index, with -1 for a zero column.
ID=(0,1)
SW=(1,0)
ZERO=(-1,-1)
X=(-1,0)
Y=(0,-1)
def compose(a,b):
    return tuple(a[z] if z>=0 else -1 for z in b)

def adj(a):
    return tuple(a.index(z) if z in a else -1 for z in range(2))

def edge(i,j):
    return i//18%2!=j//18%2 and abs(layer(i)-layer(j))<=1 and (face(i)-face(j))%6 in (0,1,5)

def folded(i,j):
    # Parallel transport around the shorter arc of the six-cycle.
    delta=(face(j)-face(i)+2)%6-2
    assert abs(delta)<=2
    return (SW if (face(i)+delta)//6 else ID)

def symbolic(moving):
    a,b=paths()
    v=a[-1]
    pair={}
    for i in range(NV):
        for j in range(i+1,NV):
            if edge(i,j):
                pair[i,j]=(1,folded(i,j))
            elif i//18%2==j//18%2 and abs(layer(i)-layer(j))<=2 and (face(i)-face(j))%6!=3:
                pair[i,j]=(2,folded(i,j))
    # Check all possible middles, independently of the enumerator below.
    count=0
    for j in range(NV):
        for i,k in combinations([v for v in range(NV) if edge(v,j)],2):
            assert pair[i,k]==(2,compose(folded(i,j),folded(j,k)))
            count+=1
    assert count==36*(2*153+5*351)
    L=NV+(2*M if moving else 0)
    R,Z=L+1,L+2
    pair[NV,a[0]]=(1,X)
    for path,cap in [(a,2*M),(b,2*M-1)]:
        value=X
        for h in range(1,2*M+1):
            idx=NV+h if moving else NV
            if moving:
                pair[idx,idx-1]=(1,ID)
                pair[idx,path[h-1]]=(2*h,value)
            if h<=cap:
                assert edge(path[h-1],path[h])
                value=compose(value,folded(path[h-1],path[h]))
                pair[idx,path[h]]=(h+1+(h if moving else 0),value)
    pair[v,R]=(1,Y)
    pair[R,Z]=(1,Y)
    pair[b[-2],R]=(2,compose(folded(b[-2],v),Y))
    pair[b[-2],Z]=(3,compose(pair[b[-2],R][1],Y))
    assert compose(pair[L,v][1],Y)==ZERO
    # Count the target power directly, including all transfers.
    target_degree=2*M+3+(2*M if moving else 0)
    assert compose(pair[L,b[-2]][1],pair[b[-2],Z][1])==Y
    pair[L,Z]=(target_degree,Y)
    return {(i,j) if i<j else (j,i):(d,p if i<j else adj(p)) for (i,j),(d,p) in pair.items()}

# Method II. Raw conditional density tables in value coordinates.
# An entry (e,N) denotes density 1+N/D**e. These are NOT the 2x2
# difference matrices of method I. All computations are integer.
def transpose(table):
    return tuple(table[4*y+x] for x,y in CELLS)

def actual(cross=False,select=None):
    def val(x,y):
        i,j=x//2,y//2
        ok=((i,j)==select) if select is not None else (i==(j^int(cross)))
        return (2 if x%2==y%2 else -2) if ok else 0
    return 1,tuple(val(x,y) for x,y in CELLS)

blank=(0,)*16

@lru_cache(maxsize=2048)
def contract(left,right):
    m,a=left
    n,b=right
    # Construct the conditional product table on 64 cells, then marginalize.
    u,v=D**m,D**n
    raw=[(u+a[4*x+y])*(v+b[4*y+z]) for x,y,z in product(STATES,repeat=3)]
    assert min(raw)>0
    out=[]
    for x,z in CELLS:
        total=sum(raw[16*x+4*y+z] for y in STATES)
        assert total%Q==0
        out.append(total//Q-u*v)
    # Check that the residual interaction vanishes on all proper subsets.
    g=[raw[16*x+4*y+z]-u*v-v*a[4*x+y]-u*b[4*y+z]-out[4*x+z]
       for x,y,z in product(STATES,repeat=3)]
    for i,j in CELLS:
        assert sum(g[16*x+4*i+j] for x in STATES)==0
        assert sum(g[16*i+4*y+j] for y in STATES)==0
        assert sum(g[16*i+4*j+z] for z in STATES)==0
        # Each middle slice is rank one, pivot (0,0).
        for y in STATES:
            assert raw[16*i+4*y+j]*raw[4*y]==raw[16*i+4*y]*raw[4*y+j]
    assert max(map(abs,g))*D <= 2*Q*u*v
    return m+n,tuple(out)

def tables(moving):
    pairs={}
    touched=set()
    def put(i,j,data):
        e,k=data
        assert i!=j and e>=1 and max(map(abs,k))*D<=Q*D**e
        for x in STATES:
            assert sum(k[4*x+y] for y in STATES)==sum(k[4*y+x] for y in STATES)==0
        if i>j:
            i,j=j,i
            k=transpose(k)
        if k==blank:
            assert (i,j) not in pairs
            return
        assert pairs.setdefault((i,j),(e,k))==(e,k)
    def get(i,j):
        if i<j: return pairs.get((i,j),(1,blank))
        e,k=get(j,i)
        return e,transpose(k)
    def statement(i,j,k):
        assert len({i,j,k})==3
        key=tuple(sorted((i,j,k)))
        assert key not in touched
        touched.add(key)
        put(i,k,contract(get(i,j),get(j,k)))
    # Neighbors by explicit simplicial incidence, using a different traversal.
    incidence=[(0,1,5),(1,0,2),(2,1,3),(3,2,4),(4,3,5),(5,4,0)]
    adjsets=[set() for _ in range(NV)]
    for l,t,c in product(range(M+1),range(6),range(3)):
        i=vertex(l,0,t,c)
        for h,r,d in product(range(max(0,l-1),min(M,l+1)+1),incidence[t],range(3)):
            j=vertex(h,1,r,d)
            put(i,j,actual(cross={t,r}=={5,0}))
            adjsets[i].add(j)
            adjsets[j].add(i)
    for j,neighbors in enumerate(adjsets):
        for i,k in combinations(neighbors,2): statement(i,j,k)
    graph_count=len(touched)
    a,b=paths()
    left=NV
    put(left,a[0],actual(select=(0,1)))
    for h in range(1,2*M+1):
        if moving:
            put(left+1,left,actual())
            for old in {a[h-1],b[h-1]}: statement(left+1,left,old)
            left+=1
        statement(left,a[h-1],a[h])
        if h<2*M: statement(left,b[h-1],b[h])
    r,z=left+1,left+2
    put(a[-1],r,actual(select=(0,0)))
    put(r,z,actual(select=(0,0)))
    statement(left,a[-1],r)
    assert get(left,r)[1]==blank
    statement(b[-2],b[-1],r)
    statement(b[-2],r,z)
    statement(left,b[-2],z)
    total=z+1
    if moving: # the conditional-only extension with fresh D, E and J
        d,e,j=z+1,z+2,z+3
        statement(left,d,r)
        statement(left,e,d)
        statement(left,r,e)
        statement(left,z,j)
        total=j+1
        # J is independent. Each target slice has the nonproduct L,Z table.
        assert get(left,j)[1]==get(z,j)[1]==blank
    e,k=get(left,z)
    den=D**e
    # A concrete nonzero minor of the L,Z marginal or the J slices.
    minor=(den+k[0])*(den+k[5])-(den+k[1])*(den+k[4])
    assert minor==8*den
    assert total<=n_bound and len(touched)<=m_bound
    error=Fraction((total*(total-1)//2+2*len(touched))*Q,D)
    assert error<Fraction(1,100)
    print('moving',moving,'variables',total,'graph triples',graph_count,
          'conditional premises',len(touched),'density error <=',error,
          'target density minor 8/D**',e)
    return pairs

for moving in (False,True):
    one=symbolic(moving)
    two=tables(moving)
    assert one.keys()==two.keys()
    for pair,(e,p) in one.items():
        assert two[pair]==(e,tuple((2 if x%2==y%2 else -2) if p[y//2]==x//2 else 0
                                    for x,y in CELLS))
    print('all',len(one),'nonzero pair kernels match; distinct raw contractions',contract.cache_info().currsize)
    del one,two

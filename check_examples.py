"""Arithmetic spot checks for the manuscript. Run with Python 3, without -O."""
from fractions import Fraction as F

def check(a,c,d,u,e):
    assert min(*a,*c,d)>=0
    x,y=map(sum,(a,c))
    b=tuple(map(min,a,c))
    L=sum(abs(i-j) for i,j in zip(a,c))
    assert u==sum(b)==F(x+y-L,2)
    assert e==min(x,y)-u==F(L-abs(x-y),2)
    if x==y: assert u==x-abs(a[0]-c[0])
    if u<d: return None
    q=min(b[0],d),max(d-b[0],0)
    assert sum(q)==d and all(0<=i<=j for i,j in zip(q,b))
    return q

assert check((8,2),(3,7),6,5,5) is None
assert check((8,2),(7,3),6,9,1)==(6,0)
assert check((8,2),(4,7),6,6,4)==(4,2)
assert check((8,2),(3,8),6,5,5) is None
assert check((0,0),(0,0),0,0,0)==(0,0)
for d in (0,2,5,8,10):
    poly=[(0,0),(10-d,0),(10,d),(10,10),(d,10),(0,10-d)]
    twice=sum(x*v-y*u for (x,y),(u,v) in zip(poly,poly[1:]+poly[:1]))
    assert F(abs(twice),200)==1-F(d,10)**2
for t in range(11):
    assert min(8,3+t)-3==min(t,5)
    if t<=3: assert 2-min(2,3-t)==max(t-1,0)
for rises,expected,u,e,slack,q in [
    ((9,1,17),(9,11,-7),10,0,3,(3,4)),
    ((1,9,17),(17,3,-7),6,4,-1,None)]:
    h=[F(i,10) for i in rises]
    p=[10*i for i in h]
    m=tuple(2*(5+(30-i)*F(1,2))-D for i,D in zip(p,(22,28,30)))
    assert sum(h)/3==F(9,10) and all(0<=i<=30 for i in p)
    assert m==expected and sum(m)==13 and u+m[2]==slack
    assert check(m[:2],(3,7),-m[2],u,e)==q
print("PASS. Paired bounds, zero boundary, finite changes, polygon areas and both head cases.")

# Separate regression check of Corollary 1, including positive source margins.
from itertools import product
n=0
for a,b,c,f in product(range(5),repeat=4):
    A,B=a+b,c+f
    P,U=min(A,B),min(a,c)+min(b,f)
    L=abs(a-c)+abs(b-f)
    # Direct feasibility enumeration uses no summed minimum.
    reachable={x+y for x,y in product(range(5),repeat=2) if x<=a and x<=c and y<=b and y<=f}
    assert A-U==P-U+max(0,A-B)==F(L+A-B,2)
    for m in range(-9,3):
        d=max(0,-m)
        hidden=(A+m>=0 and d not in reachable)
        assert hidden==(U<d<=A)
        assert int(hidden)==int(U<d<=P)+int(P<d<=A)
        assert (d<=P and d not in reachable)==(U<d<=P)
        n+=1
print(f"PASS. Corollary 1 checked on {n:,} integer inputs by direct allocation search.")

# Outside the hypotheses, the first receiver has a deficit.
m,a,c=-2,(-1,4),(2,4)
assert m+sum(a)==1 and sum(map(min,a,c))==3>=max(0,-m)==2
assert min(a[0],c[0])<0
print("PASS. The signed shortcut accepts an empty receiver interval outside the hypotheses.")

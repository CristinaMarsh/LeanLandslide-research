"""Independent exact checks of the conditional scalar statements in two Lean files."""
from fractions import Fraction as F
from collections import Counter
from itertools import product

if not __debug__:
    raise RuntimeError("Run with Python assertions enabled")

def usable(a,c):
    return sum(map(min,a,c))

def split(a,c,d=7):
    # Interval for the first share after eliminating the second.
    return max(0,d-min(a[1],c[1]))<=min(d,a[0],c[0])

def caps(l,n,h,friction=(F(1,4),F(1,2))):
    out=[]
    for delta,mu in zip(h,friction):
        foot=l*17+(1-l)*delta
        top=foot-8
        if top<0 or n<=foot:
            return None
        out.append(mu*((n-foot)+(n-top))/2)
    return tuple(out)

A,B=(9,11),(17,3)
HA,HB=(9,1),(1,9)
def run():
    counts=Counter()
    for i in range(65):
        l=F(i,64)
        edge,a,b,c,t=9+8*l,(27+40*l)/3,13+16*l,21+8*l,(35+32*l)/3
        grid={F(j,4) for j in range(141)}
        grid.update(x+F(k,1000) for x in (edge,a,b,c,t) for k in (-1,0,1))
        for n in grid:
            x,y=caps(l,n,HA),caps(l,n,HB)
            assert (x is not None and y is not None)==(l>=F(7,16) and n>edge)
            if x is None or y is None:
                counts["excluded"]+=1
                continue
            actual=split(A,x),split(B,x),split(B,y),split(A,y)
            assert actual==(n>=a,n>=c,n>=b,n>=t)
            assert (actual[0] and not actual[1] and actual[2])==(b<=n<c)
            assert c-b==8*(1-l) and t-a==8*(1-l)/3
            counts["inside"]+=1
            counts["window"]+=int(b<=n<c)
    print("Pressure grid",dict(counts))
    for i in range(1301,3501):
        n=F(i,100)
        x,y=[caps(F(1,2),n,h,(F(1,2),F(1,2))) for h in (HA,HB)]
        assert (split(B,x),split(B,y))==(n>=17,n>=14)
    for i in range(2001):
        c=(F(i,100),)*2
        assert (split(A,c) and not split(B,c))==(350<=i<400)
    print("Equal-friction checks 2200. Equal-cap checks 2001.")
    x,y=[caps(F(1,2),23,h) for h in (HA,HB)]
    assert [usable(r,z) for r,z in [(A,x),(B,x),(B,y),(A,y)]]==[F(i,2) for i in (25,13,15,23)]
    x,y=[caps(F(1,2),16,h) for h in (HA,HB)]
    assert [usable(r,z) for r,z in [((6,14),x),((14,6),x),((14,6),y)]]==[F(i,4) for i in (29,29,25)]
    print("Both attribution orders and equal-demand counterexample passed.")
    k=0
    for d in range(1,10):
        for r in range(0,d+2):
            if 2*r>d:
                v=min(r,d)
                p,q,x,y=F(d-v,d),F(1,2),d,2*v
                assert split((d,r),(p*x,q*y),d) and not split((d,r),(p*y,q*x),d)
                continue
            for i,j,x,y in product(range(9),range(9),range(1,7),range(1,8)):
                if x>y: continue
                p,q=F(i,8),F(j,8)
                assert not split((d,r),(p*x,q*y),d) or split((d,r),(p*y,q*x),d)
                k+=1
    print("Swap preservation grid",k)
    for i in range(-7000,7001):
        w=F(i,1000)
        d=7+w/2
        needed=max(0,d-3)
        direct=(0<26-w and 0<58+w and 0<=needed<=11+w/2 and needed**2+w**2<=49)
        assert direct==(5*w*w+16*w<=132)
        if i in (-6982,-6981,3781,3782):
            assert direct==(i in (-6981,3781))
    print("Signed A shear checks 14001.")
    k=0
    for i,j in product(range(-35,36),range(-60,61)):
        w1,w2=F(i,10),F(j,10)
        d=7+(w1+w2)/2
        # Even allowing receiver 2 its entire reserve, path 1 cannot cover the rest.
        need=d-(3+w2/2)
        assert 0<26-w1-w2 and 0<58+w1 and 0<42+w2
        assert need>0 and need**2+w1**2>F(49,4)
        k+=1
    print("Signed B shear pairs",k)
    print("PASS. Grid counts are deterministic checks only.")

if __name__=="__main__":
    run()

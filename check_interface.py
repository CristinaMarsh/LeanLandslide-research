"""Constructed exact checks. Run with an ordinary Python 3 interpreter."""
from fractions import Fraction as F
from itertools import product
from math import sqrt
# Lower and upper ends of closed receiver intervals, checked against
# the original affine balance with a fixed prescribed support projection.
cases=0
for a,k,b,t in product(range(7),[F(j,4) for j in range(-4,4)],range(7),range(-6,7)):
    if abs(t)>b or t>a+k*t: continue
    for m in range(-9,5):
        q=max(0,-m-t)
        assert (t+q<=a+k*(t+q) and t+q<=b)==(m+min(a/(1-k),b)>=0)
        cases+=1
print('Affine receiver checks',cases)
assert 13-5==8 and 8<10 and 10**2+5**2<13**2==12**2+5**2
# Rational end widths, including the tangent case.
n=0
for w in range(18):
    widths=[]
    for T in range(max(w,1),50):
        f=int(sqrt(T*T-w*w))
        if f*f+w*w==T*T: widths.append((T,f))
    for (u,x),(v,y) in product(widths,repeat=2):
        if u<=v: continue
        assert F(x-y,u-v)-1==F(w*w,x+y)*(F(1,u+x)+F(1,v+y))
        n+=1
print('Exact finite gap identities',n)
for u,v,w in [(13,12.5,12),(13,12,5),(13,12,3),(13,12.5,5)]:
    x,y=sqrt(u*u-w*w),sqrt(v*v-w*w)
    print((u,v,w),'finite excess %.5f%%, initial marginal excess %.5f%%'%(100*((x-y)/(u-v)-1),100*(u/x-1)))

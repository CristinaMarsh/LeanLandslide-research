from fractions import Fraction as F
a,c=(17,3),(3,7)
U,P,A=sum(map(min,a,c)),min(sum(a),sum(c)),sum(a)
assert (U,P,A)==(6,10,20) and U<7<=P
assert [U<d<=A for d in (6,7,10,20,21)]==[False,True,True,True,False]
T,w,tau,q=13,5,0,10
assert T-abs(w)<q<12 and (tau+q)**2+w**2<T**2==12**2+w**2
m,a,b,k,g=-F(7,2),4,6,-F(1,4),F(5,4)
limit=min(a/(1-k),b)
assert limit==F(16,5) and m+limit==-F(3,10) and m+g*limit==F(1,2)
assert -m/g==F(14,5)<=limit
print("PASS. Figure 3 endpoints, Figure 6 projection and the hand example in S1.")

for a,q,shortfall in [((9,11),(3,4),0),((17,3),None,1)]:
    b=tuple(map(min,a,(3,7)))
    d=7
    assert sum(a)-d==13 and max(0,d-sum(b))==shortfall
    assert (q is not None)==(d<=sum(b))
    if q: assert sum(q)==d and all(0<=u<=v for u,v in zip(q,b))
assert sum((3,3))==6
print("PASS. Figure 2 decisions and case A witness.")

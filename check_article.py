from fractions import Fraction as F
def U(a,c):return sum(map(min,a,c))
a,b=(9,11),(17,3)
for x,y,u,v in [((3,7),(3,7),10,6),((F(9,4),F(13,2)),(F(13,4),F(9,2)),F(35,4),F(25,4)),((3,7),(F(7,2),6),10,F(13,2))]:
    assert (U(a,x),U(b,y))==(u,v)
    print(f"Usable reserve (kN) A {u}, B {v}, B shortfall {7-v}")
for c in [F(349,100),F(7,2),F(399,100),4]:
    assert (U(a,[c,c])>=7>U(b,[c,c]))==(F(7,2)<=c<4)
x,y=(F(7,2),9),(F(9,2),7)
assert (U(a,y)-U(a,x),U(b,y)-U(b,x))==(-1,1)
assert 30*2/F(4,5)*F(3,5)==45
assert F(1,4)*F(3,2)+F(1,2)==F(7,8)
print('Equal caps, signs of both exchanges, gravity and the positive-multiplier example passed.')

# Article Table 1 and Supplement S9. Signed moments use opposite arms.
def admissible(pair,b=(3,7),d=7):
    return sum(pair)==d and all(0<=x<=c for x,c in zip(pair,b))
def required(y1,y2,d=7):
    assert min(y1,y2)>0
    return F(d*y2,y1+y2),F(d*y1,y1+y2)
assert admissible((3,4)) and admissible((F(21,10),F(49,10)))
assert required(1,1)==(F(7,2),F(7,2)) and not admissible(required(1,1))
assert required(4,3)==(3,4) and admissible(required(4,3))
for y1 in range(1,51):
    for y2 in range(1,51):
        q=required(y1,y2)
        assert q[0]*y1==q[1]*y2 and sum(q)==7
        assert admissible(q)==(4*y2<=3*y1)
for i in range(31):
    for j in range(71):
        if i+j>=70:
            assert admissible((F(7*i,i+j),F(7*j,i+j)))
assert F(7,2)>3
print('Table 1 and S9 passed. Two exact allocations, 2500 positive arm pairs and scaling from excess coverage.')

# Conditional gravity check and S9.3. Torque sign convention: y1*q1 - y2*q2 + M = 0.
assert [45-j for j in (22,28,30)]==[23,17,15]
n=0
for i in range(31):
    for j in range(71):
        q1,q2=F(i,10),F(j,10)
        if q1+q2<7: continue
        scale=7/(q1+q2)
        for y1,y2 in [(1,1),(4,3),(2,5)]:
            moment=y2*q2-y1*q1
            residual=y1*(scale*q1)-y2*(scale*q2)+moment
            assert residual==(1-scale)*moment
            assert (residual==0)==(moment==0 or scale==1)
            n+=1
print(f"Conditional loading and {n} exact moment-rescaling checks passed.")

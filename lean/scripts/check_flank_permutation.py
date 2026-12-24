"""Exact independent endpoint, trapezoid and split checks. Run without -O."""
from fractions import Fraction as F
from collections import Counter
if not __debug__: raise RuntimeError("Assertions required")
H,L,S=F(9,10),F(1,10),F(17,10)
mu=(F(1,4),F(1,2))
def solve(l,n,pair,mus=mu):
    assert 0<=l<=1
    margins=[2*(5+(30-10*h)/2)-D for h,D in zip((*pair,S),(22,28,30))]
    assert sum(margins)==13 and margins[-1]==-7
    caps=[]
    for h,f in zip(pair,mus):
        bottom=10*(h+l*(S-h))
        top=bottom-8
        if top<0 or bottom>=n: return None
        caps.append(f*((n-bottom)+(n-top))/2)
    b1,b2=map(min,margins,caps)
    lo,hi=max(0,7-b2),min(7,b1)
    return tuple(caps),b1+b2,lo<=hi

def run(l,n,mus=mu):
    return solve(l,n,(H,L),mus),solve(l,n,(L,H),mus)

if __name__=="__main__":
    counts=Counter()
    for i in range(65):
        l=F(i,64)
        s,a,b=9+8*l,(27+40*l)/3,13+16*l
        for n in sorted({F(j,4) for j in range(129)}|{k+F(x,100) for k in (s,a,b) for x in (-1,0,1)}):
            A,B=run(l,n)
            valid=l>=F(7,16) and n>s
            assert (A is not None)==valid==(B is not None)
            if not valid:
                counts['outside']+=1
                continue
            assert A[2]==(n>=a) and B[2]==(n>=b)
            assert (A[2] and not B[2])==(a<=n<b)
            assert (A[0]==(3,7))==(l==F(3,4) and n==23)
            counts['both' if B[2] else 'A only' if A[2] else 'neither']+=1
    print("Grid",sum(counts.values()),dict(counts))
    for l,n,mus,u,v in [(F(3,4),23,mu,10,F(13,2)),(F(1,2),18,mu,F(35,4),F(25,4)),
        (F(1,2),15,mu,F(13,2),F(11,2)),(F(1,2),21,mu,11,7),
        (F(3,4),18,mu,F(25,4),F(21,4)),(F(1,2),18,(F(3,8),)*2,F(33,4),F(63,8)),
        (F(1,2),16,mu[::-1],F(25,4),F(29,4))]:
        A,B=run(l,n,mus)
        print(l,n,*mus,*(str(x) for x in (*A[0],A[1],*B[0],B[1])))
        assert A[1]==u and B[1]==v
    assert run(F(1,2),13)==(None,None)
    print("PASS. Each example row lists lambda, stress, friction pair, A caps and U, B caps and U.")

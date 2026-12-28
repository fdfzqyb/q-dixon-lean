# z-deformation of the q-Dixon identity: exact check as Laurent polynomials in z
from sympy import symbols, prod, cancel, expand
import itertools, sys
q,z=symbols('q z')
def qp(a,m): return prod([(1-a*q**i) for i in range(m)])
def qf(n): return qp(q,n)
def qb(n,k): return 0 if k<0 or k>n else cancel(qf(n)/(qf(k)*qf(n-k)))
N=int(sys.argv[1]) if len(sys.argv)>1 else 4
cnt=bad=0
for A,B,C in itertools.combinations_with_replacement(range(0,N+1),3):
    lo=min(A,B,C)
    L=sum((-1)**(j%2)*q**(j*(3*j-1)//2)*z**j*qb(2*A,A+j)*qb(2*B,B+j)*qb(2*C,C+j) for j in range(-lo,lo+1))
    pre=cancel(qf(2*A)*qf(2*B)*qf(2*C)/(qf(A+B)*qf(B+C)*qf(C+A)))
    R=pre*sum(q**(m*m)*cancel(qf(A+B+C-m)/(qf(2*m)*qf(A-m)*qf(B-m)*qf(C-m)))*qp(z,m)*qp(q/z,m) for m in range(lo+1))
    cnt+=1
    if expand(cancel((L-R)*z**(lo+1)))!=0: bad+=1; print('FAIL',A,B,C)
print('checked',cnt,'triples (A<=B<=C<=%d), fail'%N,bad)

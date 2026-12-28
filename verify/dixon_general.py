# general (Dixon-notation) z-q-Dixon with q-multinomial coefficients
from sympy import symbols, prod, cancel, expand
import itertools
q,z=symbols('q z')
def qp(a,m): return prod([(1-a*q**i) for i in range(m)])
def qf(n): return qp(q,n)
def qb(n,k): return 0 if k<0 or k>n else cancel(qf(n)/(qf(k)*qf(n-k)))
bad=0;cnt=0
for a,b,c in itertools.product(range(5),repeat=3):
    lo=min(a,b,c)
    L=sum((-1)**(j%2)*q**(j*(3*j-1)//2)*z**j*qb(a+b,a+j)*qb(b+c,b+j)*qb(c+a,c+j) for j in range(-lo,lo+1))
    R=sum(q**(m*m)*cancel(qf(a+b+c-m)/(qf(2*m)*qf(a-m)*qf(b-m)*qf(c-m)))*qp(z,m)*qp(q/z,m) for m in range(lo+1))
    cnt+=1
    if expand(cancel((L-R)*z**(lo+1))): bad+=1; print('FAIL',a,b,c)
print('Dixon-notation, a,b,c<5:',cnt,'fail',bad)

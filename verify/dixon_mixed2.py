# both mixed patterns as one-line consequences of Theorems 2 and 3
from sympy import symbols, prod, cancel, expand
import itertools
q,z=symbols('q z')
def qp(a,m): return prod([(1-a*q**i) for i in range(m)])
def qf(n): return qp(q,n)
def qb(n,k): return 0 if k<0 or k>n else cancel(qf(n)/(qf(k)*qf(n-k)))
def mult(n,*ks): return 0 if any(k<0 for k in ks) else cancel(qf(n)/prod([qf(k) for k in ks]))
def S(a,b,c,d,x):
    da,db,dc=d
    return sum((-1)**(j%2)*q**(j*(3*j-1)//2)*x**j*qb(a+b+db,a+j)*qb(b+c+dc,b+j)*qb(c+a+da,c+j) for j in range(-7,8))
def T2(a,b,c,x): return sum(q**(m*m)*mult(a+b+c-m,2*m,a-m,b-m,c-m)*qp(x,m)*qp(q/x,m) for m in range(min(a,b,c)+1))
def T3(a,b,c,x): return (1-q*x)*sum(q**(m*(m+1))*mult(a+b+c+1-m,2*m+1,a-m,b-m,c-m)*qp(q**2*x,m)*qp(1/x,m) for m in range(min(a,b,c)+1))
b1=b2=0;n=0
for a,b,c in itertools.product(range(5),repeat=3):
    n+=1
    if expand(cancel(((1-q**(a+c+1))*S(a,b,c,(0,0,1),z)-(T2(a,b,c+1,z)-q**(c+1)*T2(a,b,c+1,q*z)))*z**9)): b1+=1
    if expand(cancel(((1-q**(a+c+1))*S(a,b,c,(0,1,1),z)-(T3(a,b,c,z)-q**(a+1)*T3(a,b,c,z/q)))*z**9)): b2+=1
print('checked',n,'triples; (0,0,1) fail',b1,'; (0,1,1) fail',b2)

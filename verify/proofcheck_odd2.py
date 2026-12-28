# (1) inner sums U'_m (coefficient of (1-t)psi_m) vs closed form and vs Jackson 6phi5 evaluation
from sympy import symbols, prod, cancel
import itertools
q=symbols('q')
def qp(a,m): return prod([(1-a*q**i) for i in range(m)])
def qf(n): return qp(q,n)
def qb(n,k): return 0 if k<0 or k>n else cancel(qf(n)/(qf(k)*qf(n-k)))
def Bp(j,m): return (-1)**m*q**(m*(m+1)//2-(m+1)*(j-1))*cancel((1-q**(2*j-1))*qp(q**(j-m),2*m)/qp(q,2*m+1))
ok=True
for A,B,C in itertools.product(range(4),repeat=3):
    lo=min(A,B,C)
    for m in range(lo+1):
        P=lambda j: qb(A+B+1,A+j)*qb(B+C+1,B+j)*qb(C+A+1,C+j)
        U=-sum((-1)**(j%2)*q**(j*(3*j-1)//2-j)*Bp(j,m)*P(j) for j in range(m+1,lo+2))
        closed=q**(m*(m+1))*cancel(qf(A+B+C+1-m)/(qf(2*m+1)*qf(A-m)*qf(B-m)*qf(C-m)))
        L0=[A,B,C]; L0.sort(); x,y,N=L0[1],L0[2],L0[0]-m   # terminate on smallest
        jack=cancel(qp(q**(2*m+2),N)*qp(q**(x+y+2),N)/(qp(q**(x+m+2),N)*qp(q**(y+m+2),N)))
        first=-((-1)**((m+1)%2))*q**((m+1)*(3*m+2)//2-(m+1))*Bp(m+1,m)*P(m+1)
        ok&=cancel(U-closed)==0 and cancel(U-first*jack)==0
print('inner sums = closed form = first term x Jackson 6phi5 :',ok)

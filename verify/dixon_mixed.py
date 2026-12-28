# mixed shifts: pattern (0,0,1) [a+b,a+j][b+c+1,b+j][c+a,c+j]  -- exact check in z
from sympy import symbols, prod, cancel, expand
import itertools
q,z=symbols('q z')
def qp(a,m): return prod([(1-a*q**i) for i in range(m)])
def qf(n): return qp(q,n) if n>=0 else None
def qb(n,k): return 0 if k<0 or k>n else cancel(qf(n)/(qf(k)*qf(n-k)))
def r(num,*den):  # (q)_num / prod (q)_den, zero if any den<0
    return 0 if any(d<0 for d in den) else cancel(qf(num)/prod([qf(d) for d in den]))
bad=cnt=0
for a,b,c in itertools.product(range(5),repeat=3):
    L=(1-q**(a+c+1))*sum((-1)**(j%2)*q**(j*(3*j-1)//2)*z**j*qb(a+b,a+j)*qb(b+c+1,b+j)*qb(c+a,c+j) for j in range(-6,7))
    R=sum(q**(m*m)*r(a+b+c+1-m,2*m,a-m,b-m,c-m)*qp(z,m)*qp(q/z,m) for m in range(min(a,b,c)+1)) \
     +sum(q**(m*m+m+c+1)*r(a+b+c-m,2*m+1,a-m-1,b-m-1,c-m)*qp(z,m+1)*qp(q/z,m) for m in range(min(a,b,c)+1))
    cnt+=1
    if expand(cancel((L-R)*z**8)): bad+=1; print('FAIL',a,b,c)
print('pattern (0,0,1), a,b,c<5:',cnt,'fail',bad)
# contiguity used in the proof
j,c_=symbols('j c')
X,Y=symbols('X Y')  # X=q^j, Y=q^c ;  check 1/((q)_{c+j}(q)_{c+1-j}) = 1/((q)_{c+j}(q)_{c-j}) + (q^{c+1-j}-q^{2c+2})/((q)_{c+1+j}(q)_{c+1-j})
# multiply by (q)_{c+1+j}(q)_{c+1-j}: (1-q^{c+1+j}) = (1-q^{c+1+j})(1-q^{c+1-j}) + q^{c+1-j}-q^{2c+2}
print('contiguity:',expand((1-Y*q*X)-((1-Y*q*X)*(1-Y*q/X)+Y*q/X-Y**2*q**2)))

# delta=1 (half-integer centre) z-q-Dixon: exact check as Laurent polynomials in z
from sympy import symbols, prod, cancel, expand, factor, Poly
import itertools
q,z,t=symbols('q z t')
def qp(a,m): return prod([(1-a*q**i) for i in range(m)])
def qf(n): return qp(q,n)
def qb(n,k): return 0 if k<0 or k>n else cancel(qf(n)/(qf(k)*qf(n-k)))
def mult(n,*ks): return cancel(qf(n)/prod([qf(k) for k in ks])) if all(k>=0 for k in ks) and sum(ks)==n else 0
bad=cnt=0
for a,b,c in itertools.product(range(5),repeat=3):
    lo=min(a,b,c)
    L=sum((-1)**(j%2)*q**(j*(3*j-1)//2)*z**j*qb(a+b+1,a+j)*qb(b+c+1,b+j)*qb(c+a+1,c+j) for j in range(-lo,lo+2))
    R=(1-q*z)*sum(q**(m*(m+1))*mult(a+b+c+1-m,2*m+1,a-m,b-m,c-m)*qp(q**2*z,m)*qp(1/z,m) for m in range(lo+1))
    cnt+=1
    if expand(cancel((L-R)*z**(lo+2))): bad+=1; print('FAIL',a,b,c)
print('delta=1, a,b,c<5:',cnt,'fail',bad)
# Lemma 2 coefficients: h_j(t)=sum_{|i|<j} t^i in basis psi_m=(qt;q)_m(q/t;q)_m
psi=lambda m: prod([(1-q**(i+1)*t)*(1-q**(i+1)/t) for i in range(m)])
for j in range(1,6):
    r=expand(sum(t**i for i in range(-(j-1),j))); out=[]
    for m in range(j-1,-1,-1):
        cr=Poly(expand(r*t**j),t).coeff_monomial(t**(j+m)); cp=Poly(expand(psi(m)*t**j),t).coeff_monomial(t**(j+m))
        cm=factor(cancel(cr/cp)); out.append(cm); r=expand(cancel(r-cm*psi(m)))
    assert cancel(r)==0
    print(j,out[::-1])

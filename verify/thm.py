from sympy import symbols, prod, cancel, expand
q,z=symbols('q z')
def qp(a,m): return prod([(1-a*q**i) for i in range(m)])
def qf(n): return qp(q,n)
def qb(n,k): return 0 if k<0 or k>n else cancel(qf(n)/(qf(k)*qf(n-k)))
bad=0;cnt=0
for n in range(0,13):
  for k in range(0,n+1):
    L=sum((-1)**(j%2)*q**(j*(3*j-1)//2)*z**j*qb(n,k-j)*qb(n,k+j) for j in range(-k,k+1))
    R=qb(n,k)*sum(q**(m*m)*cancel(qb(k,m)*qb(n-k,m)/qb(2*m,m))*qp(z,m)*qp(q/z,m) for m in range(0,min(k,n-k)+1))
    cnt+=1
    if expand(cancel((L-R)*z**(k+1)))!=0: bad+=1; print('FAIL',n,k)
print('checked',cnt,'fail',bad)

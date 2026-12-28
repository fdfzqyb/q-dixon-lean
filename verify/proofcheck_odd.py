from sympy import symbols, simplify, expand, prod, cancel, factor
q,Q,M,t,z=symbols('q Q M t z')
# Lemma 2 induction step, m>=1: divide by C'_m * Pi * q^{-(m+1)j}; Q=q^j, M=q^m
CC=-(M*q)**-1*(1-M**2)*(1-M**2*q)          # C'_{m-1}/C'_m
lhs=(M*q)**-1*(1-Q**2*q)*(1-Q*M/q)*(1-Q*M)
rhs=(M*q)**-1*(1+M**2*q**2)*(1-Q**2/q)*(1-Q/M)*(1-Q*M/q) - M**-1*CC*Q*(1-Q**2/q) - (M*q)*(1-Q**2/q**3)*(1-Q/(M*q))*(1-Q/M)
print('Lemma2 step m>=1:',simplify(expand(lhs-rhs)))
B0=lambda Qv: Qv**-1*q*(1-Qv**2/q)/(1-q)       # B'(j,0)=q^{1-j}[2j-1]
print('Lemma2 step m=0:',simplify(B0(Q*q)-((1+q**2)/q*B0(Q)-B0(Q/q))))
def qp(a,m): return prod([(1-a*q**i) for i in range(m)])
def Bp(j,m): return (-1)**m*q**(m*(m+1)//2-(m+1)*(j-1))*cancel((1-q**(2*j-1))*qp(q**(j-m),2*m)/qp(q,2*m+1))
psi=lambda m: prod([(1-q**(i+1)*t)*(1-q**(i+1)/t) for i in range(m)])
for j in range(1,9):
    assert expand(cancel((sum(t**i for i in range(-(j-1),j))-sum(Bp(j,m)*psi(m) for m in range(j)))*t**j))==0
print('Lemma2 direct j<=8 ok')
# mixed shifts: z=1 value factorization
def qf(n): return qp(q,n)
def qb(n,k): return 0 if k<0 or k>n else cancel(qf(n)/(qf(k)*qf(n-k)))
for a,b,c in [(2,2,2),(2,3,3),(3,3,4)]:
    s=sum((-1)**(j%2)*q**(j*(3*j-1)//2)*qb(a+b+1,a+j)*qb(b+c,b+j)*qb(c+a,c+j) for j in range(-6,7))
    print('mixed',(a,b,c),factor(cancel(s)))

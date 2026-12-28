from sympy import symbols, expand, simplify, prod, cancel, factor
q,Q,M,z=symbols('q Q M z')
# --- Lemma induction step, m>=2 (after removing common factor C(m)*Pi*q^{-mj}) ---
# B(j,m)=C(m)*q^{-mj}*(1-q^{2j})*prod_{i=j-m+1}^{j+m-1}(1-q^i),  C(m)=(-1)^m q^{C(m,2)+m}/(q;q)_{2m}
# Pi=prod_{i=j-m+2}^{j+m-2}(1-q^i); q^j=Q, q^m=M
Cr=-(1-q**(2*0))  # placeholder
CmOverCm=lambda: -M**-1*(1-M**2/q)*(1-M**2)   # C(m-1)/C(m)
lhs=M**-1*(1-Q**2*q**2)*(1-Q*M/q)*(1-Q*M)
rhs=(M**-1*(1+M**2*q))*(1-Q**2)*(1-Q*q/M)*(1-Q*M/q) \
    - (q/M)*CmOverCm()*Q*(1-Q**2) \
    - q*M*(1-Q**2/q**2)*(1-Q/M)*(1-Q*q/M)
print('m>=2 step:', simplify(expand(lhs-rhs)))
# --- m=1 step: B(j,0)=1+q^j, B(j,1)= -q^{1-j}(1-q^{2j})/(1-q)^... compute directly ---
def qp(a,m): return prod([(1-a*q**i) for i in range(m)])
def B(j,m):
    if j==0: return 2 if m==0 else 0
    if m==0: return 1+q**j
    return (-1)**m*q**(m*(m-1)//2-m*(j-1))*cancel((1-q**(2*j))/(1-q**(j+m)))*cancel(qp(q**(j-m+1),2*m)/qp(q,2*m))
# general-j check of m=1 step symbolically: B(j,1) = -q^{1-j}(1-q^{2j})/(1-q)^? use Q
B1=lambda Qv: -q/Qv*(1-Qv**2)*1/((1-q)*(1-q**2))*(1-q)   # -(q/Q)(1-Q^2)(1-q^j... check below
# derive B(j,1) closed in Q: (-1) q^{0-(j-1)} (1-q^{2j})/(1-q^{j+1}) * (1-q^j)(1-q^{j+1})/((1-q)(1-q^2)) = -q^{1-j}(1-Q^2)(1-Q)/((1-q)(1-q^2))
Bj1=lambda Qv: -q/Qv*(1-Qv**2)*(1-Qv)/((1-q)*(1-q**2))
step1 = Bj1(Q*q) - ( (1+q**3)/q*Bj1(Q) - 1*(1+Q) - q*Bj1(Q/q) )
print('m=1 step:', simplify(step1))
# base cases + direct small-j lemma check
w=z+q/z
phi=lambda m: prod([(1-z*q**i)*(1-q**(i+1)/z) for i in range(m)])
for j in range(1,9):
    d=expand(cancel((z**j+(q/z)**j - sum(B(j,m)*phi(m) for m in range(j+1)))*z**j))
    assert d==0,(j)
print('lemma direct j<=8 ok')
# --- Corollary P_r formula vs data ---
from lib import T, QB, div
def Pr(r,n,k):
    return expand(sum((-1)**m*q**((3*m*m-m)//2-r*m)*cancel(qp(q**(r-m+1),2*m)/qp(q,2*m))*qp(q**(k-m+1),m)*qp(q**(n-k-m+1),m) for m in range(0,r+1)))
ok=True
for r in range(0,5):
  for n in range(0,12):
    for k in range(0,n+1):
      P=div(T(-r,n,k),QB(n,k)); Ps=expand(sum(v*q**e for e,v in P.items()))
      if expand(Ps-Pr(r,n,k))!=0: ok=False; print('bad',r,n,k)
print('corollary r<=4, n<=11:',ok)
# --- q->1 check: sum_j (-1)^j z^j C(n,k-j)C(n,k+j) = C(n,k) sum_m (-1)^m C(k,m)C(n-k,m)/C(2m,m) (1-z)^{2m} z^{-m}
from math import comb
from fractions import Fraction
for n in range(12):
  for k in range(n+1):
    L=sum((-1)**j*z**j*comb(n,k-j)*comb(n,k+j) for j in range(-k,k+1) if 0<=k-j<=n and 0<=k+j<=n)
    R=comb(n,k)*sum((-1)**m*Fraction(comb(k,m)*comb(n-k,m),comb(2*m,m))*(1-z)**(2*m)*z**(-m) for m in range(min(k,n-k)+1))
    assert expand((L-R)*z**n)==0
print('q=1 limit ok')

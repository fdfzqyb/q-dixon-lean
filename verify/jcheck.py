from fractions import Fraction as F
import random
def qPoch(x,q,n):
    r=F(1)
    for t in range(n): r*=1-x*q**t
    return r
def qfac(q,n): return qPoch(q,q,n)
def Wf(q,a,i): return F(1) if i==0 else qPoch(a*q,q,i-1)*(1-a*q**(2*i))/qfac(q,i)
random.seed(1); ok=0; tot=0
for trial in range(300):
    q=F(random.choice([2,3,-2,5,7]),random.choice([3,5,7,11]))
    N=random.randint(0,5)
    al=F(1) if trial%4==0 else F(random.randint(-9,9) or 1,random.randint(1,9))
    be=F(random.randint(-9,9) or 2,random.randint(1,9)); ga=F(random.randint(-9,9) or 3,random.randint(1,9))
    try:
        L=sum(Wf(q,al,i)*(qPoch(be,q,i)*qPoch(ga,q,i)*qPoch(1/q**N,q,i))/(qPoch(al*q/be,q,i)*qPoch(al*q/ga,q,i)*qPoch(al*q**(N+1),q,i))*(al*q**(N+1)/(be*ga))**i for i in range(N+1))
        R=qPoch(al*q,q,N)*qPoch(al*q/(be*ga),q,N)/(qPoch(al*q/be,q,N)*qPoch(al*q/ga,q,N))
    except ZeroDivisionError: continue
    tot+=1; ok+= (L==R)
print('JacksonSum statement numeric check:',ok,'/',tot)

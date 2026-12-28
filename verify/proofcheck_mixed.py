from sympy import symbols, simplify, expand, cancel
q,z,A,B,C,M=symbols('q z A B C M')
# basis lemma (divide out Y=(z)_{m-1}(q/z)_{m-1}), M=q^m
lhs=-(z/q)*(1-M/z)*(1-M*q/z)
rhs=M*(1-z*M/q)*(1-M/z) - (1-M**2)*(1-M**2/q)/M + (1-M**2)*(1-z*M/q)/M
print('basis lemma:',simplify(expand(lhs-rhs)))
# coefficient identities, everything divided by d_m(a,b,c)
N=A*B*C/M   # q^{a+b+c-m}
r1=(1-N*q)/((1-C*q/M)*(1-B*C*q)*(1-C*A*q))                        # d_m(a,b,c+1)/d_m(a,b,c)
r2=r1*q**2*M**2/q*(1-A/M)*(1-B/M)*(1-C*q/M)/((1-N*q)*(1-M**2*q)*(1-M**2*q**2))  # d_{m+1}(a,b,c+1)/d_m(a,b,c)
phi_coef=1 + C*q*(M*r1 - (1-M**2*q**2)*(1-M**2*q)/(M*q)*r2) - C**2*q**2*r1
rho_coef=C*q*(1-M**2*q**2)/(M*q)*r2
print('phi coeff:',simplify(phi_coef-(1-N*q)/((1-A*C*q)*(1-B*C*q))))
print('rho coeff:',simplify(rho_coef-M*C*q*(1-A/M)*(1-B/M)/((1-M**2*q)*(1-A*C*q)*(1-B*C*q))))

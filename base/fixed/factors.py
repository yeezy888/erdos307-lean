from math import prod,isqrt
def P(n):return [v for v in range(2,n+1) if all(v%i for i in range(2,isqrt(v)+1))]
core=P(271)+[283]
def vals(p):
 w=core+[p];d=prod(w);f=sum(d//t for t in w)
 return d,f+2*d,f-2*d
if __name__=='__main__':
 from sympy import factorint,isprime,jacobi_symbol
 for p in [1087,1471]:
  d,a,b=vals(p)
  for n in [a,b]:
   print(p,'+' if n==a else '-','prime?',isprime(n),'Jac',jacobi_symbol(d,n),flush=True)
   for q,m in factorint(n,limit=10**6).items():print(q,m,isprime(q),jacobi_symbol(d,q),flush=True)

"""Build the certificates for Gerbicz's fifteen published factors."""
from math import factorial,gcd,prod,comb
from sympy import factorint, isprime
from pathlib import Path

n = 178256013517113649496495
primes = sorted((n-i)//gcd(n-i,factorial(15)) for i in range(15))
assert prod(primes) == comb(n,15)
assert all(isprime(p) for p in primes)
def witnesses(p, w):
    if p < 1024 or p in w:
        return
    fs = sorted(map(int,factorint(p-1)))
    base = next(i for i in range(2,10000) if all(pow(i,(p-1)//q,p)!=1 for q in fs))
    w[p] = '.lucas { root := %d, primeFactors := %s }' % (base, fs)
    for q in fs:
        witnesses(q,w)

lines = ['module','','public import Mathlib.Tactic.Primality','',
'/-! # The prime factors of the Gerbicz example',
'The top index and the factorization into fifteen primes are due to Robert Gerbicz.',
'See H. M. Bui, S. Naprienko, K. Pratt and A. Zaharescu, arXiv:2605.21221v3, p. 3.',
'These witnesses can all be checked by the Lean kernel.',
'-/','','@[expose] public section','','namespace Gap.Gerbicz','']
for i,p in enumerate(primes):
    ws = {}
    witnesses(p,ws)
    lines.extend(['theorem prime_%02d : Nat.Prime %d := by'%(i,p),
       '  primality (cert := .witnesses [','    '+',\n    '.join(ws.values())+'])',''])
lines.append('end Gap.Gerbicz')
Path('Gap/Primes.lean').write_text('\n'.join(lines)+'\n')
print(primes)
print('interval',primes[-1],n,primes[0]*primes[1])

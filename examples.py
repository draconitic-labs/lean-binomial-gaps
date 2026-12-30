"""Exact checks on covering moves, CRT progressions and finite-field sums."""
from itertools import product, combinations
from collections import Counter
from math import prod, factorial, isqrt, gcd, comb

def primes(m):
    return [n for n in range(2, m+1) if all(n % j for j in range(2, isqrt(n)+1))]

def verify_moves():
    count = 0
    for k in range(2, 101):
        for p in primes(2*k):
            modulus = p
            while modulus <= k:
                modulus *= p
            for a in [0] + list(range(k % p + 1, p)):
                shift = p-a if a else 0
                q = p
                while q <= modulus:
                    hits = [j for j in range(1, k+1) if (j+shift) % q == 0]
                    assert len(hits) == k//q
                    if a:
                        assert all(j % q == q-p+a for j in hits)
                    q *= p
                    count += 1
    return count

def local_progression(k, moves):
    b, M = k, 1
    for p in primes(2*k):
        q = p
        while q <= k:
            q *= p
        shift = 0
        if p in moves:
            assert k % p < moves[p] < p
            shift = p - moves[p]
        b += M * ((k + shift - b) * pow(M, -1, q) % q)
        M *= q
    # Check valuations directly at four points of the progression.
    seen = set()
    for s in range(1, 5):
        n = b + s*M
        factors = []
        for i in range(k):
            m = n-i
            for p in primes(2*k):
                while m % p == 0:
                    m //= p
            assert gcd(m, M) == 1
            factors.append((n-i)//m)
        assert min(factors) >= 2
        assert prod(factors) == factorial(k)
        assert prod((n-i)//g for i, g in enumerate(factors)) == comb(n,k)
        seen.add(tuple(factors))
    assert len(seen) == 1
    return b, M, factors

def fibers():
    # The Fourier mean square divided by p is the collision count.
    # Compare by computing the entire distribution of v*(R(w)-R(w')).
    tests, dilations = 0, 0
    for p in primes(31)[1:]:
        for j in range(4):
            for h in combinations(range(1,p), j):
                poles = {sum(h[i] for i, bit in enumerate(mask) if bit) % p:
                         (-1)**sum(mask) for mask in product([0,1], repeat=j)}
                if len(poles) != 2**j:
                    continue
                def values(c):
                    return {w: sum(t*pow(w+c*z, -1, p) for z,t in poles.items()) % p
                            for w in range(p) if (-w * pow(c,-1,p))%p not in poles}
                R = values(1)
                cnt = Counter(R.values())
                assert max(cnt.values()) <= 2**j
                # For each nonzero difference, multiplication by v ranges
                # once over all residues. Zero differences always give zero.
                coll = sum(n*n for n in cnt.values())
                assert coll <= len(R)*2**j
                if p <= 13:
                    hist = Counter(v*(x-y)%p for x in R.values()
                                   for y in R.values() for v in range(p))
                    assert hist[0]-hist[1] == p*coll
                    assert all(hist[v] == hist[1] for v in range(1,p))
                for c in range(1, min(p, 6)):
                    assert values(c) == {c*w%p:y*pow(c,-1,p)%p for w,y in R.items()}
                    dilations += 1
                tests += 1
    return tests, dilations

if __name__ == "__main__":
    print("local counts", verify_moves())
    for k, moves in [(15, {13:11, 11:9, 7:3, 3:1}),
                     (21, {13:9, 19:3, 3:1}),
                     (22, {13:12, 19:16, 17:6, 7:4, 3:2, 2:1})]:
        print(k, local_progression(k,moves))
    print("packets and dilations", *fibers())

"""Exact finite search for Erdos 307 with A>B, A<=X, A-B<=C.

python3 gap_search.py --self-test
python3 gap_search.py 10000 2
All arithmetic, including the size cutoff, uses integers.
"""

from argparse import ArgumentParser
from functools import lru_cache
from math import gcd, isqrt, prod


def sieve(limit):
    bit = bytearray([1]) * (limit + 1)
    bit[:2] = b'\0\0'
    for p in range(2, isqrt(limit) + 1):
        if bit[p]:
            bit[p*p::p] = bytes((limit - p*p)//p + 1)
    return tuple(i for i in range(2, limit + 1) if bit[i])


@lru_cache(maxsize=32768)
def factors(number):
    """Squarefree prime factors, or None for a repeated factor."""
    if number < 1:
        return None
    out = []
    for prime in PRIMES:
        if prime**2 > number:
            break
        if number % prime == 0:
            out.append(prime)
            number //= prime
            if number % prime == 0:
                return None
    if number > 1:
        out.append(number)
    return tuple(out)


def derivative(number):
    support = factors(number)
    if support is None:
        return None
    return sum(number // p for p in support)


def initialize(limit):
    global PRIMES
    PRIMES = sieve(isqrt(limit))
    factors.cache_clear()
    lift.cache_clear()


@lru_cache(maxsize=32768)
def lift(d):
    if d == 1:
        return 0
    return d * pow(derivative(d), -1, d)


def residue(d, e):
    """Construct rho modulo (de)^2. d divides A and e divides B."""
    a = -lift(d)
    if e == 1:
        return a % (d*d)
    n = e*e
    k = ((1 + lift(e) - a) * pow(d*d, -1, n)) % n
    return (a + d*d*k) % (d*d*n)


def recover(rho, modulus, X, C):
    """Find the primitive candidate in the rectangle, if one exists."""
    if modulus <= 2*X*C:
        raise ValueError("the modulus must exceed 2XC")
    num, den = rho, modulus
    h0, h1, g0, g1 = 0, 1, 1, 0
    while den:
        quotient, rem = divmod(num, den)
        num, den = den, rem
        h0, h1 = h1, quotient*h1 + h0
        g0, g1 = g1, quotient*g1 + g0
        if g1 > C:
            break
        A = rho*g1 - modulus*h1
        if g1 < A <= X and gcd(A, g1) == 1:
            return A, A-g1
    return None


def labeled_splits(z):
    fs = factors(z)
    if fs is not None:
        for mask in range(1 << len(fs)):
            d = prod(p for i, p in enumerate(fs) if mask & (1 << i))
            yield d, z//d


def check_pair(A, B):
    return B > 1 and derivative(A) == B and derivative(B) == A


def bounds(X, C):
    # H >= 4 log(X). Add 1 in the threshold to ensure strict inequality.
    L = isqrt(2*X*C) + 1
    H = 4 * X.bit_length()
    return L, min(L*H, X*X)


def search(X, C):
    if not 1 <= C <= X or X < 2:
        raise ValueError("require X>=2 and 1<=C<=X")
    L, U = bounds(X, C)
    initialize(max(X, U))
    answers = set()
    pairs = candidates = 0
    for A in range(2, min(L, X+1)):
        B = derivative(A)
        if B is not None and 1 <= A-B <= C and check_pair(A, B):
            answers.add((A, B))
    for z in range(L, U+1):
        for d, e in labeled_splits(z):
            if max(d,e) > X:
                continue
            pairs += 1
            candidate = recover(residue(d,e), z*z, X, C)
            if candidate is not None:
                candidates += 1
                if check_pair(*candidate):
                    answers.add(candidate)
    print("X =", X, "C =", C, "labeled splits =", pairs,
          "primitive recoveries (including repeats) =", candidates)
    for A,B in sorted(answers):
        print(A, B, factors(A), factors(B))
    print("solutions =", len(answers))
    return answers


def self_test():
    initialize(10**7)
    cases = hits = 0
    # Compare every reconstructed primitive point with a direct enumeration.
    for X, C in [(30, 1), (80, 17), (120, 119)]:
        L = isqrt(2*X*C) + 1
        for z in range(L, L+150):
            for d, e in labeled_splits(z):
                got = recover(residue(d,e), z*z, X, C)
                actual = []
                for A in range(d, X+1, d):
                    for B in range(e, A, e):
                        if A-B > C or gcd(A,B) != 1:
                            continue
                        if (B-(A//d)*derivative(d)) % d:
                            continue
                        if (A-(B//e)*derivative(e)) % e:
                            continue
                        actual.append((A,B))
                assert actual == ([] if got is None else [got]), (X,C,d,e,got,actual)
                cases += 1
                hits += len(actual)
    # Known shifted identities satisfy the local tests but must fail the original.
    for A, B in [(6,5),(42,41),(15590,10923),(47058,47057)]:
        assert derivative(A)==B and derivative(B)==A-B
        assert not check_pair(A,B)
        mod = (A*B)**2
        assert recover(residue(A,B), mod, A, A-B)==(A,B)
    print('Verified', cases, 'labeled splits with', hits, 'nonempty recoveries.')
    print('All four shifted examples were recovered and rejected by the exact test.')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('X', type=int, nargs='?')
    parser.add_argument('C', type=int, nargs='?')
    parser.add_argument('--self-test', action='store_true')
    args = parser.parse_args()
    if args.self_test:
        self_test()
    elif args.X is not None and args.C is not None:
        search(args.X, args.C)
    else:
        parser.error('supply X C or --self-test')

"""Outward bounds with rational arithmetic. No floating point in tests."""
from fractions import Fraction as Q


def log_bounds(x, terms=22):
    assert x >= 1
    t = (x-1)/(x+1)
    s, u = Q(0), t
    for j in range(terms):
        s += 2*u/(2*j+1)
        u *= t*t
    return s, s + 2*u/((2*terms+1)*(1-t*t))


def ceil(x):
    return -(-x.numerator//x.denominator)


def margin(nu, theta, alpha, n=1024):
    beta = nu/3
    assert 2 < theta/alpha <= 4
    assert 1 < (theta-beta)/alpha < (theta-alpha)/alpha <= 3
    left = 2*log_bounds(theta/alpha-1)[0]/theta
    middle = log_bounds(beta*(theta-alpha)/(alpha*(theta-beta)))[1]/theta
    a, b = alpha/nu, Q(1,3)
    assert 0 < a < b
    # log(2-3t)/(t*(1-t)) decreases for 0<t<=1/3.
    h = (b-a)/n
    top = 0
    for j in range(n):
        t = a+j*h
        top += ceil(10**12*log_bounds(2-3*t, 14)[1]/(t*(1-t)))
    int_hi = h*top/10**12
    right = int_hi/(nu*theta)
    delta = left-middle-right
    for what, value in (('first lower',left),('middle upper',middle),
                        ('integral upper',int_hi),('reverse upper',right),
                        ('margin lower',delta)):
        print(what, f'{float(value):.10f}', '(rounded display)')
    return delta


if __name__ == '__main__':
    delta = margin(Q(1002,1000), Q(498,1000), Q(1,8))
    assert delta > Q(1,32)
    print('PASS rational comparison with 1/32')


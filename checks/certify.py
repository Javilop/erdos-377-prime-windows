#!/usr/bin/env python3
"""Rational certificates and finite checks for the central-binomial estimates.

Python 3.10+, standard library. No floating-point arithmetic. The tests below
do not establish an asymptotic statement or boundedness for every integer.
"""
from fractions import Fraction as F
from functools import cache
from math import ceil, comb, floor, isqrt


class Failure(Exception):
    pass


def check(ok, reason):
    if not ok:
        raise Failure(reason)


def reject(test, reason):
    try:
        test()
    except Failure as exc:
        check(str(exc) == reason, "unexpected rejection")
    else:
        raise Failure("accepted mutation: " + reason)


# For 1 <= x <= 2 the omitted positive tail of log x = 2 atanh t,
# t = (x - 1)/(x + 1), is at most 2 t^65 / (65 (1 - t^2)).
@cache
def small_log(x):
    check(1 <= x <= 2, "log range")
    t = F(x - 1, x + 1)
    lo = 2 * sum(t**i / i for i in range(1, 65, 2))
    return lo, lo + 2 * t**65 / (65 * (1 - t*t))


@cache
def log_int(n):
    k = n.bit_length() - 1
    a, b = small_log(F(n, 2**k))
    u, v = small_log(2)
    return a + k*u, b + k*v


@cache
def cost(p):
    u, v = small_log(F(2*p, p+1))
    a, b = log_int(p)
    return u/b, v/a


# Endpoints and the three printed bounds in thousandths.
TABLE = (
    (3, 4, 370, 426, 415), (5, 6, 318, 374, 411),
    (7, 12, 288, 307, 359), (13, 22, 242, 264, 329),
    (23, 40, 208, 230, 297), (41, 70, 181, 206, 271),
    (71, 127, 160, 184, 245),
)


def prime(p):
    return p >= 2 and all(p % q for q in range(2, isqrt(p)+1))


def table(rows):
    first = 3
    for a, b, u, v, w in rows:
        check(first == a <= b and prime(a), "range")
        check(1000*cost(a)[1] < u < min(v, w), "upper")
        check(1000*(cost(2*b)[0] + cost(6*b*b)[0]) > v, "sum")
        check(2000*a*cost(2*b)[0] > w*(a+1), "product")
        first = b+1
    check(first == 128, "endpoint")
    check(100*small_log(F(512,257))[0] > 99*small_log(2)[1], "large log")
    check(F(99,100)*min(F(7,8)+F(7,17), F(256,129)*F(7,8)) > F(7,6),
          "large gap")


def height(extra=F(3,10**12)):
    # Upper bounds on residual cost use lower endpoints of spent costs.
    a, b, c, d = (cost(p)[0] for p in (3, 5, 7, 11))
    check(1/(5*b) < F(631,1000), "skip 3")
    check(F(1,3) + (1-a)/(7*c) < F(647,1000), "skip 5")
    check(F(8,15) + (1-a-b)/(11*d) < F(647,1000), "skip 7")
    spent_hi = sum(cost(p)[1] for p in (3,5,7))
    P = 350_000_000_000
    check(F("0.02595032227") < 1-spent_hi <= 1-a-b-c < F("0.02595032228")
          < cost(P)[0], "remaining budget")
    check(F(1,P) < F("2.858e-12") and F(1,P)+2*F("5e-14") < extra, "slack")
    check(F(647,1000) < F(2,3) < F(71,105), "three-prime threshold")
    # sum_{j>K} log(j)/2^j <= sum_{j>K} j/2^j = (K+2)/2^K.
    K = 96
    lo, hi = (sum(log_int(j)[i]/2**j for j in range(2,K+1)) for i in (0,1))
    hi += F(K+2,2**K)
    check(F("0.507833922868438") < lo <= hi < F("0.507833922868439"), "gamma")
    check(hi + F(71,105) + extra < F("1.184024400"), "height")


def digits(n, p):
    while n:
        n, a = divmod(n, p)
        if 2*a >= p:
            return False
    return True


def powers(n, p):
    q = p
    while q <= 2*n:
        if 2*(n % q) >= q:
            return False
        q *= p
    return True


def examples():
    primes = [p for p in range(2,3251) if prime(p)]
    values = {}
    tests = 0
    for n in [*range(1,257),3250]:
        B = comb(2*n,n)
        total = F(0)
        for p in primes:
            if p > max(257,n):
                break
            miss = bool(B % p)
            check(miss == digits(n,p) == powers(n,p), "binomial")
            tests += 1
            if miss and p <= n:
                total += F(1,p)
        values[n] = total
    check(values[3] == F(1,3) and values[10] == F(71,105)
          and values[31] == F(2904968,4032015), "small sums")
    check(values[3250]*10**19 // 1 == 11792429057944813969, "3250")
    for p in primes[1:]:
        if p > 31:
            break
        a = 1
        while p**a <= 4096:
            check(sum(digits(n,p) for n in range(1,p**a)) == ((p+1)//2)**a-1,
                  "digital count")
            a += 1
    return tests


def masks(padding=4):
    # For period 2t and width t+4, full unit cells in any real translate
    # are contained in a cyclic run of min(t+4,2t) cells. An integer
    # translate realizes the full run. Rotate the last run to start at
    # zero, leaving all t rotations of the preceding periodic intersection.
    states = {1}
    maxima = []
    for i in range(1,8):
        t = 2**(i-1)
        keep = (1 << min(2*t,t+padding))-1
        new = set()
        for a in states:
            tiled = a | (a << t) | (a << (2*t))
            for r in range(t):
                b = (tiled >> r) & keep
                check(b.bit_count() <= a.bit_count()+4, "mask growth")
                new.add(b)
        states = new
        maxima.append(max(map(int.bit_count,states)))
    check(maxima == [2,4,8,12,16,20,24], "mask maxima")


def rescaling(sign=-1):
    # Exact perturbed periods and rational phases, including wraparound.
    # Check every full cell intersecting each half-open source interval.
    L = 128
    for i in range(1,8):
        q = 2**i
        for e in (-1,0,1):
            v = q*(1 + F(e,64*L))
            for beta in (F(0),F(1,7),F(1,2),F(19,23)):
                for j in range(ceil(L/v)+1):
                    a, b = max(0,v*(j-beta)), min(L,v*(j-beta+F(1,2)))
                    if a < b:
                        u = q*(j+sign*beta)
                        check(u-2 <= floor(a) and ceil(b) <= u+q//2+2, "phase")


def main():
    table(TABLE)
    height()
    tests = examples()
    masks()
    rescaling()
    reject(lambda: table(TABLE[:-1]), "endpoint")
    reject(lambda: table(((3,4,369,426,415),)+TABLE[1:]), "upper")
    reject(lambda: table(((3,4,370,427,415),)+TABLE[1:]), "sum")
    reject(lambda: table(((3,4,370,426,416),)+TABLE[1:]), "product")
    reject(lambda: height(F("2.9e-12")), "slack")
    reject(lambda: height(F("1e-8")), "height")
    reject(lambda: check(bool(comb(12,6) % 3) == (2*(6 % 3) < 3), "low digit"),
           "low digit")
    reject(lambda: masks(5), "mask growth")
    reject(lambda: rescaling(1), "phase")
    print("PASS: seven rows, cost thresholds, gamma and height")
    print(f"PASS: {tests} binomial comparisons, samples and digital counts")
    print("PASS: shifted masks through depth 7, rescaling samples, 9 negative controls")


if __name__ == "__main__":
    main()

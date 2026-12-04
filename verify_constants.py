"""Verify every numerical inequality in constants.md using exact rationals.

The loss terms L_2, L_3, L_4 are recomputed by exact iterated integration.
All other quantities are bounded with rational brackets for log 2, log 3 and log 5.
"""

from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache


def require(statement, label):
    if not statement:
        raise ArithmeticError(label)


def atanh_log(r, terms):
    """Bracket log((1+r)/(1-r)) = 2 sum r^(2j+1)/(2j+1) for 0 < r < 1."""
    partial = 2 * sum(r**(2*j + 1) / (2*j + 1) for j in range(terms))
    remainder = 2 * r**(2*terms + 1) / (2*terms + 1) / (1 - r**2)
    return partial, partial + remainder


# Exact first-omission loss terms. Write l(x) = log(2/x). Every intermediate
# integrand lies in Q[x^(+-1), l(x)], so L_m is a rational polynomial in log 2.

@lru_cache(maxsize=None)
def tail_integral(k, e):
    """int_y^2 x^k l(x)^e dx as {(k', e'): c}, meaning sum c y^k' l(y)^e'."""
    out = defaultdict(F)
    if k == -1:
        out[(0, e + 1)] += F(1, e + 1)
    elif e == 0:
        out[(0, 0)] += F(2)**(k + 1) / (k + 1)
        out[(k + 1, 0)] -= F(1, k + 1)
    else:
        out[(k + 1, e)] -= F(1, k + 1)
        for key, c in tail_integral(k, e - 1).items():
            out[key] += F(e, k + 1) * c
    return dict(out)


def linear(coefficients):
    return {tuple(int(i == j) for i in range(len(coefficients))): F(c)
            for j, c in enumerate(coefficients) if c}


def combine(p, q, sign=1):
    out = defaultdict(F, p)
    for key, value in q.items():
        out[key] += sign * value
    return {k: v for k, v in out.items() if v}


def multiply(p, q):
    out = defaultdict(F)
    for k1, v1 in p.items():
        for k2, v2 in q.items():
            out[tuple(a + b for a, b in zip(k1, k2))] += v1 * v2
    return {k: v for k, v in out.items() if v}


def loss_polynomial(m):
    """L_m of [OAI, (eq:ref-loss-series)] as {e: coefficient of (log 2)^e}."""
    def a_form(upto):
        """A_upto = x_1 + ... + x_upto + x_upto in the variables x_1, ..., x_m."""
        return linear([1] * (upto - 1) + [2] + [0] * (m - upto))
    top = a_form(m)
    low = {} if m == 1 else ({(0,) * m: F(2)} if m == 2 else a_form(m - 2))
    cube = lambda p: multiply(p, multiply(p, p))
    brace = {k: v / 24 for k, v in combine(cube(top), cube(low), -1).items()}
    if m % 2 == 0:
        brace = combine(brace, {k: v / 2 for k, v in combine(top, low, -1).items()}, -1)
    state = defaultdict(F)
    for exps, c in brace.items():
        exps = [a - 1 for a in exps]
        exps[-1] -= 1
        state[(exps[0], 0, tuple(exps[1:]))] += 2 * c
    for _ in range(m - 1):
        new = defaultdict(F)
        for (k, e, rest), c in state.items():
            for (k2, e2), g in tail_integral(k, e).items():
                new[(k2 + rest[0], e2, rest[1:])] += c * g
        state = new
    result = defaultdict(F)
    for (k, e, _), c in state.items():
        for (_, e2), g in tail_integral(k, e).items():
            result[e2] += c * g
    return {e: v for e, v in result.items() if v}


def upper(poly, lo, hi):
    """Upper bound of sum c_e t^e on [lo, hi] with lo > 0, termwise."""
    return sum(c * (hi if c > 0 else lo)**e for e, c in poly.items())


def main():
    # Logarithms.
    lo, hi = F(69314, 100000), F(69315, 100000)
    log2 = atanh_log(F(1, 3), 6)
    require(F(2, 3) < lo < log2[0] and log2[1] < hi, "log 2 bracket")
    log32 = atanh_log(F(1, 5), 8)
    log54 = atanh_log(F(1, 9), 6)
    log3 = (log2[0] + log32[0], log2[1] + log32[1])
    log5 = (2*log2[0] + log54[0], 2*log2[1] + log54[1])
    require(F(109861, 100000) < log3[0] and log3[1] < F(109862, 100000), "log 3 bracket")
    require(F(160943, 100000) < log5[0] and log5[1] < F(160944, 100000), "log 5 bracket")

    # Loss terms: closed forms recomputed, then bounded on [lo, hi].
    closed = {
        2: {0: F(-35, 36), 1: F(3), 2: F(-1)},
        3: {0: F(623, 432), 1: F(-19, 12), 2: F(1, 3)},
        4: {0: F(-323, 288), 1: F(443, 432), 2: F(71, 72), 3: F(5, 18), 4: F(-1, 12)},
    }
    require(loss_polynomial(1) == {0: F(1)}, "first loss term")
    for m, poly in closed.items():
        require(loss_polynomial(m) == poly, f"closed form of L_{m}")
    loss2, loss3, loss4 = (upper(closed[m], lo, hi) for m in (2, 3, 4))
    require(loss2 < F(626785, 1000000), "second loss term")
    require(loss3 < F(504811, 1000000), "third loss term")
    require(loss4 < F(136329, 1000000), "fourth loss term")

    # Tail m >= 5: OAI's majorant with 1/m replaced by 1/5 (the coefficient of
    # 1/m is positive since log 2 > 2/3), summed with
    # sum_{m>=0} (m+1)^2 t^m/m! = e^t (t^2 + 3t + 1) and e^(log 2) = 2.
    brace = 4 / (5 * lo**2) + 3 / (10 * lo)
    series = 1 + 2*hi - F(5, 2)*lo**2 - F(8, 3)*lo**3 - F(25, 24)*lo**4
    require(series > 0, "tail series is positive")
    loss_tail = brace * series / 2
    require(loss_tail < F(59489, 1000000), "tail of the loss series")
    i_lower = F(8, 3) - 1 - loss2 - loss3 - loss4 - loss_tail
    require(i_lower > F(3392, 10000), "signed integral lower bound")
    decimals = F(626785 + 504811 + 136329 + 59489, 1000000)
    require(F(8, 3) - 1 - decimals > F(339, 1000), "signed integral from the decimal bounds")

    # Euler's constant: gamma <= H_4 - log(9/2), and log(179/100) via r = 79/279.
    log92 = log2[0] + 2*log32[0]
    r = F(79, 279)
    require((1 + r)/(1 - r) == F(179, 100), "logarithmic comparison for Euler's constant")
    require(F(25, 12) - log92 < atanh_log(r, 4)[0], "exp(gamma) < 1.79")

    # Cost mass: M_g <= 2 e^gamma (2 - K).
    k12 = F(16, 3)*log3[0] - F(20, 3)*log2[1] - F(2, 3)
    d3 = F(1, 3) - 2*log2[1] + log3[0]
    d4 = F(1, 4) - log5[1] + 2*log2[0]
    psi23 = 2 - log2[1]
    psi34 = 2 + log2[0] - 2*log3[1]
    require(min(d3, d4, psi23, psi34) > 0, "positive pieces of K")
    k_lower = k12 + d3*psi23 + d4*psi34
    require(k_lower > F(6445, 10000), "deficit K")
    mg_upper = 2 * F(179, 100) * (2 - F(6445, 10000))
    require(mg_upper < F(4853, 1000), "cost mass")

    # Reference margin, retention and the tail of primes.
    q_lower = -F(1, 100) + 2 * F(339, 1000) / F(4853, 1000)
    reference = F(129, 1000)
    require(q_lower > reference, "reference margin")
    retained = (1 - 3*F(1, 200)) * reference
    eventual = F(127, 1000)
    kappa = F(1, 16)
    require(retained > eventual > 2*kappa == F(1, 8), "strict surplus")

    print(f"L2 < {float(loss2):.7f}, L3 < {float(loss3):.7f}, L4 < {float(loss4):.7f}, "
          f"sum_(m>=5) L_m < {float(loss_tail):.7f}")
    print(f"I > {float(i_lower):.7f} > 0.339")
    print(f"K > {float(k_lower):.7f} > 0.6445, M_g < {float(mg_upper):.6f} < 4.853")
    print(f"Q > {float(q_lower):.6f} > {reference}")
    print(f"retained coefficient {retained} > {eventual} > 2*kappa = {2*kappa}")


if __name__ == "__main__":
    main()

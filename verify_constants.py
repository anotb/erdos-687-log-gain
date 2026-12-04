"""Verify every numerical inequality in constants.md using exact rationals."""

from fractions import Fraction as F


def require(statement, label):
    if not statement:
        raise ArithmeticError(label)


def main():
    lo = F(69314, 100000)
    hi = F(69315, 100000)
    log_partial = 2 * sum(F(1, (2*j + 1) * 3**(2*j + 1)) for j in range(6))
    log_remainder = F(2, 13 * 3**13) * F(9, 8)
    require(F(2, 3) < lo < log_partial < log_partial + log_remainder < hi,
            "log(2) bracket")

    loss2 = -F(35, 36) - lo**2 + 3 * hi
    loss3 = F(623, 432) - F(19, 12) * lo + hi**2 / 3
    factor = 3 / (4 * lo**2) + 3 / (8 * lo)
    tail_series = 1 + 2 * hi - F(5, 2) * lo**2 - F(8, 3) * lo**3
    loss_tail = factor * tail_series / 2
    require(loss2 < F(626785, 1000000), "second loss term")
    require(loss3 < F(504811, 1000000), "third loss term")
    require(0 < loss_tail < F(312321, 1000000), "tail of the loss series")
    i_lower = F(8, 3) - 1 - loss2 - loss3 - loss_tail
    require(i_lower > F(2227, 10000), "signed integral lower bound")

    harmonic16 = sum(F(1, j) for j in range(1, 17))
    r = F(17, 57)
    require((1+r)/(1-r) == F(37, 20), "logarithmic comparison for Euler's constant")
    require(harmonic16 - 4*lo < 2*r + 2*r**3/3, "exp(gamma) upper bound")
    q_lower = -F(1, 100) + 2 * F(2227, 10000) / (4 * F(37, 20))
    reference = F(501, 10000)
    require(q_lower > reference, "reference margin")
    survivor = F(5, 8) * reference
    eventual = F(313, 10000)
    kappa = F(1, 64)
    require(survivor > eventual > 2*kappa == F(1, 32), "strict surplus")
    print(f"I > {i_lower} > 2227/10000")
    print(f"Q > {q_lower} > {reference}")
    print(f"liminf survivor coefficient >= {survivor} > {eventual} > {2*kappa}")


if __name__ == "__main__":
    main()

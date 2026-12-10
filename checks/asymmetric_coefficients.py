"""Reproduce Eq. (iid_example) of DM-MAC v9.0.4 with Python's standard library."""
from __future__ import annotations

from itertools import product
from math import cos, erfc, exp, log, log1p, pi, sqrt
from statistics import NormalDist

BITS = tuple(product((0, 1), repeat=2))


def entropy(p: float) -> float:
    return -p * log(p) - (1 - p) * log1p(-p)


def optimizer() -> float:
    slope = 2.5 * (entropy(0.4) - entropy(0.1))
    output_one = 1.0 / (1.0 + exp(slope))
    return (output_one - 0.1) / 0.8


def covariance(rows):
    """Weighted covariance of a finite distribution of two-dimensional values."""
    mean = [sum(prob * vec[i] for prob, vec in rows) for i in range(2)]
    return [[sum(prob * (vec[i] - mean[i]) * (vec[j] - mean[j]) for prob, vec in rows)
             for j in range(2)] for i in range(2)]


def covariance_matrices(t: float):
    xprob = [0.5 * (t if b else 1 - t) for a, b in BITS]
    W = [[((0.1 + 0.3 * b) if a != u else (0.9 - 0.3 * b))
          * (0.1 if b != v else 0.9) for u, v in BITS] for a, b in BITS]
    out = [sum(xprob[x] * W[x][y] for x in range(4)) for y in range(4)]
    dens = [[(log(W[x][y] / ((W[b][y] + W[2 + b][y]) / 2)), log(W[x][y] / out[y]))
             for y in range(4)] for x, (a, b) in enumerate(BITS)]
    rows = [(xprob[x] * W[x][y], dens[x][y]) for x in range(4) for y in range(4)]
    iid = covariance(rows)
    cc = [row[:] for row in iid]
    for coord in (0, 1):
        means = []
        for value in (0, 1):
            xs = [x for x, pair in enumerate(BITS) if pair[coord] == value]
            prob = sum(xprob[x] for x in xs)
            v = [sum(xprob[x] * W[x][y] * dens[x][y][i] for x in xs for y in range(4)) / prob
                 for i in range(2)]
            means.append((prob, v))
        correction = covariance(means)
        cc = [[cc[i][j] - correction[i][j] for j in (0, 1)] for i in (0, 1)]
    return iid, cc


def legendre_nodes(n: int):
    """Gauss-Legendre nodes and weights on [-1,1], using the polynomial recurrence."""
    result = []
    for i in range(1, n // 2 + 1):
        x = cos(pi * (i - 0.25) / (n + 0.5))
        for _ in range(15):
            prev, val = 1.0, x
            for d in range(2, n + 1):
                prev, val = val, ((2*d - 1)*x*val - (d - 1)*prev) / d
            deriv = n * (prev - x*val) / (1 - x*x)
            step = val / deriv
            x -= step
            if abs(step) < 2e-16:
                break
        weight = 2 / ((1 - x*x) * deriv*deriv)
        result.extend(((-x, weight), (x, weight)))
    return result


def gaussian_coefficient(matrix, eps: float, quadrature):
    normal = NormalDist()
    s0, s1 = sqrt(matrix[0][0]), sqrt(matrix[1][1])
    corr = matrix[0][1] / (s0*s1)
    conditional_sd = sqrt(1 - corr*corr)
    upper0, upper1 = s0 * normal.inv_cdf(eps), s1 * normal.inv_cdf(eps)
    # Taking both marginal failure probabilities equal to eps/2 gives a feasible point.
    sum_lower = (s0+s1) * normal.inv_cdf(eps/2)
    lower0 = sum_lower - upper1

    def objective(a):
        low = a / s0
        # The discarded standard normal upper tail at 12 is smaller than 2e-33.
        scale, center = (12 - low)/2, (12 + low)/2
        weights = [(u, w*scale*exp(-u*u/2)/sqrt(2*pi))
                   for x, w in quadrature for u in [center + scale*x]]

        def feasible(b):
            return sum(w * (erfc((b/s1-corr*u)/(conditional_sd*sqrt(2)))/2)
                       for u, w in weights) >= 1-eps

        lo, hi = sum_lower - a - 1, upper1
        while not feasible(lo):
            lo = 2*lo - abs(upper1) - 1
        for _ in range(55):
            mid = (lo+hi)/2
            if feasible(mid):
                lo = mid
            else:
                hi = mid
        return (a+lo)/2

    # The Gaussian orthant probability is log-concave. Its feasible set is
    # convex, hence this one-dimensional upper-boundary objective is concave.
    lo, hi = lower0, upper0
    for _ in range(65):
        left, right = (2*lo+hi)/3, (lo+2*hi)/3
        if objective(left) >= objective(right):
            hi = right
        else:
            lo = left
    return objective((lo+hi)/2)


def main():
    t = optimizer()
    iid, cc = covariance_matrices(t)
    print(f"P2(1) = {t:.12f}")
    low_order, high_order = legendre_nodes(48), legendre_nodes(80)
    expected = {0.1: (-1.102, -1.061), 0.9: (0.622, 0.647)}
    for eps, rounded in expected.items():
        coeffs = tuple(gaussian_coefficient(m, eps, high_order) for m in (iid, cc))
        cross = tuple(gaussian_coefficient(m, eps, low_order) for m in (iid, cc))
        if max(abs(x-y) for x, y in zip(coeffs, cross)) > 2e-8:
            raise ArithmeticError("Quadrature orders disagree.")
        if tuple(round(x, 3) for x in coeffs) != rounded:
            raise ArithmeticError("Rounded coefficients differ from the manuscript.")
        print(f"epsilon = {eps:.1f}   IID = {coeffs[0]:.9f}   CC = {coeffs[1]:.9f}")


if __name__ == "__main__":
    main()


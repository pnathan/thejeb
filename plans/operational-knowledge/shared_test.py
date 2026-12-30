"""Small exact-arithmetic tests for the proposed sharpness construction.

This checks selected finite models, not the universal conjecture. Only the
entropy calculation uses floating-point arithmetic.
"""
from fractions import Fraction as F
from itertools import product
from math import log, sqrt


def entropy(p):
    return -sum(float(t) * log(float(t)) for t in p)


def experiment(r, count):
    labels = list(product([-1, 1], repeat=r))
    n = len(labels)
    h = F(1, 2 * count)
    offsets = [-F(1, 4) + (k + F(1, 2)) * h for k in range(count)]
    # Difference between two admissible rewards. Break zero ties symmetrically.
    g = [(sum(b) > 0) - (sum(b) < 0) for b in labels]
    assert sum(g) == 0
    score, defect = F(0), 0.0
    for j in range(r):
        for k in range(r):
            assert sum(b[j] * b[k] for b in labels) == n * (j == k)
        for t in offsets:
            def row(x):
                return [(1 + x * b[j]) / n for b in labels]

            q, lo, hi = row(t), row(t - h), row(t + h)
            assert min(lo + hi) > 0 and sum(q) == sum(lo) == sum(hi) == 1
            assert all(1 <= 2*n*p and n*p <= 2 for p in q)
            assert all(2*p == l + u for p, l, u in zip(q, lo, hi))

            def win(prob):
                return max(F(0), sum(x*y for x, y in zip(g, prob)))

            score += (win(lo) + win(hi)) / 2 - win(q)
            defect += entropy(q) - (entropy(lo) + entropy(hi)) / 2
    score /= count*r
    defect /= count*r
    assert score == h*h * sum(abs(sum(b)) for b in labels) / (n*r)
    assert score*score <= defect/2 + 1e-14
    return float(h), defect, float(score), sqrt(r)*float(score)/defect


if __name__ == '__main__':
    print("rank cells_per_axis shift defect payoff_gain sqrt_rank_gain_over_defect")
    for r in [1, 2, 4, 8]:
        for count in [4, 8, 16]:
            print(r, count, *(f"{x:.8g}" for x in experiment(r, count)))

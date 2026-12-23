"""Audit the factor-pair upper bound against an independent prime-first count."""
import csv
from math import isqrt
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent


def load(filename):
    table = {}
    with (HERE / filename).open(newline="") as f:
        for values in csv.DictReader(f):
            row = {k: int(v) for k, v in values.items()}
            x, q = row.pop("X"), row.pop("q")
            assert q not in table.setdefault(x, {})
            table[x][q] = row
    return table


def budget(n):
    """Minimize the size-only bound for E, not the rejection count."""
    best = n ** 3 + 1
    d = 1
    while d ** 3 < best:
        k = (isqrt(n) // (d + 1)).bit_length()
        assert n < (d + 1) ** 2 * 4 ** k
        value = d ** 3 + k * n // d
        if value < best:
            best, divisor, exponent = value, d, k
        d += 1
    return best, divisor, exponent


def report():
    assert __debug__, "Run without -O to check the inequalities"
    pairs, direct = load("by-factor.csv"), load("by-factor-check.csv")
    with (HERE / "two-base.csv").open(newline="") as f:
        ref = {int(row["X"]): row for row in csv.DictReader(f)
               if row["eligible_rule"] == "atMostTwo"}
    assert pairs.keys() == direct.keys() == ref.keys()
    for x in sorted(pairs):
        n = 2 * x + 2
        e = int(ref[x]["all_exceptions_through_2X_plus_2"])
        bound, d, j = budget(n)
        assert e <= bound
        p, v = pairs[x], direct[x]
        assert set(v).difference({0}) <= p.keys() and 0 not in p
        twins = v[0]["eligible"]
        assert twins == v[0]["passed"] == int(ref[x]["direct_twins"])
        for q, row in p.items():
            a = v.get(q, {})
            assert a.get("failed", 0) <= row["fail_upper"] <= row["all_products_upper"]
            assert a.get("eligible", 0) <= row["all_products_upper"]
            assert (row["products"] >= row["fail_cube"] >= row["fail_cube_nonsquare"]
                    >= row["fail_cube_nonsquare_base2"] >= row["fail_upper"])
        previous = -bound
        for k in (0, 8, 5, 4, 3):
            def keep(q):
                return q == 0 or k == 0 or q ** k > n

            def tally(data, key):
                return sum(a[key] for q, a in data.items() if keep(q))

            pool = tally(v, "eligible")
            rejected = tally(v, "failed")
            upper = tally(p, "fail_upper")
            products = tally(p, "all_products_upper")
            floor = pool - products
            assert pool == rejected + tally(v, "passed")
            if k == 0:
                assert pool == int(ref[x]["pool"])
                assert pool - rejected == int(ref[x]["passed_both"])
            assert 0 <= upper - rejected <= twins - floor <= e
            assert previous <= floor <= twins
            previous = floor
            yield (x, k, pool, rejected, upper, upper - rejected, products,
                   floor, twins, twins - floor, e, bound, d, j)


if __name__ == "__main__":
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow("X cutoff_exponent eligible rejected upper excess products_upper "
                    "twin_lower twins extra_predecessors actual_E budget_E D K".split())
    writer.writerows(report())

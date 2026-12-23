"""Compare like-for-like counts and validate every prefix of the new sieve."""
from csv import DictReader, writer
from math import isqrt
from pathlib import Path
import sys
from failure_summary import report

ROOT = Path(__file__).resolve().parent


def rows(name):
    with (ROOT / name).open(newline="") as src:
        yield from DictReader(src)


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def compare():
    assert __debug__, "Run without -O to check the inequalities"
    baseline = {int(r["X"]): int(r["certified_finite_lower_bound"])
                for r in rows("two-base.csv") if r["eligible_rule"] == "atMostTwo"}
    groups = {x: [] for x in baseline}
    for row in rows("refinement.csv"):
        groups[int(row["X"])].append(tuple(int(row[k])
            for k in ("last_base", "upper", "products_upper")))
    for row in report():
        x, cutoff, pool, failed, old_cap, _, old_products, old_floor, twins = row[:9]
        if cutoff:
            continue
        data = groups.pop(x)
        end = data[-1][0]
        assert [b for b, _, _ in data] == [b for b in range(3, end + 1) if prime(b)]
        assert end ** 3 >= 2 * x and data[-2][0] ** 3 < 2 * x
        assert data[0][1:] == (old_cap, old_products)
        prev_cap, prev_full = old_cap, old_products
        first = None
        for b, cap, full in data:
            assert failed <= cap <= prev_cap
            assert pool - twins <= full <= prev_full
            assert 0 <= cap - failed <= full - (pool - twins)
            assert 0 <= prev_cap - cap <= prev_full - full
            if full == pool - twins and first is None:
                first = b
            prev_cap, prev_full = cap, full
        assert first is not None and prev_cap == failed and pool - prev_full == twins
        cap13, full13 = next((r, t) for b, r, t in data if b == 13)
        yield (x, pool, old_cap, cap13, failed, baseline[x], old_floor, pool - full13,
               twins, first, end, pool - prev_full)
    assert not groups


if __name__ == "__main__":
    out = writer(sys.stdout, lineterminator="\n")
    out.writerow("X pool upper_through_3 upper_through_13 actual_rejected earlier_twin_lower "
                 "twin_lower_through_3 twin_lower_through_13 actual_twins first_exact_prefix "
                 "guaranteed_last_base twin_lower_guaranteed_prefix".split())
    out.writerows(compare())

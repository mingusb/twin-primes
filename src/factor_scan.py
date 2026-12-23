"""Exact factor split and check against the previous census. No floating point cutoffs."""
from array import array
from pathlib import Path
import csv
from turn_scan import least_factors, trial


def crosscheck(x):
    out = [0] * 4
    for p in range(x+1, 2*x+1):
        if len(trial(p)) != 1:
            continue
        fs = trial(p+2)
        if fs[0]**4 <= 2*x+2:
            continue
        if len(fs) == 1:
            out[0] += 1
        elif len(fs) == 2:
            q, r = fs
            out[1 if r**100 <= q**100 * (p+2) else 2] += 1
        else:
            assert len(fs) == 3
            out[3] += 1
    return out


def census(n=10_000_000):
    with Path(__file__).with_name("turn.csv").open() as f:
        known = {int(row["X"]): tuple(int(row[c]) for c in ["twins", "two", "three"])
                 for row in csv.DictReader(s for s in f if not s.startswith("#"))}
    fac = least_factors(2*n+2)
    diff = [array("i", [0]) * (n+2) for _ in range(4)]
    for p in range(2, 2*n+1):
        if fac[p]:
            continue
        v = p+2
        q = fac[v] or v
        start = (p+1)//2
        stop = min(p-1, n, (q**4 - 3)//2)
        if start > stop:
            continue
        if v == q:
            column = 0
        elif fac[v//q] == 0:
            column = 1 if v**99 <= q**200 else 2
        else:
            column = 3
        diff[column][start] += 1
        diff[column][stop+1] -= 1
    del fac
    twins = near = far = three = fails = last_failure = 0
    print("X,twins,close_products,far_products,three,pool,at_most_72_percent_far")
    for x in range(1, n+1):
        twins += diff[0][x]
        near += diff[1][x]
        far += diff[2][x]
        three += diff[3][x]
        pool = twins + near + far
        if x in known:
            assert (twins, near+far, three) == known[x]
        if x <= 512 or x in (997,1234,9876):
            assert crosscheck(x) == [twins,near,far,three]
        hit = 100*far <= 72*pool
        if not hit:
            fails += 1
            last_failure = x
        if x in known or not hit:
            print(x,twins,near,far,three,pool,int(hit),sep=",")
    print("# endpoints checked, failures, last failure", n, fails, last_failure)


if __name__ == "__main__":
    census()

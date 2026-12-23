"""Create a rounded Gram certificate from the printed Song--Yue matrices.

Run with the hash-pinned PDF and redirect stdout to GramTables.lean.
The factors are witnesses only. GramSpec checks them using integers.
"""
from decimal import Decimal as D, localcontext
from pathlib import Path
import sys

root = Path(__file__).resolve().parents[1]
source = root / "src" if (root / "src").is_dir() else root
sys.path.insert(0, str(source / "sieve154"))
from tables import read, matrix

N = 96


def factors(m):
    with localcontext() as ctx:
        ctx.prec = 56
        ell = []
        for i in range(N):
            r = []
            for j in range(i):
                u = sum(x*y for x, y in zip(r, ell[j]))
                r.append((D(m[i][j])-u)/ell[j][j])
            r.append((D(m[i][i]-3000)-sum(x*x for x in r)).sqrt())
            ell.append(r)
        a = [[int((x*10**8).to_integral_value()) for x in r] for r in ell]
    for i, r in enumerate(a):
        for j, t in enumerate(a):
            residual = (m[i][j]-3000*(i == j))*10**16 - sum(x*y for x,y in zip(r,t))
            assert abs(residual) <= 5*10**16
    return a


def emit(name, rows):
    for i, row in enumerate(rows):
        print(f"def {name}{i} : Row := [" + ",".join(map(str,row)) + "]")
    print(f"def {name} (i : ℕ) := (["
          + ",".join(name+str(i) for i in range(len(rows))) + "][i]?).getD []\n")


def main(text):
    m = matrix(text,"M",98,1)
    s = matrix(text,"S",48,-1)
    print("""import GramSpec
/-! The symmetric and skew matrices from Song--Yue (3.1000)
and two integer witnesses produced by sieve_forms.py. -/
namespace PrimeWindows.Gap.Form
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
""")
    emit("original",m)
    emit("sk",s)
    for use, coeff in enumerate([(1313748015995,-431575693772,151058326153),
                                 (10**14+3781761672,51204396354,754561247393-10**14)]):
        a,b,c = coeff
        r = [row[:N] for row in m[:N]]
        r[0][0] -= a
        r[48][0] -= b
        r[0][48] -= b
        r[48][48] -= c
        if use:
            for i in range(48):
                for j in range(48):
                    r[i][j+48] -= s[i][j]
                    r[j+48][i] -= s[i][j]
        emit("L1_" if use else "L0_", factors(r))
    print("end PrimeWindows.Gap.Form")


if __name__ == "__main__":
    main(read(sys.argv[1]))

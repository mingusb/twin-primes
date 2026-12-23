"""Regenerate the exact integer transcript of Song--Yue A.20.

Usage: python3 a20.py PATH_TO_PDF > TableDigits.lean
The imported reader checks the SHA-256 of the December 14 PDF.
"""
from decimal import Decimal
from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parents[1]
src = root / "src" if (root / "src").is_dir() else root
sys.path.insert(0, str(src / "sieve154"))
from tables import read


def encode(x):
    s, d, e = Decimal(x).as_tuple()
    assert -36 <= e <= 0
    return f"({(-1)**s * int(''.join(map(str,d)))},{-e})"


def collect(text):
    rows = {}
    for f, n, w, data in re.findall(
            r"^ *X([12]) +(\d+) +([ab]) +([-+e0-9. ]+) *$", text, re.M):
        key = int(f), int(n), w
        assert key not in rows and len(data.split()) == (3 if w == "a" else 2)
        rows[key] = data.split()
    assert len(rows) == 504
    for f in (1, 2):
        for n in range(126):
            vals = rows[f, n, "a"] + rows[f, n, "b"]
            assert Decimal(vals[-1]).as_tuple().exponent >= -23
            yield "  ⟨" + ",".join(map(encode, vals)) + "⟩"


if __name__ == "__main__":
    print("""import GapOutward
/-! Song--Yue A.20. Each pair (n,k) means the printed decimal n/10^k.
Regenerate with a20.py. The two blocks are X1 and X2 in increasing p. -/
namespace PrimeWindows.Gap.A20

abbrev DecimalEntry := ℤ × ℕ
structure Printed where
  center : DecimalEntry
  site : DecimalEntry
  radial : DecimalEntry
  arithmetic : DecimalEntry
  absolute : DecimalEntry

def raw : List Printed := [""")
    print(",\n".join(collect(read(sys.argv[1]))) + "]\n\nend PrimeWindows.Gap.A20")

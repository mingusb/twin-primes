"""Verify the arithmetic assertions in README.md. Run with python3 -B verify.py."""
from fractions import Fraction as Fr
from math import factorial

import baseline
import gain


def log_upper(b):
    """Upper bound for log(1/b) from the positive atanh series."""
    assert 0 < b <= 1
    z = (1 - b) / (1 + b)
    m = 80
    return 2 * (sum(z**(2*i+1)/(2*i+1) for i in range(m))
                + z**(2*m+1)/((2*m+1)*(1-z*z)))


def main():
    if not __debug__:
        raise RuntimeError("Assertions are required. Disable Python optimization.")
    assert log_upper(Fr(1, 100)) < Fr(24, 5)
    initial_error = Fr(500 * (1 + 5 + 12) * 2, 90 * factorial(89))
    assert initial_error < Fr(1, 10**12)
    base = baseline.run()
    delta = gain.integral()
    assert base < Fr("3.265636119")
    assert delta > Fr("0.0196025416")
    K = Fr("3.246034")
    assert base - delta + initial_error < K
    print("Certified switched coefficient <", K)
    # Li, Mathematical Reports 28 (78), 2026, Theorem 1.3.
    C = Fr("1.2759")
    for b, margin in [("0.75", "0.342074"), ("0.675", "0.0000703"),
                      ("0.67499", "0.0000223"), ("0.674986", "0.0000030")]:
        assert C - K * log_upper(Fr(b)) > Fr(margin)
        print("a = 1." + b.split(".")[1], "liminf >", margin)


if __name__ == "__main__":
    main()

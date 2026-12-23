"""Find the next admissible pattern contradicting a proposed set of recurring sizes.

Discovery only. Uses PySAT, tested with python-sat 1.9.dev27 and CaDiCaL.
The Lean output checks a positive witness independently of both solvers.
A negative result certifies nothing about primes.
"""
import argparse
import json
import sys
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from spectrum import PRIMES, read_proofs, minimum


def seek(limit, reject):
    # Translate the first mark to zero. Admissibility mod 2 forces all marks even.
    # Omitting a nonzero residue for each odd prime up to 34 suffices.
    pool = IDPool()
    label = pool.id
    chosen = [a for a in range(0, limit+1, 2) if a not in reject]
    with Solver(name="cadical195") as solver:
        solver.add_clause([label(0)])
        for p in PRIMES[1:]:
            omit = [label((p, j)) for j in range(p)]
            solver.add_clause(omit)
            for x in chosen:
                solver.add_clause([-label(x), -omit[x % p]])
        for x in chosen:
            for y in chosen:
                if y >= x:
                    break
                if x-y in reject:
                    solver.add_clause([-label(x), -label(y)])
        if len(chosen) < 34:
            return
        solver.append_formula(CardEnc.atleast(
            [label(i) for i in chosen], 34, vpool=pool, encoding=EncType.seqcounter).clauses)
        winner = None
        while solver.solve():
            yes = set(solver.get_model())
            winner = [a for a in chosen if label(a) in yes][:34]
            for a in chosen:
                if a >= winner[-1]:
                    solver.add_clause([-label(a)])
        if winner is None:
            return
        assert len(winner) == 34 and winner[0] == 0
        assert all(len({a % p for a in winner}) < p for p in PRIMES)
        edge = sorted({a-b for a in winner for b in winner if a-b >= 156})
        assert set(edge).isdisjoint(reject)
        return winner, edge


def lean(marks, edge):
    raw = json.dumps(marks, separators=(',', ':'))
    row = json.dumps(edge, separators=(',', ':'))
    return f"""import GapSpectrum

open PrimeWindows.Gap
set_option maxHeartbeats 3200000 in
theorem newCandidate : Witness {marks[-1]} {row} := by
  refine ⟨({raw} : List ℕ).toFinset,
    by decide +kernel, lift_check _ (by decide +kernel), by decide +kernel⟩

#print axioms newCandidate"""


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--through', type=int, default=208)
    ap.add_argument('--avoid', type=int, nargs='+')
    ap.add_argument('--lean', action='store_true')
    args = ap.parse_args()
    if not 156 <= args.through < 312:
        ap.error('the two-hit test requires diameter between 156 and 311')
    rules, _ = read_proofs()
    chosen = [r for r in rules if max(r) <= args.through]
    reject = set(args.avoid or minimum(chosen))
    if any(d < 156 or d % 2 for d in reject):
        ap.error('the proposed sizes must be even and at least 156')
    result = seek(args.through, reject)
    if result is None:
        print("No witness found in this search. No Lean theorem was emitted.", file=sys.stderr)
        return 1
    marks, row = result
    if args.lean:
        print(lean(marks, row))
    else:
        print(json.dumps(dict(avoid=sorted(reject), marks=marks, long_differences=row,
                              remaining_example=minimum([*chosen, tuple(row)])), indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())

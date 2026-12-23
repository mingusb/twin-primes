module
public import GapLabelFlow

@[expose] public section


/-! Variable multiplicities enter the isolated pair test. Each K is
fixed before the interval is chosen. The upper bound still needs a
pointwise price, the sample estimates, and the mass comparison. -/
namespace PrimeWindows.Gap.Flanks
open Guard Finset Classical Bare Progression Bands Benchmark ShiftTransfer ShiftTest SieveKit
noncomputable section
variable {H : Finset ℕ} {z : Trial H} {Z R M x a K : ℕ} {p : Policy} {δ ε : ℝ}

def ceiling (T P V : ℝ) (K x R : ℕ) (rough : ℝ) :=
  min (repeatRoom T P V K) (min (seats x R : ℝ) rough)

theorem stacked (r : Measured p δ ε x) (h : Right.Multiplicity x 1000000 K)
    (fit : Fit H) (sub : z.s ⊆ band x) (modulo : ∀ n ∈ z.s, n%qstep = a)
    (hz : 1 < Z) (cut : Z^280 ≤ M) (large : 3 ≤ x)
    (v : Table x) (u : Bounds ((primes x).card:ℝ))
    (t : Bounds ((near 1000000 x).card:ℝ)) (wide : 156 ≤ R)
    {B : ℝ} (pos : 0 ≤ B) (cap : ∀ n ∈ starts z Z R, z.ρ n*z.y n^2 ≤ B) :
    charge z Z R ≤ min (paid z)
      (B * ceiling t.hi u.hi v.twins.lo K x R (cost34 (room x) Z M)) := by
  have sub' : starts z Z R ⊆ z.s := filter_subset _ _
  have k (n) (w : n ∈ starts z Z R) := (mem_filter.mp w).2.2
  have m := r.copies h (sub'.trans sub) (fun n hn => modulo n (sub' hn))
    (B:=1) (f:=fun _ => 1) zero_le_one (fun _ _ => le_rfl) large v u t
  rw [same _ k,one_mul] at m
  have b := mark_cap fit (sub'.trans sub) (fun n hn => modulo n (sub' hn)) hz cut
    (fun _ hn => (mem_filter.mp hn).2.1)
  have c : ((starts z Z R).card:ℝ) ≤ ceiling t.hi u.hi v.twins.lo K x R
      (cost34 (room x) Z M) :=
    le_min m (le_min (by exact_mod_cast capacity (sub'.trans sub) k wide) b)
  refine le_min (cheaper ..) ?_
  rw [mul_comm B]
  exact (price_bad (ρ:=z.ρ) (d:=z.y) cap).trans (mul_le_mul_of_nonneg_right c pos)

theorem solve_copies (src : LocalScores) (fit : Fit H)
    (policy : Policy) (d : 0 < δ) (e : 0 < ε) (K : ℕ)
    (supply : ∀ k, ∃ x ≥ k, Measured policy δ ε x → Right.Multiplicity x 1000000 K →
      ∃ (z : Trial H) (Z R : ℕ), Nonempty (Witness z Z R) ∧
      z.s ⊆ band x ∧ charge z Z R ≤ Schur.newMass) : RecursWithin 154 := by
  by_contra y
  apply y
  apply solve src fit policy d e
  intro k
  obtain ⟨u,r⟩ := Right.every_fixed src y 1000000 K
  obtain ⟨x,l,w⟩ := supply (k+u)
  exact ⟨x,by omega,fun m => w m (r x (by omega))⟩

#print axioms stacked
#print axioms solve_copies
end
end PrimeWindows.Gap.Flanks

module
public import ConductorSum

@[expose] public section


namespace PrimeWindows.Brun.Pole.Gu
open Real Set MeasureTheory Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600

attribute [local irreducible] common brun partialSum

theorem unit_compare (N p q : ℕ) :
    wheel p q*form (blocks N) (range N) (base (log p)) (mainEntry p q) extraEntry (diag p) ≤
    8*budgetN N := by
  have nn : 0 ≤ budgetN N := by unfold budgetN; positivity
  exact (mul_le_mul_of_nonneg_left (form_small N p q) (wheel_nonneg ..)).trans
    (mul_le_mul_of_nonneg_right (wheel_le ..) nn)

theorem convergent (b : ℝ) (N : ℕ) : Summable (sieve b N) := by
  apply ((sums b).mul_right (8*budgetN N + 8*budgetN N)).of_nonneg_of_le
  · intro p
    exact (base_nonneg b N p).trans (under ..)
  intro p
  unfold sieve full
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add (unit_compare ..) (unit_compare ..))
    (scalar_nonneg ..)

def Transform (b : ℝ) := ∀ N, Spectral b (∑' p, sieve b N p)
theorem tail {b : ℝ} (hb : minB ≤ b) (hg : Lower b) (hx : Transform b) :
    common ≤ 0.23443714806741 :=
  from_sieve hb hg (convergent b) hx

open Running Endpoint Table19 PrimeWindows.checks
theorem brun_price {b : ℝ} (hb : minB ≤ b) (hg : Lower b) (hx : Transform b)
    (p : Prefix17) (x : Census (PrimeWindows.Brun.expand dFull0)) (y : Census (PrimeWindows.Brun.expand dFull1)) :
    brun < 2.07599611359636 ∧ (Positions → brun < 2.07599610901016) := by
  have bound := tail hb hg hx
  have bnd := liable (Extra.accurate x).2 (Extra.accurate y).2
    (show highStart from p.2.trans (by norm_num)) bound
  refine ⟨bnd.2.2.2.2 (by norm_num),?_⟩
  intro v
  linarith only [tighter p v x y,bound]

#print axioms convergent
#print axioms tail
#print axioms brun_price
end
end PrimeWindows.Brun.Pole.Gu

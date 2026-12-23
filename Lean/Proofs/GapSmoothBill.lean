module
public import GapWheelJoint

@[expose] public section


/-! Price the smooth approximation already carried by Witness. No
pointwise bound on the original square is needed. -/
namespace PrimeWindows.Gap.Flanks
open Finset Classical Bare Guard Progression
noncomputable section
variable {H : Finset ℕ} {z : Trial H} {Z R : ℕ}

def smoothBudget : ℝ := 0.00002455698565

theorem compare_squares {S : Finset ℕ} (sub : S ⊆ z.s) (g : ℕ → ℝ) :
    18730 * energy S z.ρ z.y ≤ 18731 * energy S z.ρ g +
      (18730*18731) * energy S z.ρ (fun n => z.y n-g n) := by
  unfold energy
  rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun n h => by
    nlinarith only [mul_nonneg (z.measure n (sub h))
      (sq_nonneg (18731*g n-18730*z.y n))]

theorem Witness.from_count (w : Witness z Z R) {C : ℝ}
    (upper : ((starts z Z R).card : ℝ) ≤ C) (fee : w.U * C ≤ smoothBudget) :
    charge z Z R ≤ Schur.newMass := by
  let S := starts z Z R
  have sub : S ⊆ z.s := filter_subset _ _
  have split : energy (S ∩ w.B) z.ρ w.g + energy (S \ w.B) z.ρ w.g =
      energy S z.ρ w.g := sum_inter_add_sum_sdiff ..
  have a := (energy_mono (fun n h => z.measure n (w.incl h))
    (inter_subset_right (s₁:=S)) w.g).trans w.small
  have m : energy (S \ w.B) z.ρ w.g ≤ smoothBudget := by
    have p := price_bad (ρ:=z.ρ) (d:=w.g) (s:=S \ w.B)
      (fun n h => w.cap n (sub (mem_sdiff.mp h).1) (mem_sdiff.mp h).2)
    have size : ((S \ w.B).card:ℝ) ≤ C :=
      le_trans (by exact_mod_cast card_le_card (sdiff_subset (s:=S) (t:=w.B))) upper
    exact p.trans ((mul_le_mul_of_nonneg_right size w.pos).trans
      ((mul_comm C w.U).le.trans fee))
  have e := (energy_mono z.measure sub (fun n => z.y n-w.g n)).trans w.approx
  change energy S z.ρ z.y ≤ Schur.newMass
  unfold tol at a e
  unfold smoothBudget at m
  unfold Schur.newMass
  linarith only [compare_squares sub w.g,split,a,m,e]

#print axioms Witness.from_count
end
end PrimeWindows.Gap.Flanks

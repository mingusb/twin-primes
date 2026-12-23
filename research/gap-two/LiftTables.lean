import LiftEnvelope

namespace GapTwo.Lift
open Strip Filter Finset Real Classical
noncomputable section

theorem odd_cell {y r u R P : ℝ} {d X : ℕ}
    (a : 0 ≤ r) (b : r ≤ R) (c : R ≤ 1/2)
    (p : ((primes X).card:ℝ) ≤ P) (e : |y - estimate (2*d+1) r X| ≤ u) :
    y-u ≤ ((Soft.twins X).card:ℝ) ∧
    ((Soft.twins X).card:ℝ) ≤ (y+u+miss (2*d+1) R * P)/(1+miss (2*d+1) R) := by
  have t := caps a b c p (2*d+1)
  rw [←difference] at t
  have g : 0 ≤ R := a.trans b
  have m : 0 ≤ miss (2*d+1) R := by unfold miss;positivity
  rw [le_div_iff₀ (by positivity)]
  obtain ⟨l,h⟩ := abs_le.mp e
  constructor <;> linarith only [t.1,t.2,l,h]

theorem even_cell {y r u R P : ℝ} {d X : ℕ}
    (a : 0 ≤ r) (b : r ≤ R) (c : R ≤ 1/2)
    (p : ((primes X).card:ℝ) ≤ P) (e : |y - estimate (2*d) r X| ≤ u) :
    (y-u-miss (2*d) R * P)/(1-miss (2*d) R) ≤ ((Soft.twins X).card:ℝ) ∧
    ((Soft.twins X).card:ℝ) ≤ y+u := by
  have t := caps a b c p (2*d)
  rw [←even] at t
  have g : 0 ≤ R := a.trans b
  have m : miss (2*d) R < 1 := by
    rw [miss,div_lt_one (by positivity)]
    exact lt_of_lt_of_le (pow_lt_one₀ g (by linarith only [c]) (by omega))
      (one_le_pow₀ (by norm_num))
  rw [div_le_iff₀ (sub_pos.mpr m)]
  obtain ⟨l,h⟩ := abs_le.mp e
  constructor <;> linarith only [t.1,t.2,l,h]

#print axioms even_cell
#print axioms odd_cell
end
end GapTwo.Lift

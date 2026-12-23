module
public import ConductorAtoms
public import ConductorDecay

@[expose] public section


namespace PrimeWindows.Brun.Pole.Gu
open Real Set MeasureTheory Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600

open scoped Classical

def base (v : ℝ) (d : ℕ) : ℝ := if factorsOf d then exp (-(d:ℝ)/z v) else 0
def term (v : ℝ) (f : ℕ → ℝ) (d : ℕ) := base v d * value f d
def G (v : ℝ) (f : ℕ → ℝ) := ∑' d, term v f d

theorem tame (v : ℝ) (d : ℕ) :
    0 ≤ base v d ∧ base v d ≤ r0 v ^ d * r0 v ^ d := by
  have a : r0 v ^ d * r0 v ^ d = exp (-(d:ℝ)/z v) := by
    unfold r0
    rw [← exp_nat_mul, ← exp_add]
    congr 1
    ring
  rw [a]
  unfold base
  split
  · exact ⟨(exp_pos _).le,le_rfl⟩
  · exact ⟨le_rfl,(exp_pos _).le⟩

theorem norm_estimate (v : ℝ) (f : ℕ → ℝ)
    (h : ∀ l : ℕ, 2 < l → |f l| ≤ 1) (d : ℕ) :
    ‖term v f d‖ ≤ base v d := by
  obtain ⟨c,_⟩ := tame v d
  rw [Real.norm_eq_abs,term,abs_mul,abs_of_nonneg c]
  exact mul_le_of_le_one_right c (absval d h)

theorem converges (v : ℝ) (f : ℕ → ℝ)
    (h : ∀ l : ℕ, 2 < l → |f l| ≤ 1) : Summable (term v f) := by
  apply Summable.of_norm_bounded (summable_geometric_of_lt_one (r0p v).le (r0s v))
  intro d
  have k := r0p v
  exact (norm_estimate v f h d).trans ((tame v d).2.trans
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀ k.le (r0s v).le)))

theorem diff {p q d : ℕ} {v : ℝ} (a : Nat.Prime p) (b : Nat.Prime q)
    (h : p ≤ q+2) (hv : V ≤ v) (eq : exp v = p) :
    term v uniform d - term v (ratio p q) d ≤ 2*exp (-(v+40))*r0 v ^ d := by
  have k := r0p v
  by_cases u : d < p ∧ d < q
  · rw [term,term,close a b u.1 u.2,sub_self]
    positivity
  have he : exp v ≤ (d:ℝ)+2 := by rw [eq]; exact_mod_cast (by omega : p ≤ d+2)
  have er : r0 v ^ d ≤ exp (-(v+40)) := by
    rw [r0,← exp_nat_mul,exp_le_exp]
    rw [← mul_div_assoc,mul_neg,mul_one,neg_div]
    exact neg_le_neg (rare hv he)
  have ub := norm_estimate v uniform size d
  have ub' := norm_estimate v (ratio p q) (fun _ => ratio_abs p q) d
  rw [Real.norm_eq_abs] at ub ub'
  calc
    _ ≤ 2 * base v d := by linarith only [(abs_le.mp ub).2,(abs_le.mp ub').1]
    _ ≤ 2 * (exp (-(v+40))*r0 v ^ d) :=
      mul_le_mul_of_nonneg_left ((tame v d).2.trans (mul_le_mul_of_nonneg_right er
        (by positivity))) (by norm_num)
    _ = _ := by ring

theorem transfer {p q : ℕ} {b v : ℝ} (a : Nat.Prime p) (c : Nat.Prime q)
    (h : p ≤ q+2) (hv : V ≤ v) (eq : exp v = p) (hb : minB ≤ b) :
    G v uniform - leak*b*exp (-(v-V)/8) ≤ G v (ratio p q) := by
  have u := (converges v uniform size).hasSum
  have w := (converges v (ratio p q) (fun _ => ratio_abs p q)).hasSum
  have t := (hasSum_geometric_of_lt_one (r0p v).le (r0s v)).mul_left (2*exp (-(v+40)))
  rw [sub_le_comm]
  exact (hasSum_le (fun i => diff a c h hv eq (d:=i)) (u.sub w) t).trans (total_tail hb hv)

#print axioms transfer
end
end PrimeWindows.Brun.Pole.Gu

module
public import FactorOverlap

@[expose] public section


/-! Choose real parameters, then round cutoffs in the direction
required for the four estimates. -/
namespace SingleBase.Pom
open Finset Real
noncomputable section

open ShiftTransfer SieveKit

/-- A base may have many more bits than N. -/
def bitRange (x : ℝ) := exp ((log x/(512*log (log x)))^2)

theorem grow {u R : ℝ} (h : 4096 ≤ u) (k : 4*R ≤ u) :
    exp u * R ≤ (exp u/(512*u))^2 := by
  have hu : 0 < u := by linarith
  rw [div_pow]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [sq (exp u),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (exp_pos u).le
  linarith only [reserve (show 2048 ≤ u by linarith),
    mul_le_mul_of_nonneg_right k (sq_nonneg u)]

theorem width {u : ℝ} (h : 4096 ≤ u) :
    exp u ≤ (exp u/(512*u))^2 := by
  simpa only [mul_one] using grow (R:=1) h (by linarith)

theorem round_j {N A : ℕ} {u : ℝ} (h : 4096 ≤ u) (eq : (N:ℝ) = exp (exp u))
    (an : (A:ℝ) ≤ bitRange N) :
    ∃ j : ℕ, N ≤ 2^j ∧ A ≤ 2^j ∧
      (j:ℝ) ≤ (exp u/(256*u))^2 ∧ (j:ℝ) ≤ (exp u)^2 := by
  let t := (exp u/(512*u))^2
  have ty : exp u ≤ t := width h
  have ht : 1 ≤ t := (one_le_exp_iff.mpr (by linarith)).trans ty
  have hu : 0 < u := by linarith
  let j : ℕ := ⌈2*t⌉₊
  have lo : 2*t ≤ j := Nat.le_ceil _
  have hi : (j:ℝ) < 2*t+1 := Nat.ceil_lt_add_one (by linarith)
  have z : exp t ≤ (2:ℝ)^j := by
    rw [← exp_log (by positivity : 0 < (2:ℝ)^j), log_pow]
    exact exp_le_exp.mpr (by nlinarith [log_two_gt_d9])
  have y : (j:ℝ) ≤ (exp u/(256*u))^2 := by
    rw [show (exp u/(256*u))^2 = 4*t by unfold t; ring]
    linarith
  refine ⟨j,?_,?_,y,y.trans (pow_le_pow_left₀ (by positivity)
    (div_le_self (exp_pos u).le (by linarith)) 2)⟩
  · have d : (N:ℝ) ≤ (2:ℝ)^j := by rw [eq]; exact (exp_le_exp.mpr ty).trans z
    exact_mod_cast d
  · rw [bitRange,eq,log_exp,log_exp] at an
    exact_mod_cast an.trans z

theorem round_h {N : ℕ} {u q : ℝ} (b : Budget u q) (eq : (N:ℝ) = exp (exp u)) :
    ∃ H : ℕ, 0 < H ∧ H ≤ N ∧ (H:ℝ) ≤ exp (exp u*q) ∧
      1/(H:ℝ) ≤ 2*exp (-(exp u*q)) ∧ 1/(H:ℝ) ≤ 2*exp (toll u q) := by
  let t := exp u*q
  let H := ⌊exp t⌋₊
  have top : (H:ℝ) ≤ exp t := Nat.floor_le (exp_pos _).le
  have tp := b.positive
  have p : 1 ≤ H := Nat.le_floor (by
    rw [Nat.cast_one]; exact one_le_exp_iff.mpr (by unfold t; positivity))
  have max : (H:ℝ) ≤ N := by
    rw [eq]
    exact top.trans (exp_le_exp.mpr
      (mul_le_of_le_one_right (exp_pos u).le (by linarith [b.narrow])))
  refine ⟨H,p,by exact_mod_cast max,top,?_⟩
  have h1 : 1 ≤ (H:ℝ) := by exact_mod_cast p
  have inv : 1/(H:ℝ) ≤ 2/exp t := by
    apply (div_le_div_iff₀ (by linarith) (exp_pos t)).mpr
    linarith only [h1, show exp t < (H:ℝ)+1 from Nat.lt_floor_add_one (exp t)]
  rw [div_eq_mul_inv (2:ℝ),← exp_neg] at inv
  refine ⟨inv,inv.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have up : 0 < u := by linarith [b.high]
  have a : -q ≤ -q/2 + 2*q^2 := by nlinarith
  unfold t toll
  rw [← mul_neg]
  exact exp_le_exp.mpr (le_add_of_le_of_nonneg
    (mul_le_mul_of_nonneg_left a (exp_pos u).le) (by positivity))

theorem collect {A N : ℕ} (ha : 1 < A) (an : (A:ℝ) ≤ bitRange N) {u q : ℝ}
    (b : Budget u q) (eq : (N:ℝ) = exp (exp u)) :
    ((rejects A N).card:ℝ) ≤ 19 * (exp u)^2 * N * exp (toll u q) := by
  have hy : 1 ≤ exp u := one_le_exp_iff.mpr (by linarith [b.high])
  obtain ⟨j,size,sz,jlo,jhi⟩ := round_j b.high eq an
  have pj : 0 < j := by by_contra! e; rw [Nat.eq_zero_of_le_zero e,pow_zero] at sz; omega
  obtain ⟨H,hp,hN,bd,root,inv⟩ := round_h b eq
  apply (raw ha sz size hp hN).trans
  have cut := overlap_cost (N:=N) sz (by omega) pj jlo b.high hp root
  have sq1 := one_le_pow₀ hy (n:=2)
  have z : (2*(j:ℝ)+2) ≤ 7*(exp u)^2 := by linarith only [jhi,sq1]
  have A := mul_le_mul (mul_le_mul_of_nonneg_right z (Nat.cast_nonneg N))
    inv (by positivity) (by positivity)
  have B := mul_le_mul_of_nonneg_left (summed b eq bd ha sz pj jhi) (Nat.cast_nonneg N)
  have C := mul_le_mul_of_nonneg_right sq1
    (show 0 ≤ (N:ℝ)*exp (toll u q) by positivity)
  have D := mul_le_mul_of_nonneg_right (show exp u ≤ (exp u)^2 by nlinarith)
    (show 0 ≤ (N:ℝ)*exp (toll u q) by positivity)
  rw [← mul_one_div]
  linarith only [A,B,C,D,cut]

end
end SingleBase.Pom

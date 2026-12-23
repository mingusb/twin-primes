import ChenCap

namespace GapTwo.Chen
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple
open ArithmeticFunction hiding log
open GapTwo.Lift GapTwo.Moments
noncomputable section

variable {B : ℕ → ℕ → ℕ} {X M : ℕ} {a r R P ε : ℝ} {f : ℝ → ℝ}

theorem odd_result (v : information X B) {n d : ℕ} {y u : ℝ}
    (p : 0 ≤ a) (w : a ≤ r) (b : r ≤ R) (c : R ≤ 1/2)
    (h : ((primes X).card:ℝ) ≤ P) (e : |y - estimate (2*d+1) r X| ≤ u) :
    y-u + refund B n (2*d+1) a ≤ ((Soft.twins X).card:ℝ) ∧
    ((Soft.twins X).card:ℝ) ≤
      (y+u+miss (2*d+1) R * (P - cancelled B (2*d+1)))/(1+miss (2*d+1) R) := by
  have t := refined_cap v (p.trans w) b c h (2*d+1)
  have k := guaranteed v p w (b.trans c) n (2*d+1)
  rw [←Lift.difference] at t k
  have l := (p.trans w).trans b
  have m : 0 ≤ miss (2*d+1) R := by unfold miss;positivity
  rw [le_div_iff₀ (by positivity)]
  obtain ⟨i,j⟩ := abs_le.mp e
  constructor <;> linarith only [t,k,i,j]

theorem even_result (v : information X B) {n d : ℕ} {y u : ℝ}
    (p : 0 ≤ a) (w : a ≤ r) (b : r ≤ R) (c : R ≤ 1/2)
    (h : ((primes X).card:ℝ) ≤ P) (e : |y - estimate (2*d) r X| ≤ u) :
    (y-u-miss (2*d) R * (P - cancelled B (2*d)))/(1-miss (2*d) R) ≤
      ((Soft.twins X).card:ℝ) ∧ ((Soft.twins X).card:ℝ) ≤ y+u - refund B n (2*d) a := by
  have t := refined_cap v (p.trans w) b c h (2*d)
  have k := guaranteed v p w (b.trans c) n (2*d)
  rw [←even] at t k
  have l := (p.trans w).trans b
  have m : miss (2*d) R < 1 := by
    rw [miss,div_lt_one (by positivity)]
    exact lt_of_lt_of_le (pow_lt_one₀ l (by linarith only [c]) (by omega))
      (one_le_pow₀ (by norm_num))
  rw [div_le_iff₀ (sub_pos.mpr m)]
  obtain ⟨i,j⟩ := abs_le.mp e
  constructor <;> linarith only [t,k,i,j]

/-- A complete interval of admissible corrections in each cell, using
any number n of cost columns and all M+1 observations. -/
theorem observed (p : 0 < r) (z : 0 ≤ a) (w : a ≤ r) (b : r ≤ R) (c : R ≤ 1/2)
    (h : ((primes X).card:ℝ) ≤ P) (obs : accurate X M r ε f)
    (n i m : ℕ) (l : i+m ≤ M) :
    let T := ((Soft.twins X).card:ℝ)
    let B := inferred M f r R ε
    let y := extrapolate f m (r/2^i)
    let u := sensitivity m * ε
    let s := miss m (R/2^i)
    let lo := refund B n m (a/2^i)
    let hi := s * (P - cancelled B m)
    if m % 2 = 1 then y-u+lo ≤ T ∧ T ≤ (y+u+hi)/(1+s)
    else (y-u-hi)/(1-s) ≤ T ∧ T ≤ y+u-lo := by
  have v := automatic p b c obs
  have e := section_error obs l
  have u := div_le_div_of_nonneg_right w (show 0 ≤ (2:ℝ)^i by positivity)
  have t := div_le_div_of_nonneg_right b (show 0 ≤ (2:ℝ)^i by positivity)
  have k := (div_le_self (p.le.trans b) (one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=i))).trans c
  dsimp only
  split
  next d =>
    obtain ⟨j,rfl⟩ : ∃ j, m = 2*j+1 := ⟨m/2,by omega⟩
    exact odd_result v (by positivity) u t k h e
  next d =>
    obtain ⟨j,rfl⟩ : ∃ j, m = 2*j := ⟨m/2,by omega⟩
    exact even_result v (by positivity) u t k h e

#print axioms odd_result
#print axioms even_result
#print axioms observed
end
end GapTwo.Chen

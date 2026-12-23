import GapLive

/-! A finite replacement for an asymptotic prime sum. Count how
often each prime divides an integer at most N, then sum by integer. -/
namespace PrimeWindows.Gap.Bare
open Finset Classical Progression
noncomputable section
open Real

theorem one_integer {n : ℕ} (nz : 0 < n) {P : Finset ℕ}
    (pr : ∀ p ∈ P, Nat.Prime p) :
    (∑ p ∈ P, if p ∣ n then Real.log p else 0) ≤ Real.log n := by
  let V := P.filter (· ∣ n)
  have sub : V ⊆ n.primeFactors := by
    intro i hi
    obtain ⟨m,h⟩ := mem_filter.mp hi
    exact Nat.mem_primeFactors.mpr ⟨pr i m,h,nz.ne'⟩
  have pp (i : ℕ) (h : i ∈ V) : (0:ℝ) < i := by
    exact_mod_cast (pr i (mem_filter.mp h).1).pos
  have s := Nat.le_of_dvd nz
    (dvd_trans (prod_dvd_prod_of_subset _ _ _ sub) (Nat.prod_primeFactors_dvd n))
  have u : (∏ p ∈ V, (p:ℝ)) ≤ n := by rw [←Nat.cast_prod]; exact_mod_cast s
  rw [←sum_filter]
  have t := Real.log_le_log (prod_pos pp) u
  rwa [Real.log_prod (fun i m => (pp i m).ne')] at t

theorem prime_pairs {N : ℕ} {P : Finset ℕ} (pr : ∀ p ∈ P, Nat.Prime p) :
    (∑ p ∈ P, ((N/p:ℕ):ℝ)*Real.log p) ≤ N*Real.log N := by
  calc
    _ = ∑ p ∈ P, ∑ n ∈ Ioc 0 N, if p ∣ n then Real.log p else 0 := by
      apply sum_congr rfl
      intro p _
      rw [←sum_filter,sum_const,nsmul_eq_mul,Nat.Ioc_filter_dvd_card_eq_div]
    _ ≤ ∑ _n ∈ Ioc 0 N, Real.log N := by
      rw [sum_comm]
      apply sum_le_sum
      intro n hn
      obtain ⟨lo,hi⟩ := mem_Ioc.mp hn
      exact (one_integer lo pr).trans (Real.log_le_log (by exact_mod_cast lo)
        (by exact_mod_cast hi))
    _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]

theorem finite_mertens {N : ℕ} (pos : 0 < N) {P : Finset ℕ}
    (pr : ∀ p ∈ P, Nat.Prime p) (high : ∀ p ∈ P, p ≤ N) :
    (∑ p ∈ P, Real.log p / p) ≤ 2*Real.log N := by
  apply le_of_mul_le_mul_left _ (by exact_mod_cast pos : (0:ℝ) < N)
  have bound (p : ℕ) (hp : p ∈ P) :
      (N:ℝ)*(Real.log p/p) ≤ 2*(((N/p:ℕ):ℝ)*Real.log p) := by
    have pp := (pr p hp).pos
    have h : N < (N/p+1)*p := (Nat.div_lt_iff_lt_mul pp).mp (by omega)
    have k := Nat.div_pos (high p hp) pp
    have u : N ≤ (2*(N/p))*p := h.le.trans (Nat.mul_le_mul_right _ (by omega))
    have m : (N:ℝ) ≤ 2*((N/p:ℕ):ℝ)*p := by exact_mod_cast u
    have r : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (show 1 ≤ p from pp))
    rw [←mul_div_assoc,div_le_iff₀ (by exact_mod_cast pp : (0:ℝ) < p)]
    linarith only [mul_le_mul_of_nonneg_right m r]
  rw [mul_sum]
  apply le_trans (sum_le_sum bound)
  rw [←mul_sum]
  linarith only [prime_pairs (N:=N) pr]

theorem small_log_sum {N x : ℕ} (pos : 0 < N) (large : 1 < x) {P : Finset ℕ}
    (pr : ∀ p ∈ P, Nat.Prime p) (high : ∀ p ∈ P, p ≤ N)
    {η : ℝ} (limit : Real.log N ≤ η*Real.log x) :
    (∑ p ∈ P, Real.log p / Real.log x / p) ≤ 2*η := by
  have same (p : ℕ) : Real.log p / Real.log x / p = Real.log p / p / Real.log x := by ring
  simp_rw [same]
  rw [←sum_div,div_le_iff₀ (Real.log_pos (by exact_mod_cast large))]
  linarith only [finite_mertens pos pr high,limit]

#print axioms finite_mertens
#print axioms small_log_sum
end
end PrimeWindows.Gap.Bare

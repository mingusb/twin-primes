import ShiftRough
import Mathlib.Data.Nat.Cast.Order.Field

/-! Exact cost of cutting off inclusion-exclusion, before any asymptotics.
A long discarded divisor is charged once per multiple in [1,x]. The
square-moment step allows weights even when they correlate with errors. -/
namespace PrimeWindows.FixedShift
open Finset Filter Real
noncomputable section

def hit (x : ℕ) (U : Finset ℕ) :=
  U.biUnion fun d => (Ioc 0 x).filter fun n => d ∣ n

open Classical in
def tail (P : ℕ → Prop) (x h : ℕ) :=
  (Ioc h x).filter fun d => onlyPrimes P d

theorem hit_subset {x : ℕ} {U : Finset ℕ} : hit x U ⊆ Ioc 0 x := by
  intro _ hn
  obtain ⟨_,_,v⟩ := mem_biUnion.mp hn
  exact (mem_filter.mp v).1

theorem hit_card (x : ℕ) (U : Finset ℕ) :
    ((hit x U).card : ℝ) ≤ x * ∑ d ∈ U, (1:ℝ) / d := by
  have h : (hit x U).card ≤ ∑ d ∈ U, x / d := by
    unfold hit
    exact card_biUnion_le.trans (by simp [Nat.Ioc_filter_dvd_card_eq_div])
  have l : ((hit x U).card : ℝ) ≤ ∑ d ∈ U, ((x / d : ℕ) : ℝ) := by exact_mod_cast h
  rw [mul_sum]
  exact l.trans (sum_le_sum fun d _ => by simpa [div_eq_mul_inv] using
    (Nat.cast_div_le (m:=x) (n:=d) (α:=ℝ)))

open Classical in
theorem truncated {P : ℕ → Prop} {x n h : ℕ} (a : n ∈ Ioc 0 x)
    (b : n ∉ hit x (tail P x h)) :
    (if onlyPrimes (fun i => ¬P i) n then (1:ℝ) else 0) =
    ∑ d ∈ n.divisors, if onlyPrimes P d ∧ d ≤ h then
      (ArithmeticFunction.moebius : AF) d else 0 := by
  obtain ⟨p,t⟩ := mem_Ioc.mp a
  refine (rough_sum P p.ne').trans (sum_congr rfl ?_)
  intro d hd
  by_cases e : onlyPrimes P d
  · have f := Nat.dvd_of_mem_divisors hd
    have z : d ≤ h := by
      by_contra! l
      exact b (mem_biUnion.mpr ⟨d,mem_filter.mpr ⟨mem_Ioc.mpr
        ⟨l,(Nat.le_of_dvd p f).trans t⟩,e⟩,mem_filter.mpr ⟨a,f⟩⟩)
    simp [e,z]
  · simp [e]

theorem rankin (U : Finset ℕ) {y σ : ℝ} (p : 0 ≤ y) (s : 0 ≤ σ)
    (l : ∀ d ∈ U, y ≤ d) :
    y^σ * (∑ d ∈ U, (1:ℝ)/d) ≤ ∑ d ∈ U, (d:ℝ)^σ/d := by
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  rw [← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (Real.rpow_le_rpow p (l d hd) s) (by positivity)

theorem discard {I : Type} {A B : Finset I} (sub : B ⊆ A) (v : I → ℝ) :
    (∑ i ∈ B, v i)^2 ≤ (B.card:ℝ) * ∑ i ∈ A, v i ^ 2 := by
  have z := sum_mul_sq_le_sq_mul_sq B (fun _ => (1:ℝ)) v
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at z
  exact z.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => sq_nonneg (v i))) (by positivity))

theorem weighted_tail (x : ℕ) (U : Finset ℕ) (v : ℕ → ℝ)
    {y σ : ℝ} (p : 0 ≤ y) (s : 0 ≤ σ) (l : ∀ d ∈ U, y ≤ d) :
    y^σ * (∑ i ∈ hit x U, v i)^2 ≤
    x * (∑ d ∈ U, (d:ℝ)^σ/d) * (∑ i ∈ Ioc 0 x, v i ^ 2) := by
  have z := mul_le_mul_of_nonneg_left (discard (hit_subset (x:=x) (U:=U)) v)
    (Real.rpow_nonneg p σ)
  rw [← mul_assoc] at z
  refine z.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  refine (mul_le_mul_of_nonneg_left (hit_card x U) (Real.rpow_nonneg p σ)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (rankin U p s l) (by positivity)

#print axioms truncated
#print axioms weighted_tail


end
end PrimeWindows.FixedShift

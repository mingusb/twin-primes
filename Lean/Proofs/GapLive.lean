module
public import GapRoughCap
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section


/-! Bound the total number of large prime divisors by multiplying
them, rather than by assuming a typical factorization. -/
namespace PrimeWindows.Gap.Bare
open Finset Classical Progression
noncomputable section
open Real

theorem product_length {x : ℕ} (hx : 1 < x) {P : Finset ℕ}
    (pr : ∀ p ∈ P, p.Prime) (size : ∏ p ∈ P, p ≤ x^68) :
    (∑ p ∈ P, Real.log p / Real.log x) ≤ 68 := by
  have xr : (1:ℝ) < x := by exact_mod_cast hx
  have pp (p) (hp : p ∈ P) : (0:ℝ) < p := by exact_mod_cast (pr p hp).pos
  have u : (∏ p ∈ P, (p:ℝ)) ≤ (x:ℝ)^68 := by
    rw [← Nat.cast_prod]
    exact_mod_cast size
  rw [←sum_div,div_le_iff₀ (Real.log_pos xr),←Real.log_prod (fun p h => (pp p h).ne')]
  have h := Real.log_le_log (prod_pos pp) u
  rwa [Real.log_pow,Nat.cast_ofNat] at h

theorem window_product {x n : ℕ} {H : Finset ℕ} (size : H.card = 34)
    (l : 0 < n) (cap : ∀ h ∈ H, n+h ≤ x^2)
    {P : Finset ℕ} (sub : P ⊆ (∏ h ∈ H, (n+h)).primeFactors) :
    ∏ p ∈ P, p ≤ x^68 := by
  have div := dvd_trans (prod_dvd_prod_of_subset _ _ _ sub)
    (Nat.prod_primeFactors_dvd (∏ h ∈ H, (n+h)))
  have pos : 0 < ∏ h ∈ H, (n+h) := prod_pos fun h _ => by omega
  have high : (∏ h ∈ H, (n+h)) ≤ ∏ _h ∈ H, x^2 :=
    prod_le_prod cap
  rw [prod_const,size,←pow_mul] at high
  exact (Nat.le_of_dvd pos div).trans high

theorem live_bound {x n : ℕ} (hx : 1 < x) {H : Finset ℕ} (size : H.card = 34)
    (l : 0 < n) (cap : ∀ h ∈ H, n+h ≤ x^2)
    {P : Finset ℕ} (sub : P ⊆ (∏ h ∈ H, (n+h)).primeFactors)
    {η : ℝ} (pos : 0 < η) {k : ℕ} (slack : 68 ≤ k*η)
    (large : ∀ p ∈ P, η ≤ Real.log p / Real.log x) :
    P.card ≤ k :=
  live_count pos slack _ large
    (product_length hx (fun _ h => (Nat.mem_primeFactors.mp (sub h)).1)
      (window_product size l cap sub))

#print axioms product_length
#print axioms live_bound
end
end PrimeWindows.Gap.Bare

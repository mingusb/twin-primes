module
public import GapBareTail
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section


/-! Approximate the one square by a smoother divisor sum. Remove the
marked sites with a small prime factor. A finite pointwise cap on the
remaining terms then converts energy into a number of translates. -/
namespace PrimeWindows.Gap.Bare
open Finset Classical Progression
noncomputable section

theorem energy_nonneg {s : Finset ℕ} {ρ : ℕ → ℝ} (μ : ∀ n ∈ s, 0 ≤ ρ n)
    (f : ℕ → ℝ) : 0 ≤ energy s ρ f :=
  sum_nonneg fun n hn => mul_nonneg (μ n hn) (sq_nonneg _)

theorem energy_mono {s t : Finset ℕ} {ρ : ℕ → ℝ}
    (μ : ∀ n ∈ t, 0 ≤ ρ n) (sub : s ⊆ t) (f : ℕ → ℝ) :
    energy s ρ f ≤ energy t ρ f :=
  sum_le_sum_of_subset_of_nonneg sub (fun _ h _ => mul_nonneg (μ _ h) (sq_nonneg _))

theorem smooth_transfer {s S : Finset ℕ} {ρ f g : ℕ → ℝ}
    (μ : ∀ n ∈ s, 0 ≤ ρ n) (sub : S ⊆ s) (bad : Finset ℕ)
    {δ M : ℝ} (mass : δ < energy S ρ f)
    (err : energy s ρ (fun n => f n - g n) ≤ δ/8)
    (rare : energy bad ρ g ≤ δ/8) (incl : bad ⊆ s)
    (cap : ∀ n ∈ s, n ∉ bad → ρ n * g n^2 ≤ M) :
    δ/4 < ((S \ bad).card:ℝ) * M := by
  have e := energy_mono μ sub (fun n => f n - g n)
  have a : energy S ρ f ≤
      2 * energy S ρ (fun n => f n-g n) + 2 * energy S ρ g := by
    unfold energy
    rw [mul_sum,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro n h
    nlinarith only [mul_nonneg (μ n (sub h)) (sq_nonneg (f n-2*g n))]
  have b := energy_mono (fun n h => μ n (incl h)) (inter_subset_right (s₁ := S) (s₂ := bad)) g
  have split : energy (S \ bad) ρ g + energy (S ∩ bad) ρ g = energy S ρ g := by
    unfold energy
    rw [add_comm]
    exact sum_inter_add_sum_sdiff ..
  have cost : energy (S \ bad) ρ g ≤ ((S \ bad).card:ℝ) * M := by
    have l : ∀ n ∈ S \ bad, ρ n * g n^2 ≤ M := fun n hn =>
      cap n (sub (mem_sdiff.mp hn).1) (mem_sdiff.mp hn).2
    simpa [energy] using sum_le_sum (g := fun _ => M) l
  linarith only [a,b,e,mass,rare,err,cost,split]

def logWeight (x : ℕ) := Real.log x ^ 34

def AtRate (c : ℝ) (x k : ℕ) : Prop := c*x ≤ k*logWeight x

theorem scale_count {x k : ℕ} {C δ : ℝ} (pos : 0 < C) (large : 0 < x)
    (a : δ/4 < (k:ℝ)*(C*logWeight x/x)) :
    AtRate (δ/(4*C)) x k := by
  have xp : (0:ℝ) < x := by exact_mod_cast large
  rw [←mul_div_assoc] at a
  unfold AtRate
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [(lt_div_iff₀ xp).mp a]

theorem AtRate.mono {x k j : ℕ} {c : ℝ} (a : AtRate c x k) (h : k ≤ j) :
    AtRate c x j := by
  have pos : 0 ≤ logWeight x := by unfold logWeight; positivity
  exact le_trans a (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) pos)

#print axioms smooth_transfer
#print axioms scale_count

end
end PrimeWindows.Gap.Bare

import Strip.TripleSpec
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-!
Identical definitions for the analytic and calculator proof environments.
The baseline is the sum on integers. The second sum uses only prime starts.
-/
namespace GapTwo.Shared
open Finset ArithmeticFunction Filter Classical
noncomputable section

def window (X : ℕ) := Ioc X (2*X)
def strong (X n : ℕ) := (2*X+2)^3 < (n+2).minFac^11 ∧ cardFactors (n+2) = 3
def positives (X : ℕ) := (window X).filter (fun n => (n+2).Prime)
def negatives (X : ℕ) := (window X).filter (strong X)
def value (X n : ℕ) : ℝ :=
  (if (n+2).Prime then 1 else 0) - (if strong X n then 1 else 0)
def base (X : ℕ) := ∑ n ∈ window X, value X n
def sifted (X : ℕ) := ∑ p ∈ Strip.primes X, value X p
def model (X : ℕ) := (X:ℝ) / Real.log X
def cross (X : ℕ) := ∑ n ∈ window X,
  ((if n.Prime then Real.log X else 0)-1) * value X n

theorem base_eq (X : ℕ) :
    base X = ((positives X).card:ℝ) - (negatives X).card := by
  simp only [base,value,sum_sub_distrib,sum_boole,positives,negatives]

theorem cross_eq (X : ℕ) : cross X = Real.log X * sifted X - base X := by
  unfold cross sifted base Strip.primes window
  simp only [sub_mul,one_mul,sum_sub_distrib,sum_filter,Finset.mul_sum,ite_mul,
    mul_ite,mul_zero,zero_mul]

def Floor (b : ℝ) : Prop := ∀ᶠ X : ℕ in atTop, b * model X < base X
def Input (b : ℝ) : Prop := ∀ k : ℕ, ∃ X ≥ k, -(b * model X) ≤ cross X
def Goal : Prop := ∀ k : ℕ, ∃ p > k, Nat.Prime p ∧ Nat.Prime (p+2)

theorem transfer {b : ℝ} (a : Floor b) (h : Input b) : Goal := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp a
  intro k
  obtain ⟨X,x,y⟩ := h (max m (max k 2))
  have g := hm X (by omega)
  rw [cross_eq] at y
  have l : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have u : 0 < Real.log X * sifted X := by linarith only [g,y]
  have v := pos_of_mul_pos_right u l.le
  by_contra! no_pair
  apply (not_le.mpr v)
  refine sum_nonpos ?_
  intro p hp
  obtain ⟨i,pr⟩ := mem_filter.mp hp
  have j := (mem_Ioc.mp i).1
  have w := no_pair p (by omega) pr
  unfold value
  simp only [w,↓reduceIte]
  split <;> norm_num

#print axioms base_eq
#print axioms cross_eq
#print axioms transfer
end
end GapTwo.Shared

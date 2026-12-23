import ClumpCounts

namespace GapTwo.Clump
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open Strip.Survivor.Ordinary
open Strip.Triple (Y yp yl y_top)
open Wu2004MeanValue MathlibNt.SieveTheory.LinearSieve
open GapTwo.Screen
noncomputable section

/-- Block encoding of the finite convolution. Reducing modulo B^n
discards terms of degree at least n. Reduction modulo B−1 then sums
the remaining coefficients, provided no carries were possible. -/
def word (B v n : ℕ) := tally (fun i => B^i * tick (v+i)) n

def digit (B v : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | j+1, n => ∑ i ∈ range n, B^i * tick (v+i) * digit B v j (n-i)

variable {B v j n N : ℕ}

theorem add_mod {m n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i ≡ g i [MOD m]) :
    (∑ i ∈ range n, f i) ≡ (∑ i ∈ range n, g i) [MOD m] := by
  induction n with
  | zero => simp [Nat.ModEq]
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ]
    exact (ih fun i t => h i (by omega)).add (h n (by omega))

theorem word_mod (B v : ℕ) (h : n ≤ N) : word B v N ≡ word B v n [MOD B^n] := by
  induction N,h using Nat.le_induction with
  | base => exact Nat.ModEq.refl _
  | succ N h ih =>
    have t : B^N * tick (v+N) ≡ 0 [MOD B^n] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow B h) _)
    rw [word,tally]
    simpa only [Nat.add_zero] using! ih.add t

theorem word_power (B v N j : ℕ) (h : n ≤ N) :
    (word B v N)^j ≡ digit B v j n [MOD B^n] := by
  induction j generalizing n with
  | zero => rw [pow_zero,digit]
  | succ j ih =>
    rw [pow_succ',digit]
    refine ((word_mod B v h).mul_right _).trans ?_
    rw [word,to_sum,sum_mul]
    apply add_mod
    intro i t
    have a := ((ih (show n-i ≤ N by omega)).mul_left' (B^i)).mul_left (tick (v+i))
    rw [←pow_add,Nat.add_sub_of_le t.le] at a
    simp only [mul_assoc,mul_left_comm,mul_comm] at a ⊢
    exact a

theorem digit_mod (v j n : ℕ) (b : 1 ≤ B) :
    digit B v j n ≡ coeff v j n [MOD B-1] := by
  have t : B ≡ 1 [MOD B-1] :=
    ((Nat.modEq_iff_dvd' b).mpr (dvd_refl _)).symm
  induction j generalizing n with
  | zero => rw [digit,coeff]
  | succ j ih =>
    rw [digit,coeff,to_sum]
    apply add_mod
    intro i _
    simpa only [one_pow,one_mul] using
      ((t.pow i).mul_right (tick (v+i))).mul (ih (n-i))

#print axioms add_mod
#print axioms word_mod
#print axioms word_power
#print axioms digit_mod
end
end GapTwo.Clump

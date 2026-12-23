import ChenFactors

namespace Calculator.ChenCharge
open PrimeWindows PrimeWindows.Triple PrimeWindows.Benchmark Finset Real Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

/-! A mark is a pair (small prime, middle prime) meeting the cutoff.
The excess may be negative for some middle primes. Keep those negative
terms until all marks have been added. -/

def eligible (x p q : ℕ) :=
  ((smalls x p).filter fun r => size x r + size x q < 17/42).card

def balance (x p : ℕ) : ℝ := ∑ q ∈ middle x p, ((eligible x p q:ℝ) - 2)
def positive (x p : ℕ) : ℝ := ∑ q ∈ middle x p, max 0 ((eligible x p q:ℝ) - 2)
def deficit (x p : ℕ) : ℝ := ∑ q ∈ middle x p, max 0 (2 - (eligible x p q:ℝ))

/-- Li's signed score excluding the single marks j, after subtracting
the count of pairs of small primes other than the two least. -/
def weight (x p : ℕ) : ℝ :=
  3 + (if k x p = 0 then 1 else 0) - 2*((k x p:ℝ)+l x p)
    + ((k x p).choose 2 : ℝ) + (∑ q ∈ middle x p, (eligible x p q:ℝ))
    - (((k x p-2).choose 2):ℝ)
def residual (x p : ℕ) := max 0 (balance x p - (j x p:ℝ))

variable {x p : ℕ}

theorem eligible_le (x p q : ℕ) : eligible x p q ≤ k x p :=
  Finset.card_filter_le _ _
theorem credit (x p : ℕ) : balance x p = positive x p - deficit x p := by
  unfold balance positive deficit
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro q _
  simp only [max_def]
  split_ifs <;> linarith

theorem pool (x p : ℕ) : positive x p - residual x p =
    min (positive x p) (deficit x p + j x p) := by
  unfold residual
  rw [credit]
  simp only [min_def,max_def]
  split_ifs <;> linarith

theorem weak (x p : ℕ) : residual x p ≤ max 0 (positive x p - (j x p:ℝ)) := by
  have h : 0 ≤ deficit x p := sum_nonneg fun _ _ => le_max_left _ _
  unfold residual
  rw [credit]
  exact max_le_max le_rfl (by linarith)

theorem identity (x p : ℕ) : weight x p =
    (if k x p = 0 then 4 else if k x p = 1 then 1 else 0) + balance x p := by
  unfold weight balance
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  change 3 + _ - 2*((k x p:ℝ)+l x p) + _ + _ - _ = _ + (_ - (l x p:ℝ)*2)
  by_cases h : k x p = 0
  · simp [h]; ring
  by_cases u : k x p = 1
  · simp [u]; ring
  rw [ite_eq_right h,ite_eq_right h,ite_eq_right u,
    Nat.cast_choose_two,Nat.cast_choose_two,Nat.cast_sub (show 2 ≤ k x p by omega)]
  push_cast
  ring

theorem many (h : 2 ≤ k x p) : weight x p = balance x p := by
  rw [identity,ite_eq_right (by omega : ¬ k x p = 0),
    ite_eq_right (by omega : ¬ k x p = 1),zero_add]
theorem least (h : 2 ≤ k x p) (v : ℝ) :
    residual x p ≤ v ↔ 0 ≤ v ∧ weight x p ≤ (j x p:ℝ) + v := by
  rw [residual, max_le_iff,many h]
  constructor <;> rintro ⟨a,b⟩ <;> exact ⟨a, by linarith⟩

theorem light (x p : ℕ) : balance x p ≤ (l x p:ℝ)*((k x p:ℝ)-2) := by
  have h : balance x p ≤ ∑ _q ∈ middle x p, ((k x p:ℝ)-2) := by
    apply sum_le_sum
    intro q _
    exact sub_le_sub (Nat.cast_le.mpr (eligible_le x p q)) le_rfl
  simpa only [sum_const,nsmul_eq_mul,l] using h
theorem no_small (h : k x p = 0) : weight x p ≤ 4 - 2*(l x p:ℝ) := by
  have z := light x p
  rw [identity,h]
  rw [h] at z
  norm_num at z ⊢
  linarith
theorem one_small (h : k x p = 1) : weight x p ≤ 1 - (l x p:ℝ) := by
  have z := light x p
  rw [identity,h]
  rw [h] at z
  norm_num at z ⊢
  linarith
theorem four (h : p ∈ supp x) (g : 4 ≤ (fac p).card) (s : k x p ≤ 1) :
    weight x p ≤ (j x p:ℝ) := by
  have G := four_cost h
  have u : (4:ℝ) ≤ (fac p).card := by exact_mod_cast g
  rcases Nat.eq_zero_or_pos (k x p) with e|e
  · apply (no_small e).trans
    have a : 4 ≤ 2*l x p + j x p := by
      by_contra! b
      have r : (2:ℝ)*l x p + j x p ≤ 3 := by exact_mod_cast (show 2*l x p + j x p ≤ 3 by omega)
      rw [e,Nat.cast_zero] at G
      linarith [Nat.cast_nonneg (α:=ℝ) (j x p)]
    have v : (4:ℝ) ≤ 2*l x p + j x p := by exact_mod_cast a
    linarith
  · have e1 : k x p = 1 := by omega
    apply (one_small e1).trans
    have a : 1 ≤ l x p + j x p := by
      by_contra! b
      rw [e1,show l x p = 0 by omega,show j x p = 0 by omega] at G
      push_cast at G
      linarith
    have v : (1:ℝ) ≤ l x p + j x p := by exact_mod_cast a
    linarith
#print axioms least
#print axioms four

end
end Calculator.ChenCharge

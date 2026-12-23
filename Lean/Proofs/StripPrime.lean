module
public import StartLink
public import Mathlib.NumberTheory.Primorial

@[expose] public section


namespace PrimeWindows.Gap.Frequency
open Finset Classical Filter Bare Guard Flanks Progression Extract RootBasis
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

open Localize Erase Form
variable {H R : Finset ℕ} {x p : ℕ} {φ : Test} {L K : ℝ} {F : ℕ → ℕ → Site H}


open Real
variable {i j : ℕ} {z u v δ : ℝ} {P : Finset ℕ}

theorem block_log (a : ∀ p ∈ P, Nat.Prime p)
    (band : ∀ p ∈ P, log p ≤ v) :
    ∑ p ∈ P, log (p:ℝ) ≤ exp v * log 4 := by
  let n := ⌊exp v⌋₊
  have sub : P ⊆ n.primesLE := fun p m => Nat.mem_primesLE.mpr
    ⟨Nat.le_floor ((log_le_iff_le_exp (Nat.cast_pos.mpr (a p m).pos)).mp (band p m)),a p m⟩
  have p : (∏ p ∈ P, p) ≤ primorial n :=
    prod_le_prod_of_subset_of_one_le sub fun p h _ => (Nat.mem_primesLE.mp h).2.pos
  have t := p.trans (primorial_le_four_pow n)
  have x := log_le_log (Nat.cast_pos.mpr (prod_pos fun p m => (a p m).pos))
    (show (↑(∏ p ∈ P, p):ℝ) ≤ (4:ℝ)^n by exact_mod_cast t)
  rw [Nat.cast_prod,log_prod (fun p hp => (Nat.cast_pos.mpr (a p hp).pos).ne'),log_pow] at x
  exact x.trans (mul_le_mul_of_nonneg_right (Nat.floor_le (exp_pos _).le)
    (log_nonneg (by norm_num)))

def toll (p : ℕ) := log p / ((p:ℝ)-1)
theorem toll_pos (hp : p.Prime) : 0 ≤ toll p := by
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  exact div_nonneg (log_nonneg h.le) (by linarith)

theorem toll_block (a : ∀ p ∈ P, Nat.Prime p)
    (band : ∀ p ∈ P, u ≤ log p ∧ log p ≤ u+1) :
    (∑ p ∈ P, toll p) ≤ 20 := by
  have h (p) (m : p ∈ P) : toll p * exp u ≤ 2*log p := by
    have s : (2:ℝ) ≤ p := by exact_mod_cast (a p m).two_le
    have t := (le_log_iff_exp_le (by linarith : (0:ℝ)<p)).mp (band p m).1
    rw [toll,div_mul_eq_mul_div,div_le_iff₀ (by linarith : (0:ℝ)<p-1),mul_right_comm,mul_comm 2]
    nlinarith [log_nonneg (show (1:ℝ) ≤ p by linarith)]
  have v := (sum_le_sum h)
  rw [← sum_mul,← mul_sum] at v
  apply le_of_mul_le_mul_right _ (exp_pos u)
  refine v.trans ((mul_le_mul_of_nonneg_left (block_log a (fun p m => (band p m).2))
    (show (0:ℝ) ≤ 2 by norm_num)).trans ?_)
  rw [exp_add,show 2*(exp u*exp 1*log 4) = (2*exp 1*log 4)*exp u by ring]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  have e := exp_one_lt_d9
  have f := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
  nlinarith [exp_pos 1]

theorem toll_interval (a : ∀ p ∈ P, Nat.Prime p) (n : ℕ)
    (band : ∀ p ∈ P, u ≤ log p ∧ log p ≤ u+n) :
    (∑ p ∈ P, toll p) ≤ 20*((n:ℝ)+1) := by
  induction n generalizing P with
  | zero =>
    simp only [Nat.cast_zero,zero_add,mul_one]
    refine toll_block a (u:=u) ?_
    intro p hp
    have t := band p hp
    simp only [Nat.cast_zero,add_zero] at t
    exact ⟨t.1,by linarith [t.2]⟩
  | succ n ih =>
    let q (p : ℕ) := log p ≤ u+n
    rw [← sum_filter_add_sum_filter_not P q toll]
    have j := ih (P:=P.filter q) (fun p m => a p (mem_filter.mp m).1)
      fun p m => ⟨(band p (mem_filter.mp m).1).1,(mem_filter.mp m).2⟩
    have k := toll_block (u:=u+n) (P:=P.filter fun p => ¬ q p)
      (fun p m => a p (mem_filter.mp m).1)
      (fun p m => ⟨(not_le.mp (mem_filter.mp m).2).le,
        by simpa [add_assoc] using (band p (mem_filter.mp m).1).2⟩)
    exact (add_le_add j k).trans_eq (by push_cast;ring)
#print axioms toll_interval

end
end PrimeWindows.Gap.Frequency

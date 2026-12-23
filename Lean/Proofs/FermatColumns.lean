module
public import SaturatedProof

@[expose] public section

namespace SingleBase.Pom.Saturate
open Finset Real
noncomputable section

def printed (x : ℝ) := x^(1-third x/(2*log (log x)))
def earlier (x : ℝ) := x^(1-strongSaving (third x)/(2*log (log x)))/25
def revised (x : ℝ) := earlier x/(log x)^2

theorem size {x : ℝ} (hx : Large x) : x < wideRange x ∧ wideRange x < baseLimit x := by
  have px : 0 < x := by linarith [(triple hx).1]
  have lx : 65536 < log x := by
    have u := high_second hx
    have v := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4096) u 2
    have t := add_one_le_exp (log (log x)/2)
    have r := pow_le_pow_left₀ (show 0 ≤ log (log x)/2+1 by linarith) t 2
    rw [← exp_nat_mul] at r
    push_cast at r
    rw [show 2*(log (log x)/2) = log (log x) by ring,
        exp_log (by linarith [(triple hx).2.1])] at r
    nlinarith only [r,v,u]
  unfold wideRange baseLimit
  rw [← log_lt_iff_lt_exp px, exp_lt_exp]
  constructor <;> nlinarith only [lx]

theorem upper {x : ℝ} (hx : Large x) {A : ℕ} (ha : 2 ≤ A) (hi : (A:ℝ) ≤ baseLimit x) :
    (count A x:ℝ) < revised x := by
  obtain ⟨p,l,_⟩ := triple hx
  unfold revised earlier
  rw [lt_div_iff₀ (by nlinarith : 0 < (log x)^2),lt_div_iff₀ (by norm_num : (0:ℝ) < 25),
      as_exp (by linarith : 0 < x)]
  have B := new_full hx ha hi
  unfold limitLine at B
  linarith only [B]

theorem odd_count (x : ℝ) : (pseudoprimes x).card ≤ count 2 x := by
  apply card_le_card
  intro n hn
  obtain ⟨a,b,c⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨a,b,?_⟩
  have h := c.mul_left 2
  rw [mul_one, ← pow_succ',Nat.sub_add_cancel (by have := (mem_Icc.mp a).1; omega)] at h
  exact h

theorem compare {x : ℝ} (hx : Large x) :
    revised x < earlier x ∧ 25*earlier x < printed x := by
  obtain ⟨a,b,c⟩ := triple hx
  have px : 0 < x := by linarith
  have p : 0 < log (log x) := by linarith
  have s : third x < strongSaving (third x) := by
    have h : third x+1/2 ≤ saving (third x) := le_max_left .. 
    linarith only [h,saving_improved hx.2]
  unfold revised earlier printed
  refine ⟨div_lt_self (by positivity) (by nlinarith),?_⟩
  rw [mul_div_cancel₀ _ (by norm_num : (25:ℝ) ≠ 0)]
  exact Real.rpow_lt_rpow_of_exponent_lt a
    (sub_lt_sub_left (div_lt_div_of_pos_right s (by positivity)) 1)

theorem both {x : ℝ} (hx : Large x) :
    ((pseudoprimes x).card:ℝ) ≤ count 2 x ∧ (count 2 x:ℝ) < revised x ∧
    revised x < earlier x ∧ 25*earlier x < printed x := by
  have h : (↑(2:ℕ):ℝ) ≤ baseLimit x := by
    push_cast
    linarith only [hx.1,(size hx).1,(size hx).2]
  exact ⟨Nat.cast_le.mpr (odd_count x),upper hx le_rfl h,compare hx⟩



end
end SingleBase.Pom.Saturate

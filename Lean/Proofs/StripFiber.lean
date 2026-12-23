module
public import StripRoot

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

def inside (z u t : ℝ) : Prop := z ≤ t ∧ t ≤ z+u
def spend (x : ℕ) (w : ℕ → Site H) (z u : ℝ) :=
  if inside z u (heightOf x w) then coeff x w else 0
def ticketCost (z u : ℝ) (p : ℕ) :=
  if inside z u (log p) then toll p else 0

theorem spend_pos (w : ℕ → Site H) (x : ℕ) (z u : ℝ) :
    0 ≤ spend x w z u := by unfold spend;split;exact coeff_pos _ _;exact le_rfl
theorem pass_pos (z u : ℝ) (a : p ∈ allPrimes x) : 0 ≤ ticketCost z u p := by
  unfold ticketCost
  split
  · exact toll_pos (ends_rough a).2.2
  exact le_rfl

theorem pass_sum (z : ℝ) (hu : 0 ≤ u) (x : ℕ) :
    (∑ p ∈ allPrimes x, ticketCost z u p) ≤ 20 * (u+2) := by
  unfold ticketCost
  rw [← sum_filter]
  refine le_trans (toll_interval (u:=z) (fun p hp =>
    (ends_rough (mem_filter.mp hp).1).2.2) ⌈u⌉₊ ?_) ?_
  · intro p hp
    have b := (mem_filter.mp hp).2
    exact ⟨b.1,b.2.trans (add_le_add_right (Nat.le_ceil _) _)⟩
  linarith only [Nat.ceil_lt_add_one hu]

theorem limited (v : Visible (allPrimes x) R F) (c : H.card=34) (j p : ℕ) :
    (group x p R F j).card ≤ 35 := by
  have k := card_le_card_of_injOn (s:=group x p R F j) (t:=univ)
    (fun i => F i p) (fun _ _ => mem_univ _)
    (fun _ h _ g e => unique_insert v h g e)
  simpa [Site,c] using k

theorem per_term (a : p ∈ allPrimes x) (k : j ∈ base R F p)
    (t : i ∈ group x p R F j) (z u : ℝ) :
    spend x (F i) z u * heightAt p (F i p) ≤
      coeff x (F j) * ticketCost (z-heightOf x (F j)) u p := by
  have q := mul_nonneg (coeff_pos x (F j)) (pass_pos (z-heightOf x (F j)) u a)
  by_cases m : F i p = none
  · simpa [heightAt,m] using q
  rw [heightAt,ite_eq_right m,spend,height_remove a k t m]
  split
  · rename_i h
    have r : inside (z-heightOf x (F j)) u (log p) := by
      unfold inside at *
      constructor <;> linarith only [h.1,h.2]
    rw [ticketCost,ite_eq_left r,coeff_remove a k t m,toll]
    exact le_of_eq (by ring)
  simpa only [zero_mul] using q

theorem per_prime (v : Visible (allPrimes x) R F) (c : H.card=34)
    (a : p ∈ allPrimes x) (y : Down x p R F) (z u : ℝ) :
    (∑ i ∈ R, spend x (F i) z u * heightAt p (F i p)) ≤
      ∑ j ∈ R, 35 * (coeff x (F j) * ticketCost (z-heightOf x (F j)) u p) := by
  have nn (j) := mul_nonneg (coeff_pos x (F j)) (pass_pos (z-heightOf x (F j)) u a)
  rw [sum_groups v y (fun i => spend x (F i) z u * heightAt p (F i p))]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun i => F i p = none) R)
    (fun j _ _ => mul_nonneg (by norm_num) (nn j)))
  apply sum_le_sum
  intro j k
  have b := sum_le_sum fun i hi => per_term a k (i:=i) hi z u
  rw [sum_const,nsmul_eq_mul] at b
  exact b.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast limited v c j p) (nn j))
#print axioms per_prime

end
end PrimeWindows.Gap.Frequency

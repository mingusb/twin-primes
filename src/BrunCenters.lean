import WheelInset
import ScaleUpper

/-! We count a pair once, by its centre. Each member contributes its
own reciprocal. Thus 5 contributes once with 3 and once with 7. -/
namespace PrimeWindows.Brun
open Finset

open ShiftTest
noncomputable section

def TwinsAt (x : ℕ) := (x-1).Prime ∧ (x+1).Prime

instance (x : ℕ) : Decidable (TwinsAt x) := by unfold TwinsAt; infer_instance

def centers (a b : ℕ) := (Ico a b).filter TwinsAt
def weight (x : ℕ) : ℝ := 1/((x:ℝ)-1) + 1/((x:ℝ)+1)
def term (x : ℕ) : ℝ := if TwinsAt x then weight x else 0
def partialSum (b : ℕ) := ∑ x ∈ range b, term x
def brun : ℝ := ∑' x : ℕ, term x

theorem positive {x : ℕ} (t : TwinsAt x) : 3 ≤ x := by
  have := t.1.two_le
  omega

theorem nonneg (x : ℕ) : 0 ≤ term x := by
  unfold term
  split
  · rename_i t
    have hx : (3:ℝ) ≤ x := by exact_mod_cast positive t
    unfold weight
    have h : 0 < (x:ℝ)-1 := by linarith
    positivity
  · exact le_rfl

theorem count_cut {x a b : ℕ} (ha : 2 ∣ a) (hb : 2 ∣ b) (t : TwinsAt x) :
    x ∈ centers a b ↔ x+1 ∈ Ico a b := by
  have ne : x+1 ≠ 2 := by have := positive t; omega
  have d := t.2.odd_of_ne_two ne
  obtain ⟨j,h⟩ := d
  simp only [centers,mem_filter,mem_Ico,t,and_true]
  omega

theorem add_block {a b : ℕ} (h : a ≤ b) :
    partialSum a + ∑ x ∈ centers a b, weight x = partialSum b := by
  rw [centers,sum_filter]
  exact sum_range_add_sum_Ico term h

theorem ordering {a b : ℕ} (h : a ≤ b) : partialSum a ≤ partialSum b :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => nonneg _

theorem centers_count (n : ℕ) :
    (centers (n+2) (2*n+2)).card ≤ T n := by
  classical
  unfold T
  apply card_le_card_of_injOn (fun x => x-1)
  · intro x hx
    obtain ⟨w,v⟩ := mem_filter.mp hx
    obtain ⟨l,h⟩ := mem_Ico.mp w
    refine mem_filter.mpr ⟨inside.mpr ?_,v.1,?_⟩
    · change n < x-1 ∧ x-1 ≤ 2*n; omega
    · change (x-1+2).Prime
      rw [show x-1+2 = x+1 by omega]
      exact v.2
  · intro a ha b hb eq
    have p := positive (mem_filter.mp ha).2
    have q := positive (mem_filter.mp hb).2
    change a-1 = b-1 at eq
    omega

#print axioms centers_count
end

end PrimeWindows.Brun

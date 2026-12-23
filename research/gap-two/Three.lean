import QuadMass

/-! Positive signed score on starts with at most three prime factors.
The left filter is essential. No primality requirement on the start is
silently imposed or discarded. -/
namespace GapTwo.Quad
open Strip GapTwo.Left GapTwo.Shared
open Real Finset Filter Classical
open ArithmeticFunction hiding log
noncomputable section

def admissible (X n : ℕ) : Prop := pass (cut X) n ∧ cardFactors n ≤ 3
def eligible (X : ℕ) := (window X).filter (admissible X)
def result (X : ℕ) := ∑ n ∈ eligible X, value X n

theorem excluded : ∀ᶠ X : ℕ in atTop, ((bad X).card:ℝ) < 0.13 * forecast X := by
  have e : (0:ℝ) < 0.001 := by norm_num
  filter_upwards [charge e,sharp (τ:=1.2) (δ:=0.064) (by norm_num) (by norm_num)
    (by norm_num),Packet.products_upper e ready,cap,eventually_gt_atTop 1] with X z s u c x
  have lx := Real.log_pos (by exact_mod_cast x : 1 < (X:ℝ))
  have xp : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have cp := positive_c₂
  have t := u.trans (mul_le_mul_of_nonneg_left c (by positivity))
  have m : 0 < forecast X := by unfold forecast; positivity
  have k : (8+1.2)/2 * ((1+5*0.001)*0.027) + 0.001 < (0.13:ℝ) := by norm_num
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right k m)
  refine z.trans ((add_le_add (mul_le_mul s t (Packet.products_nn X group)
    (by positivity)) (le_refl _)).trans_eq ?_)
  unfold forecast
  ring

theorem remaining (X : ℕ) (x : 1 ≤ X) :
    (plus X (cut X)).card ≤ ((positives X).filter (admissible X)).card + (bad X).card + 2 := by
  let first := Ioc X (X+2)
  have u : first.card = 2 := by simp [first]
  let good := (positives X).filter (admissible X)
  have sub : plus X (cut X) ⊆ (good ∪ bad X) ∪ first := by
    intro n m
    obtain ⟨a,p⟩ := mem_filter.mp m
    have w := (mem_filter.mp a).1
    have h := bound4 x (n:=n) (mem_filter.mpr ⟨w,p⟩)
    by_cases low : cardFactors n ≤ 3
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨a,p,low⟩))
    by_cases y : X+2 < n
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨m,by omega,y⟩))
    exact mem_union_right _ (mem_Ioc.mpr ⟨(mem_Ioc.mp w).1,by omega⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) u.le))

theorem count (X : ℕ) :
    result X = (((positives X).filter (admissible X)).card:ℝ) -
      ((negatives X).filter (admissible X)).card := by
  simp only [result,eligible,value,sum_sub_distrib,sum_boole,positives,negatives,
    filter_filter,and_comm]

theorem positive_score : ∀ᶠ X : ℕ in atTop,
    0.51 * forecast X < ∑ n ∈ (window X).filter
      (fun n => pass (auxSize X 0.801) n ∧ cardFactors n ≤ 3), value X n := by
  filter_upwards [supply,penalty,excluded,two_negligible (by norm_num : (0:ℝ) < 0.01),
    eventually_ge_atTop 1] with X a b d t x
  have e : (((negatives X).filter (admissible X)).card:ℝ) ≤ (minus X (cut X)).card := by
    apply Nat.cast_le.mpr
    apply card_le_card
    intro n m
    obtain ⟨p,u,v⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨p,u⟩
  have p : ((plus X (cut X)).card:ℝ) ≤
      ((positives X).filter (admissible X)).card + ((bad X).card:ℝ) + 2 := by
    exact_mod_cast remaining X x
  have h : 0.51 * forecast X < result X := by
    rw [count]
    linarith only [a,b,d,t,e,p]
  have eq : (window X).filter (fun n => pass (auxSize X 0.801) n ∧ cardFactors n ≤ 3) =
      eligible X := by
    ext n
    rw [eligible,mem_filter,mem_filter]
    rfl
  rw [eq]
  exact h

#print axioms excluded
#print axioms remaining
#print axioms positive_score
end
end GapTwo.Quad

import ClumpNumbers

namespace GapTwo.Clump
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open Strip.Survivor.Ordinary
open Strip.Triple (Y yp yl y_top)
open Wu2004MeanValue MathlibNt.SieveTheory.LinearSieve
open GapTwo.Screen
noncomputable section

def middle (X : ℕ) := (rough X 8).filter fun p =>
  cardFactors (p+2) = 4 ∨ cardFactors (p+2) = 5

theorem volumes : ∀ᶠ X : ℕ in atTop,
    volume X 3 (7/8) ≤ 0.300704 ∧ volume X 4 (7/8) ≤ 0.027083 := by
  filter_upwards [bound (by decide : 0 < 100) 400] with X p
  have a := p 3 400 le_rfl
  have b := p 4 300 (by decide)
  rw [mass,show endpt 100 3 400 = 7/8 by norm_num [endpt],
    capacity,computed3] at a
  rw [mass,show endpt 100 4 300 = 7/8 by norm_num [endpt],
    capacity,computed4] at b
  constructor
  · exact a.trans (by norm_num [radix,Nat.factorial])
  · exact b.trans (by norm_num [radix,Nat.factorial])

theorem exceptions : ∀ᶠ X : ℕ in atTop,
    middle X ⊆ (good 3 X ∪ good 4 X) ∪ dup X := by
  filter_upwards [span_top.eventually (eventually_ge_atTop 8)] with X h
  have v : panel X (Screen.span X) ⊆ panel X 8 := by
    have w : edge X (Screen.span X) ≤ edge X 8 :=
      Real.rpow_le_rpow_of_exponent_le (yp X).le
        (one_div_le_one_div_of_le (by positivity) (by simpa using h))
    intro p m
    obtain ⟨i,e,r⟩ := (Barrier.head_iff (Chen.ep _ _).le).mp m
    exact (Barrier.head_iff (Chen.ep _ _).le).mpr ⟨i,e.trans w,r⟩
  intro p i
  obtain ⟨u,e⟩ := mem_filter.mp i
  by_cases s : Squarefree (p+2)
  · apply mem_union_left
    cases e with
    | inl k => exact mem_union_left _ (mem_filter.mpr ⟨u,s,k⟩)
    | inr k => exact mem_union_right _ (mem_filter.mpr ⟨u,s,k⟩)
  obtain ⟨j,a⟩ := mem_filter.mp u
  exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr
    ⟨j,Nat.Coprime.of_dvd_right (prod_dvd_prod_of_subset _ _ _ v) a⟩,s⟩)

theorem ceiling : ∀ᶠ X : ℕ in atTop, ((middle X).card:ℝ) < 1.3113 * forecast X := by
  filter_upwards [volumes,certified (by decide : 1 ≤ 3) (by decide),
    certified (by decide : 1 ≤ 4) (by decide),exceptions,
    dup_decay 0 (by norm_num : (0:ℝ) < 0.000001),eventually_gt_atTop 1] with X w a b i r x
  have p := Moving.positive x
  have k := (card_le_card i).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have t := (Nat.cast_le (α:=ℝ)).mpr k
  push_cast at t
  rw [pow_zero,one_mul] at r
  linarith only [p,t,r,a,b,mul_le_mul_of_nonneg_left w.1 p.le,
    mul_le_mul_of_nonneg_left w.2 p.le]

#print axioms volumes
#print axioms exceptions
#print axioms ceiling
end
end GapTwo.Clump

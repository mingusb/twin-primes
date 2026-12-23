import SiftHull

namespace GapTwo.Sift
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple
open ArithmeticFunction hiding log
open GapTwo.Chen GapTwo.Lift GapTwo.Moments
open scoped Topology
noncomputable section

def meets (b u n : ℝ) (X : ℕ) : Prop :=
  ((full X).card:ℝ) ≤ b*forecast X ∧ ((half X).card:ℝ) ≤ u*forecast X ∧
    ((live X).card:ℝ) ≤ n*forecast X

theorem total_cap {b u n : ℝ} {X : ℕ} (x : 1 < X) (m : meets b u n X) :
    tax X ≤ cap b u n * forecast X := by
  have f : (half X).card + (full X).card = (live X).card :=
    card_filter_add_card_filter_not _
  obtain ⟨a,d,e⟩ := m
  rw [←f,Nat.cast_add,add_comm] at e
  have g := cap_upper (Nat.cast_nonneg _) a d e
  have c := (Moving.positive x).le
  rw [cap,min_mul_of_nonneg _ _ c,min_mul_of_nonneg _ _ c,
    add_mul,div_mul_eq_mul_div,div_mul_eq_mul_div,add_mul]
  unfold tax
  exact g

theorem from_caps (b u n : ℝ) :
    ∀ᶠ X : ℕ in atTop, meets b u n X →
      (0.343248-cap b u n)*forecast X ≤ (Soft.twins X).card := by
  filter_upwards [first,eventually_gt_atTop 1] with X h x
  intro m
  rw [split] at h
  linarith only [h,total_cap x m]

theorem from_caps_goal {b u n : ℝ} (p : cap b u n < 0.343248)
    (g : arbitrarily (meets b u n)) : Shared.Goal := by
  obtain ⟨k,e⟩ := eventually_atTop.mp (from_caps b u n)
  intro N
  obtain ⟨X,x,m⟩ := g (k+N+2)
  have h := (mul_pos (sub_pos.mpr p) (Moving.positive (by omega : 1 < X))).trans_le
    (e X (by omega) m)
  obtain ⟨w,s⟩ := card_pos.mp (Nat.cast_pos.mp h)
  obtain ⟨i,j⟩ := mem_filter.mp s
  obtain ⟨d,l⟩ := mem_filter.mp i
  exact ⟨w,(show N ≤ X by omega).trans_lt (mem_Ioc.mp d).1,l,j⟩

theorem two_caps :
    cap 0.2 0.5 0.44 = 0.32 ∧ 0.343248-cap 0.2 0.5 0.44 = 0.023248 ∧
    0.343248 < cap 0.2 0.5 0.7 ∧ 0.343248 < cap 0.44 0.44 0.44 := by
  norm_num [cap,min_def]

#print axioms total_cap
#print axioms from_caps
#print axioms from_caps_goal
#print axioms two_caps
end
end GapTwo.Sift

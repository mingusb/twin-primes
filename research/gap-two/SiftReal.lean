import SiftThreshold

namespace GapTwo.Sift
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple
open ArithmeticFunction hiding log
open GapTwo.Chen GapTwo.Lift GapTwo.Moments
open scoped Topology
noncomputable section

def inputs (b u n g w : ℝ) (X : ℕ) : Prop :=
  meets b u n X ∧ g*forecast X ≤ gain X ∧ ((countAt X 1):ℝ) < w*forecast X

def budget (d : ℝ) := 4*d-0.347855428057

theorem table {b u n g w : ℝ} :
    ∀ᶠ X : ℕ in atTop, inputs b u n g w X →
    allowed b u n w g ((full X).card/forecast X) ((half X).card/forecast X)
      ((out X).card/forecast X) := by
  filter_upwards [eventually_gt_atTop 1] with X x
  rintro ⟨⟨a,e,t⟩,l,y⟩
  have p := Moving.positive x
  have f : (half X).card+(full X).card = (live X).card :=
    card_filter_add_card_filter_not _
  rw [←f,Nat.cast_add,add_comm] at t
  refine ⟨by positivity,by positivity,by positivity,(div_le_iff₀ p).mpr a,
    (div_le_iff₀ p).mpr e,?_,?_,?_⟩
  · rw [←add_div]
    exact (div_le_iff₀ p).mpr t
  · rw [←add_div,←add_div,←split_count]
    exact (div_lt_iff₀ p).mpr y
  rw [div_right_comm,←add_div]
  exact (le_div_iff₀ p).mpr l

theorem prime_count {b u n g w y : ℝ} (c : clears b u n w g y) :
    ∀ᶠ X : ℕ in atTop, inputs b u n g w X →
      y*forecast X < (Soft.twins X).card := by
  filter_upwards [table (b:=b) (u:=u) (n:=n) (g:=g) (w:=w),first,
    eventually_gt_atTop 1] with X h f x
  intro i
  have p := Moving.positive x
  apply (lt_div_iff₀ p).mp
  apply unbounded_test (h i) _ c
  rw [div_right_comm ((half X).card:ℝ),←add_div,←add_div,le_div_iff₀ p]
  rw [split,tax] at f
  linarith only [f]

theorem primes {b u n g w : ℝ} (c : clears b u n w g 0)
    (e : arbitrarily (inputs b u n g w)) : Shared.Goal := by
  obtain ⟨k,h⟩ := eventually_atTop.mp (prime_count c)
  intro N
  obtain ⟨X,x,a⟩ := e (k+N)
  have f := h X (by omega) a
  rw [zero_mul] at f
  obtain ⟨w,s⟩ := card_pos.mp (Nat.cast_pos.mp f)
  obtain ⟨i,j⟩ := mem_filter.mp s
  obtain ⟨d,l⟩ := mem_filter.mp i
  exact ⟨w,(show N ≤ X by omega).trans_lt (mem_Ioc.mp d).1,l,j⟩

theorem two_sources :
    clears 0.2 1 1 (budget 0.2) 0 0.0171757140285 ∧
    ¬ clears 0.2 1 1 (budget 0.2) 0 0.0171757140286 ∧
    ¬ clears 1 1 1 (budget 0.2) 0 0 ∧
    0.343248 < cap 0.2 1 1 := by
  norm_num [clears,budget,cap,min_def]

#print axioms table
#print axioms prime_count
#print axioms primes
#print axioms two_sources
end
end GapTwo.Sift

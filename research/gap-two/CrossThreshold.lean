import CrossRule

namespace GapTwo.Cross
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen hiding charge depth
open GapTwo.Lift hiding charge depth target
open GapTwo.Moments
open GapTwo.Profile
open ArithmeticFunction hiding log
open scoped Topology
open GapTwo.Paired
noncomputable section

def cost (m : ℕ) (z : ℝ) (i : Row) :=
  2*i.scale*Paired.frontier i.m i.scale (if i.m=m then z else 0) /
    (z*Chen.term i.m i.scale i.m)

theorem least {A : Type} [LinearOrder A] {R : Set Row} (f : R.Finite) (q : R.Nonempty)
    (g : Row → A) : ∃ i ∈ R, ∀ k ∈ R, g i ≤ g k := by
  obtain ⟨x,e⟩ := q
  obtain ⟨i,h,c⟩ := f.toFinset.exists_min_image g ⟨x,f.mem_toFinset.mpr e⟩
  exact ⟨i,f.mem_toFinset.mp h,fun k r => c k (f.mem_toFinset.mpr r)⟩

theorem configure {R : Set Row} {y : ℝ} (f : R.Finite) (q : R.Nonempty)
    (u : ∀ i ∈ R, Row.positive i) (p : 0 ≤ y) :
    ∃ (P : PlanAt) (k b : Row), k ∈ R ∧ b ∈ R ∧ P.y=y ∧ P.m=k.m ∧ P.z=quota b k.m ∧
      ∀ i ∈ R, k.index ≤ i.index ∧ P.z ≤ quota i k.m ∧ cost P.m P.z i ≤ P.C := by
  obtain ⟨k,h,l⟩ := least f q Row.index
  obtain ⟨b,t,v⟩ := least f q (fun i => quota i k.m)
  have z := quota_bounds (u b t) k.m
  obtain ⟨N,c⟩ := (f.image (cost k.m (quota b k.m))).bddAbove
  refine ⟨⟨k.m,quota b k.m,max 1 N,y,by unfold Row.m;omega,z.1,z.2,
    zero_lt_one.trans_le (le_max_left _ _),p⟩,k,b,h,t,rfl,rfl,rfl,?_⟩
  exact fun i e => ⟨l i e,v i e,(c (Set.mem_image_of_mem _ e)).trans (le_max_right _ _)⟩

namespace PlanAt
variable (P : PlanAt)

theorem accepts {i : Row} (p : i.positive) (s : P.m ≤ i.m) (z : P.z ≤ quota i P.m)
    (c : Cross.cost P.m P.z i ≤ P.C) (b : P.price i.m i.scale ≤ P.y + i.deficit) :
    ∀ᶠ X : ℕ in atTop, i.accepts X (P.tableAt X) := by
  have w : ∀ᶠ X : ℕ in atTop, ∀ v ∈ i.cap,
      dropAt (sample X (P.tableAt X)) i.m (i.scale/Drift.scale X) ≤ v*forecast X := by
    cases h:i.cap with
    | none => simp
    | some v =>
      have t : i.m=P.m → P.z ≤ i.scale*v/Chen.term i.m i.scale i.m := by
        intro e
        rw [←e] at z
        exact z.trans (quota_cap h)
      rw [Cross.cost,div_le_iff₀ (mul_pos P.part (lead_positive p.1 _)),←mul_assoc P.C] at c
      filter_upwards [P.capped p.1 (p.2 v h) s t c] with X a
      simpa only [Option.mem_some_iff,forall_eq',Row.m] using a
  exact (P.deficit p.1 s b).and w

theorem from_pair {k b i : Row} (e : P.m=k.m) (r : P.z=quota b k.m)
    (a : k.index ≤ i.index) (v : k.index ≤ b.index) :
    P.price i.m i.scale = allowance i k ∨ P.price i.m i.scale = allowance i b := by
  rcases a.eq_or_lt with t|t
  · have s : k.m=i.m := by unfold Row.m;rw [t]
    right
    rw [price,zAt,e,s,if_pos rfl,r,s,allowance,if_neg (by omega : ¬ b.index < i.index)]
  left
  have s : i.m≠k.m := by unfold Row.m;omega
  rw [price,zAt,e,if_neg s,allowance,if_pos t,Paired.coefficient,Paired.frontier]
  ring

end PlanAt

#print axioms least
#print axioms configure
#print axioms PlanAt.accepts
#print axioms PlanAt.from_pair
end
end GapTwo.Cross

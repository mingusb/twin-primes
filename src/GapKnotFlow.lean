import GapKnotTarget

/-! A monotone map from any future collection of five nonnegative
moment bounds into the price test. The final step instantiates it on
the two sums in SY Lemma 3.981. -/
namespace PrimeWindows.Gap.Knots
open Finset Classical
noncomputable section

open Split

def Refines (a b : Row) : Prop :=
  (0 ≤ a.v ∧ a.v ≤ b.v) ∧ (0 ≤ a.u ∧ a.u ≤ b.u) ∧ a.f ≤ b.f ∧
  (0 ≤ a.p ∧ a.p ≤ b.p) ∧ (0 ≤ a.q ∧ a.q ≤ b.q)

theorem transfers {P W : ℝ} {m : Projection.LossData P W} {a b g : Row}
    (e : Refines a b) (t : Bounds m a g) : Bounds m b g := by
  obtain ⟨⟨v,V⟩,⟨u,U⟩,F,⟨p,L⟩,⟨q,R⟩⟩ := e
  have bv := v.trans V
  have bu := u.trans U
  have l : expense a.v a.p ≤ expense b.v b.p := by
    unfold expense
    gcongr
  have r : expense a.u a.q ≤ expense b.u b.q := by
    unfold expense
    gcongr
  exact ⟨⟨t.linearV.trans (add_le_add_left l _),t.linearU.trans (add_le_add_left r _)⟩,
    t.V.trans (add_le_add_left V _), t.U.trans (add_le_add_left U _),
    t.F.trans (add_le_add_left F _)⟩

variable {ι κ : Type*}
def row (s : Finset ι) (x : ι → Slot → ℝ) (t : Finset κ) (y : κ → Slot → ℝ) : Row :=
  ⟨sumSq s x aV,sumSq s x aU,sumSq s x jointMax,sumSq t y topV,sumSq t y topU⟩

theorem nonnegative (s : Finset ι) (x : ι → Slot → ℝ) (f : Line → ℝ) : 0 ≤ sumSq s x f :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem table {s : Finset ι} {x : ι → Slot → ℝ} {t : Finset κ} {y : κ → Slot → ℝ}
    (ny : ∀ i ∈ t, ∀ j, 0 ≤ y i j)
    (v : sumSq s x aV ≤ 0.01392079908) (u : sumSq s x aU ≤ 0.01121541628)
    (p : sumSq t y refV ≤ 0.26317547635) (q : sumSq t y refU ≤ 0.15876768854) :
    Refines (row s x t y) sharp := by
  obtain ⟨k,l⟩ := projected_rows ny p q
  exact ⟨⟨nonnegative _ _ _,v⟩,⟨nonnegative _ _ _,u⟩,smaller_difference v u,
    ⟨nonnegative _ _ _,k⟩,⟨nonnegative _ _ _,l⟩⟩

theorem from_rows {s : Finset ι} {x : ι → Slot → ℝ} {t : Finset κ} {y : κ → Slot → ℝ}
    (ny : ∀ i ∈ t, ∀ j, 0 ≤ y i j)
    (v : sumSq s x aV ≤ 0.01392079908) (u : sumSq s x aU ≤ 0.01121541628)
    (p : sumSq t y refV ≤ 0.26317547635) (q : sumSq t y refU ≤ 0.15876768854)
    {P W : ℝ} {m : Projection.LossData P W} (h : Bounds m (row s x t y) grid) :
    (1+rate)*W < P := target (transfers (table ny v u p q) h)

#print axioms transfers
#print axioms table
#print axioms from_rows

end
end PrimeWindows.Gap.Knots

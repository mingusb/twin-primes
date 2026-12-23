module
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.Linarith

@[expose] public section


namespace Calculator
open MeasureTheory Set
/-- A list can have ordered, unequal weights and a distinct support for
each entry. Only the sets that are actually credited must be disjoint. -/
theorem disjoint_pack {ι X : Type*} [MeasurableSpace X] {μ : Measure X}
    (A : ι → Set X) (w : ι → ℕ) (L : ℝ) (f : X → ℝ)
    (v : List ι) (s : Set X) (ms : MeasurableSet s)
    (ok : IntegrableOn f s μ) (pos : ∀ x ∈ s, 0 ≤ f x)
    (sep : v.Pairwise fun i j => Disjoint (A i) (A j))
    (sub : ∀ i ∈ v, A i ⊆ s)
    (cost : ∀ i ∈ v, MeasurableSet (A i) ∧ (w i:ℝ)/L ≤ ∫ x in A i, f x ∂μ) :
    (((v.map w).sum : ℕ):ℝ)/L ≤ ∫ x in s, f x ∂μ := by
  induction v generalizing s with
  | nil => simpa using setIntegral_nonneg (μ:=μ) ms pos
  | cons i v ih =>
    obtain ⟨p,q⟩ := List.pairwise_cons.mp sep
    have a := sub i (by simp)
    have g := cost i (by simp)
    have h := ih (s \ A i) (ms.diff g.1) (ok.mono_set sdiff_subset)
      (fun x hx => pos x hx.1) q
      (fun j hj x hx => ⟨sub j (by simp [hj]) hx, fun hi =>
        disjoint_left.mp (p j hj) hi hx⟩)
      (fun j hj => cost j (by simp [hj]))
    rw [setIntegral_sdiff g.1 ok a] at h
    rw [List.map_cons,List.sum_cons,Nat.cast_add,add_div]
    linarith only [g.2,h]
end Calculator

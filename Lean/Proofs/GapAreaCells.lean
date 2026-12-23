module
public import GapGridCuts
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section


/-! Integrate the rational majorant by upper rectangles. All
endpoints here are integer coordinates in the 10^(-9) scale. -/
namespace PrimeWindows.Gap.Renewal
open Real MeasureTheory Set
noncomputable section


def curve (p : Cubic) (x : ℝ) := rational p x * K

theorem on_range (p : Cubic) {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) :
    IntervalIntegrable (curve p) volume a b :=
  ((continuous (p := p) ha hb).mul continuousOn_const).intervalIntegrable

theorem rectangle {p : Cubic} (h : Valid p) {a b : ℕ} (l : a ≤ b) :
    (∫ x in (a:ℝ)..b, curve p x) ≤ (↑(value p a * (b-a)):ℝ) := by
  have z : (a:ℝ) ≤ b := by exact_mod_cast l
  have e := intervalIntegral.integral_mono_on z (on_range p (Nat.cast_nonneg a) z)
    (intervalIntegrable_const (c := (value p a:ℝ)))
    (fun _ hx => majorant h hx.1)
  rw [intervalIntegral.integral_const,smul_eq_mul] at e
  rw [Nat.cast_mul,Nat.cast_sub l,mul_comm (value p a:ℝ)]
  exact e

theorem grid_area {p : Cubic} (h : Valid p) {a b : ℕ} {l : List ℕ}
    (asc : (a::l).Pairwise (· < ·)) (hi : ∀ i ∈ l, i ≤ b) (last : a=b ∨ b ∈ l) :
    (∫ x in (a:ℝ)..b, curve p x) ≤ (fromPoints p a l:ℝ) := by
  induction l generalizing a with
  | nil =>
    have e : a = b := last.resolve_right (by simp)
    simp [e,fromPoints]
  | cons k l ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp asc
    have ak : a ≤ k := (first _ (by simp : k ∈ k::l)).le
    have kb := hi k (by simp)
    have fin : k=b ∨ b ∈ l := by
      rcases last with t|t
      · exact Or.inl (by omega)
      simpa [eq_comm] using t
    have w := ih rest (fun i e => hi i (by simp [e])) fin
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (on_range p (Nat.cast_nonneg a) (show (a:ℝ) ≤ k by exact_mod_cast ak))
      (on_range p (Nat.cast_nonneg k) (by exact_mod_cast kb)),
      fromPoints,Nat.cast_add]
    exact add_le_add (rectangle h ak) w

theorem interval_cells {p : Cubic} (h : Valid p) {a b : ℕ} (le : a ≤ b) (endpt : b ∈ points) :
    (∫ x in (a:ℝ)..b, curve p x) ≤ (fromPoints p a (betweenPoints a b):ℝ) := by
  apply grid_area h
  · apply List.pairwise_cons.mpr
    refine ⟨?_,List.Pairwise.filter _ ordered⟩
    intro k hk
    exact (of_decide_eq_true (List.mem_filter.mp hk).2).1
  · intro k hk
    exact (of_decide_eq_true (List.mem_filter.mp hk).2).2
  · rcases le.eq_or_lt with r|r
    · exact .inl r
    exact .inr (List.mem_filter.mpr ⟨endpt,decide_eq_true ⟨r,le_rfl⟩⟩)

#print axioms grid_area
#print axioms interval_cells

end
end PrimeWindows.Gap.Renewal

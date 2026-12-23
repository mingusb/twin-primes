import SieveExchange

/-! How much information survives aggregation? -/
namespace SieveComposition
open SieveKit SieveExchange Finset

theorem subset_cost {l r L R : List Screen} (a : ∀ t ∈ l, t ∈ L)
    (b : ∀ t ∈ r, t ∈ R) (X q : ℕ) :
    (counted L R).amount X q ≤ (counted l r).amount X q := by
  simp only [counted]
  apply card_le_card
  intro u hu
  obtain ⟨i,w,left,right⟩ := mem_filter.mp hu
  refine mem_filter.mpr ⟨i,w,?_,?_⟩
  · exact List.all_eq_true.mpr fun t ht => List.all_eq_true.mp left t (a t ht)
  · refine right.imp_right fun h => ?_
    exact List.all_eq_true.mpr fun t ht => List.all_eq_true.mp h t (b t ht)

/-- J may include more tests, but must include all the tests of A and B. -/
theorem ordering {a b j c d k : List Screen} (X y : ℕ)
    (l : ∀ t ∈ a ++ b, t ∈ j) (r : ∀ t ∈ c ++ d, t ∈ k) :
    cost (counted j k) X y ≤ cost (combine (counted a c) (counted b d)) X y ∧
    cost (combine (counted a c) (counted b d)) X y ≤
      min (cost (counted a c) X y) (cost (counted b d) X y) := by
  refine ⟨sum_le_sum fun q _ => ?_, cost_le _ _ _ _⟩
  change (counted j k).amount X q ≤
    min ((counted a c).amount X q) ((counted b d).amount X q)
  exact le_min
    (subset_cost (fun t h => l t (List.mem_append_left b h))
      (fun t h => r t (List.mem_append_left d h)) X q)
    (subset_cost (fun t h => l t (List.mem_append_right a h))
      (fun t h => r t (List.mem_append_right c h)) X q)

def three : Cost :=
  let checks := [divisor 2, divisor 3, divisor 5]
  counted checks checks

theorem comparison (X y : ℕ) :
    cost three X y ≤ cost (combine (residues 3) (residues 5)) X y ∧
    cost (combine (residues 3) (residues 5)) X y ≤
      min (cost (residues 3) X y) (cost (residues 5) X y) := by
  unfold three residues
  apply ordering <;> simp

#print axioms ordering
#print axioms comparison
end SieveComposition

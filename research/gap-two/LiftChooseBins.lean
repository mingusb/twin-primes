import LiftHeavy

namespace GapTwo.Lift
open Strip Finset Filter Real Classical
open GapTwo.Moments
noncomputable section

theorem uniform_weights (B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ s ∈ (range B).powerset, ∀ J ∈ range B,
    0 < J → (∀ j ∈ s, j < J) →
    ∃ w, representation (insert J s) s.card (ratioRate X) C w := by
  let R (C : ℝ) (s : Finset ℕ) (J X : ℕ) := 0 < J → (∀ j ∈ s, j < J) →
    ∃ w, representation (insert J s) s.card (ratioRate X) C w
  have t (s : Finset ℕ) (J : ℕ) : ∀ᶠ C : ℝ in atTop, ∀ᶠ X : ℕ in atTop, R C s J X := by
    by_cases d : 0 < J ∧ ∀ j ∈ s, j < J
    · obtain ⟨D,_,v⟩ := weights_exist d.1 d.2
      filter_upwards [eventually_ge_atTop D] with C h
      filter_upwards [v] with X e
      obtain ⟨w,f,g,m⟩ := e
      exact fun _ _ => ⟨w,f,g,fun j u => (m j u).trans h⟩
    exact Eventually.of_forall fun _ => Eventually.of_forall fun _ a b => False.elim (d ⟨a,b⟩)
  have h := (eventually_all_finset (range B).powerset).mpr fun s _ =>
    (eventually_all_finset (range B)).mpr fun J _ => t s J
  obtain ⟨C,p,c⟩ := ((eventually_gt_atTop (0:ℝ)).and h).exists
  exact ⟨C,p,(eventually_all_finset _).mpr fun s e =>
    (eventually_all_finset _).mpr fun J m => c s e J m⟩

theorem choose_columns (K n : ℕ) {R : ℕ → Prop}
    (v : ∀ i ≤ n, ∃ j ∈ Icc (K+3*i) (K+3*i+2), R j) :
    ∃ (s : Finset ℕ) (J : ℕ), s.card = n ∧ K+3*n ≤ J ∧ J ≤ K+3*n+2 ∧
    (∀ j ∈ s, j < J) ∧ (∀ j ∈ insert J s, K ≤ j ∧ R j) := by
  induction n with
  | zero =>
    obtain ⟨J,b,d⟩ := v 0 le_rfl
    obtain ⟨p,q⟩ := mem_Icc.mp b
    exact ⟨∅,J,rfl,p,q,by simp,by simpa using And.intro (show K ≤ J by omega) d⟩
  | succ n ih =>
    obtain ⟨s,J,c,_,u,f,b⟩ := ih (fun _ e => v _ (by omega))
    obtain ⟨J',w,d⟩ := v (n+1) le_rfl
    obtain ⟨p,q⟩ := mem_Icc.mp w
    refine ⟨insert J s,J',?_,p,q,?_,?_⟩
    · rw [card_insert_of_notMem (fun e => (f J e).false),c]
    · intro j t
      rcases mem_insert.mp t with rfl|r
      · omega
      have := f j r
      omega
    intro j t
    rcases mem_insert.mp t with rfl|r
    · exact ⟨by omega,d⟩
    exact b j r

#print axioms uniform_weights
#print axioms choose_columns
end
end GapTwo.Lift

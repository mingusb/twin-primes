module
public import Strip.LevelPrices

@[expose] public section


/-! The same logarithmic loss works for every fixed level. A separate
signed sum must be evaluated at each level. The eventual threshold may
depend on the level. -/
namespace Strip.Survivor.Ordinary
open Filter Classical Finset
noncomputable section

def err (X : ℕ) (B α : ℝ) := largeError X (edge X B) (power X α)
def goodEdge (B : ℝ) : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    smallError X (edge X B) ≤ ε*forecast X

theorem supply_at {B α c : ℝ} (g : goodEdge B) (p : 6/11 < α) (q : α ≤ 5/8)
    (b : c < coefficient α) : ∀ᶠ X : ℕ in atTop,
    c*forecast X + err X B α ≤ ((Survivor.rows X).card:ℝ) := by
  have t := half_pos (sub_pos.mpr b)
  filter_upwards [g _ t,main p q t,eventually_ge_atTop 8] with X e m x
  have w := Strip.Survivor.split x (edge X B) (power X α)
  unfold err
  linarith only [e,m,w]

theorem margin_at {B α c : ℝ} (g : goodEdge B) (p : 6/11 < α) (q : α ≤ 5/8)
    (b : c < coefficient α) : ∀ᶠ X : ℕ in atTop,
    (c-0.304805786602-5*0.08000266684)*forecast X + err X B α +
    (Triple.target X).card + 5*(Strip.rows X).card ≤ ((Survivor.rows X).card:ℝ) := by
  filter_upwards [supply_at g p q b,Triple.explicit,Joint.near_bound] with X h d n
  linarith only [h,d,n]

theorem four {α : ℝ} (p : α < 27/44) (B : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ s ∈ large X (edge X B) (power X α), 4 ≤ s.card := by
  obtain ⟨θ,t,u⟩ := exists_between
    (show max ((3/11+2*α)/3) (1/3) < (1:ℝ)/2 from
      max_lt (by linarith) (by norm_num))
  obtain ⟨l,h⟩ := max_lt_iff.mp t
  filter_upwards [above_edge B (by linarith) u,depth h.le
    (by linarith : (3:ℝ)/11+2*α < 3*θ)] with X v w
  exact fun s m => w s (v _ m)

theorem simultaneous :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ X : ℕ in atTop,
      (0.022463559633 * forecast X + err X B 0.613636363 +
        (Triple.target X).card + 5*(Strip.rows X).card ≤ ((Survivor.rows X).card:ℝ)) ∧
      (∀ s ∈ large X (edge X B) (power X 0.613636363), 4 ≤ s.card) ∧
      (0.114167676437 * forecast X + err X B 0.625 +
        (Triple.target X).card + 5*(Strip.rows X).card ≤ ((Survivor.rows X).card:ℝ)) := by
  obtain ⟨B,b,h⟩ := uniform
  refine ⟨B,b,?_⟩
  filter_upwards [margin_at h (by norm_num) (by norm_num) sweep4,
    four (α:=0.613636363) (by norm_num) B,
    margin_at h (by norm_num) (by norm_num) sweep6] with X r d s
  exact ⟨by linarith only [r],d,by linarith only [s]⟩

#print axioms margin_at
#print axioms four
#print axioms simultaneous
end
end Strip.Survivor.Ordinary

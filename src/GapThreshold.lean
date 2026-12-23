import GapExchange

/-! A sharp test of what a mean count and equal one-position marginals
alone can force. This is a model of the summary statistics only. -/
namespace PrimeWindows.Gap
open Finset
noncomputable section

def interior := (offsets.erase 0).erase 176

theorem endpoints :
    (0:ℕ) ∈ offsets ∧ 176 ∈ offsets ∧ interior.card = 36 ∧
    ∀ a ∈ offsets, ∀ b ∈ offsets, 174 < b-a → a = 0 ∧ b = 176 := by
  decide +kernel

/-- Probabilities for an empty draw, a singleton at either end, a
singleton in each of the 36 interior positions and the endpoint pair.
There is no room for a third position when all distances exceed 174. -/
def EndLaw (ρ empty left right inner both : ℝ) : Prop :=
  0 ≤ empty ∧ 0 ≤ left ∧ 0 ≤ right ∧ 0 ≤ inner ∧ 0 ≤ both ∧
  empty + left + right + (interior.card:ℝ)*inner + both = 1 ∧
  left + both = ρ/38 ∧ right + both = ρ/38 ∧ inner = ρ/38

theorem threshold {ρ : ℝ} (h : 1 ≤ ρ) :
    (∃ e l r i b, EndLaw ρ e l r i b) ↔ ρ ≤ 38/37 := by
  constructor
  · rintro ⟨e,l,r,i,b,prob⟩
    unfold EndLaw at prob
    rw [endpoints.2.2.1,Nat.cast_ofNat] at prob
    rcases prob with ⟨a,c,_,_,_,z,_,y,k⟩
    linarith
  · intro hi
    refine ⟨0,ρ/38-(ρ-1),ρ/38-(ρ-1),ρ/38,ρ-1,?_⟩
    unfold EndLaw
    rw [endpoints.2.2.1,Nat.cast_ofNat]
    constructor
    · exact le_rfl
    repeat' first | apply And.intro | linarith

theorem observed {ρ : ℝ} (h : 1 ≤ ρ) (limit : ρ ≤ 1.000007) :
    (∃ e l r i b, EndLaw ρ e l r i b) ∧
    ∀ d : ℕ, 1 ≤ d → d ≤ 87 → 2*d < 176 := by
  exact ⟨(threshold h).mpr (by linarith),fun d _ _ => by omega⟩

theorem five_scores :
    ∀ r ∈ ([(9174338282312413427:ℝ)/9174282464004660000,
      2293555051011684029/2293550317974080000,
      9174169905289839413/9174160675842160000,
      9174149254691085339/9174140377815070000,
      2293532693337285337/2293532557200382500] : List ℝ),
    1.000000059356864 < r ∧ r ≤ 1.000007 := by
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with (rfl|rfl|rfl|rfl|rfl) <;> norm_num

/-- With a new upper estimate on the endpoint coincidence, subtract
that loss from the mean. The remainder must exceed one. -/
theorem required {ρ e l r i b : ℝ} (law : EndLaw ρ e l r i b) :
    ρ-1 ≤ b := by
  unfold EndLaw at law
  rw [endpoints.2.2.1,Nat.cast_ofNat] at law
  rcases law with ⟨a,_,_,_,_,z,w,y,k⟩
  linarith

#print axioms threshold
#print axioms five_scores
#print axioms required
end
end PrimeWindows.Gap

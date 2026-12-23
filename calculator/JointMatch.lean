import Strip.JointSpec
import TripleMatch
import SurvivorMatch

/-! Identity checks for the combined theorem and the exact unbounded
twin-prime goal. The proof of Strip.Joint.Claim is in Strip.Joint. -/
namespace Calculator.ChenBridge.Combined
open ShiftTest Filter PrimeWindows.Benchmark Classical
noncomputable section

theorem counts (X : ℕ) :
    (Strip.Joint.twinSet X).card = T X ∧
    Strip.Joint.pool X = Nested.pool Nested.base X ∧
    Strip.Joint.far X = Nested.far Nested.base X ∧
    Strip.Joint.possible X = Nested.pool strict X := by
  have k : Strip.Joint.base X = Nested.rows Nested.base X := by
    ext p
    unfold Strip.Joint.base Nested.rows
    rw [Finset.mem_filter,Finset.mem_filter]
    simp only [Nested.keep,Nested.base,pow_one]
    rfl
  refine ⟨?_,?_,?_,?_⟩
  · unfold Strip.Joint.twinSet T
    congr 1
    ext p
    rw [Finset.mem_filter,Finset.mem_filter]
    rfl
  · unfold Strip.Joint.pool
    rw [k]
    rfl
  · unfold Strip.Joint.far
    rw [k]
    rfl
  · unfold Strip.Joint.possible
    rw [Survivors.exact_rows]
    rfl

def value (X : ℕ) (θ f : ℝ) (D : Finset ℕ → ℝ) : ℝ :=
  (1-f) * (Sieve.lowerMain (Survivors.rosser X D) + Strip.Survivor.largeError X θ D -
     0.304805786602*forecast X) - 0.08000266684*forecast X -
     ((Nested.far Nested.base X:ℝ) - f*Nested.pool Nested.base X)

theorem identical : Strip.Joint.Claim ↔
    ∀ θ : ℝ, 0 ≤ θ → θ < 1/2 →
    ∀ᶠ X : ℕ in atTop, ∀ (D : Finset ℕ → ℝ) (f : ℝ), 0 ≤ f → f ≤ 1 →
      value X θ f D ≤ (T X:ℝ) := by
  unfold Strip.Joint.Claim Strip.Joint.score Strip.Joint.signedSupply value
  simp only [fun X => (counts X).1, fun X => (counts X).2.1, fun X => (counts X).2.2.1,
    Survivors.main]
  rfl

theorem criterion (joint : Strip.Joint.Claim) {θ : ℝ} (p : 0 ≤ θ) (q : θ < 1/2)
    (positive : ∀ B, ∃ X ≥ B, ∃ D f, 0 ≤ f ∧ f ≤ 1 ∧ 0 < value X θ f D) :
    PaperLib.Nat.TwinPrimeConjecture := by
  apply TwinSpecification.unbounded.mpr
  obtain ⟨n,H⟩ := eventually_atTop.mp (identical.mp joint θ p q)
  intro b
  obtain ⟨X,big,D,f,l,u,k⟩ := positive (max n b)
  have m := k.trans_le (H X (by omega) D f l u)
  obtain ⟨r,hr⟩ := Finset.card_pos.mp (Nat.cast_pos.mp m)
  obtain ⟨s,t⟩ := Finset.mem_filter.mp hr
  exact ⟨r,lt_of_le_of_lt (by omega : b ≤ X) (inside.mp s).1,t⟩

#print axioms counts
#print axioms identical
#print axioms criterion
end
end Calculator.ChenBridge.Combined

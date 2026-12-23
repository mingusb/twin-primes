import Strip.SurvivorWeights
import ChenTransfer

/-! Match the actual support, signed main term and error of the shared
Rosser construction to the calculator. The independent analytic build
proves Strip.Survivor.survivor_bound using the pinned goldbach-lean.
The two remaining estimates concern the density sum and the signed
discrepancy on moduli above X^θ. -/
namespace Calculator.ChenBridge.Survivors
open Finset Filter Classical
open Strip.Survivor
noncomputable section

theorem exact_rows (X : ℕ) : Strip.Survivor.rows X = Nested.rows strict X := rfl

theorem exact_remainder (X d : ℕ) : remainder X d =
    Sieve.classSize X d - Sieve.density d * (ShiftTest.primes X).card := rfl

def rosser (X : ℕ) (D : Finset ℕ → ℝ) : Sieve.Lower X where
  divisors := (sets X D).image modulus
  weight := fun d => sign d.primeFactors
  valid := by
    intro p h oddp
    rw [sum_image (Strip.Survivor.unique X D)]
    apply le_trans (le_of_eq ?_) (row (D:=D) (ShiftTest.inside.mp h).2 oddp)
    rw [active,sum_filter]
    apply sum_congr rfl
    intro s m
    rw [factors m]

theorem main (X : ℕ) (D : Finset ℕ → ℝ) :
    Sieve.lowerMain (rosser X D) = Strip.Survivor.density X D * (ShiftTest.primes X).card := by
  unfold Sieve.lowerMain rosser Strip.Survivor.density
  dsimp only
  rw [sum_image (Strip.Survivor.unique X D),sum_mul]
  apply sum_congr rfl
  intro s m
  rw [factors m, mul_assoc]
  exact congrArg (sign s * ·) (product m)

theorem error (X : ℕ) (D : Finset ℕ → ℝ) :
    Sieve.lowerError (rosser X D) =
      ∑ s ∈ sets X D, sign s * remainder X (modulus s) := by
  unfold Sieve.lowerError rosser
  dsimp only
  rw [sum_image (Strip.Survivor.unique X D)]
  apply sum_congr rfl
  intro s m
  rw [factors m,exact_remainder]

theorem bound_statement (θ ε : ℝ) :
    (∀ᶠ X : ℕ in atTop, ∀ σ : ℝ,
      Strip.Survivor.density X (level X σ) * (Strip.primes X).card + largeError X θ (level X σ) -
        ε * Strip.forecast X ≤ ((Strip.Survivor.rows X).card:ℝ)) ↔
    (∀ᶠ X : ℕ in atTop, ∀ σ : ℝ,
      Sieve.lowerMain (rosser X (level X σ)) + largeError X θ (level X σ) -
        ε * PrimeWindows.Benchmark.forecast X ≤ ((Nested.rows strict X).card:ℝ)) := by
  simp only [main]
  rfl

/-- The explicit raised level is at least the level selected on every
open cube of the calculator, including the two gated alternatives. -/
theorem branch {a : Bool} {r : Chambers.Branch} {t u v : ℝ}
    (h : Chambers.Inside a t u v) (ok : Chambers.allowed a r t u v) :
    Chambers.level r t u v ≤ raised t u v := by
  obtain ⟨_,_,_,interval⟩ := h
  cases a
  · simp only [Bool.false_eq_true,ite_false] at interval
    obtain ⟨lo,hi,edge⟩ := interval
    rw [raised,ite_eq_right lo.not_ge,ite_eq_left ⟨hi,edge⟩]
    apply le_max_of_le_right
    unfold quotientLevel
    cases r
    · exact le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
    · exact le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
    · exact le_max_of_le_left (le_max_right _ _)
    · have gate : t+2*u+v < theta (t+v) := ok.2
      rw [ite_eq_left gate]
      exact le_max_of_le_right (le_max_left _ _)
    · have gate : 2*t+u+v < theta (u+v) := ok.2
      rw [ite_eq_left gate]
      exact le_max_of_le_right (le_max_right _ _)
  · simp only [ite_true] at interval
    rw [raised,ite_eq_left interval.le]
    apply le_max_of_le_right
    cases r
    · exact le_max_left _ _
    · exact le_max_right _ _
    · cases ok
    · cases ok.1
    · cases ok.1

theorem cube_level {a : Bool} {p : Mesh.Key} {x : Mesh.Point}
    (m : p ∈ Mesh.patch a) (hx : x ∈ Mesh.cube p) :
    Chambers.baseline a x.1 + Mesh.step a p ≤ raised x.1 x.2.1 x.2.2 := by
  have h := Mesh.legal a
  obtain ⟨r,hr⟩ := h.levels p m
  obtain ⟨ok,le⟩ := hr _ _ _ (Mesh.coordinates hx)
  exact le.trans (branch (h.interior p m x hx) ok)

#print axioms exact_rows
#print axioms bound_statement
#print axioms cube_level
end
end Calculator.ChenBridge.Survivors

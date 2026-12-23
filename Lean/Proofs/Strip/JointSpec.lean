module
public import Strip.TripleSpec
public import Strip.SurvivorWeights

@[expose] public section


/-! One inequality for the three counts. The large-modulus error is kept
with its sign, and the varying share is charged on the fourth-root pool. -/
namespace Strip.Joint
open Filter Finset ArithmeticFunction Classical
noncomputable section

def base (X : ℕ) := (primes X).filter fun p => 2*X+2 < (p+2).minFac^4
def pool (X : ℕ) := ((base X).filter fun p => cardFactors (p+2) ≠ 3).card
def far (X : ℕ) :=
  ((base X).filter fun p => cardFactors (p+2) = 2 ∧ ¬closeFactors (p+2)).card
def twinSet (X : ℕ) := (Ioc X (2*X)).filter fun p => p.Prime ∧ (p+2).Prime
def possible (X : ℕ) :=
  ((Survivor.rows X).filter fun p => cardFactors (p+2) ≠ 3).card

def signedSupply (X : ℕ) (θ : ℝ) (D : Finset ℕ → ℝ) : ℝ :=
  Survivor.density X D * (primes X).card + Survivor.largeError X θ D

def score (X : ℕ) (θ f : ℝ) (D : Finset ℕ → ℝ) : ℝ :=
  (1-f) * (signedSupply X θ D - 0.304805786602 * forecast X) -
    0.08000266684 * forecast X - ((far X:ℝ) - f*pool X)

def Claim : Prop :=
  ∀ θ : ℝ, 0 ≤ θ → θ < 1/2 →
    ∀ᶠ X : ℕ in atTop, ∀ (D : Finset ℕ → ℝ) (f : ℝ), 0 ≤ f → f ≤ 1 →
      score X θ f D ≤ ((twinSet X).card:ℝ)

end
end Strip.Joint

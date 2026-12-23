module
public import Strip.SurvivorWeights
public import Strip.SurvivorAP

@[expose] public section


/-! Unconditional lower bound on the actual survivor count with the
large-modulus discrepancy retained. The Bombieri–Vinogradov estimate
holds uniformly over the choice of levels in the Rosser polynomial. -/
namespace Strip.Survivor
open Finset Real Filter Classical
noncomputable section

theorem lower {θ ε : ℝ} (p : 0 ≤ θ) (q : θ < 1/2) (e : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ D : Finset ℕ → ℝ,
      density X D * (primes X).card + largeError X θ D - ε * forecast X ≤
        ((rows X).card:ℝ) := by
  filter_upwards [distribution p q 0 e,eventually_ge_atTop 8] with X h big
  rw [pow_zero,one_mul] at h
  intro D
  exact (sub_le_sub_left h _).trans (split big θ D)


#print axioms lower
end
end Strip.Survivor

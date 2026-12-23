module
public import ProfileReserve

@[expose] public section


namespace GapTwo.Profile
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen GapTwo.Moments GapTwo.Lift
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

def assign (m k : ℕ) := if k=m then m else k+1
def carry (X p : ℕ) := max (depth X+1) (degree p)
def edits (X : ℕ) (tag : ℕ → ℕ) := (primes X).filter fun p => tag p ≠ degree p

theorem expense : ∀ᶠ X : ℕ in atTop, ((∑ k ∈ range (depth X), request X k:ℕ):ℝ) +
    (low X).card ≤ budget X := by
  filter_upwards [small_requests,low_mass,depth_small,
    Drift.scale_limit.eventually (eventually_ge_atTop 26),eventually_gt_atTop 1]
    with X h u v l x
  rw [Nat.cast_sum]
  refine (add_le_add h u).trans ?_
  rw [←add_mul,budget,pow_add,←mul_assoc (forecast X),mul_comm (_ + _)]
  have b := Moving.positive x
  apply mul_le_mul_of_nonneg_left
  · nlinarith only [v,l]
  · positivity


def bin (X : ℕ) (tag : ℕ → ℕ) (j : ℕ) :=
  ((primes X).filter fun p => tag p = j).card


end
end GapTwo.Profile

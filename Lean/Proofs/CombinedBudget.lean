module
public import PairSupply
public import MomentExamples

@[expose] public section


/-! Stack a moment bound with the mod-three injection. -/
namespace SingleBase.Pom
open Finset Real
noncomputable section

open ShiftTest ShiftTransfer SieveKit SieveFusion

/-- A failed pair cannot be charged twice, even at finite cutoffs. -/
theorem finite_bound {X j a m u : ℕ} (hx : 3 ≤ X) {s : Screen}
    (test : usesTwo s) (skip : skipsThree s)
    (t : Tuned.Ticket (2*X+2) j a m u) :
    2^a*(pairCount X s - T X) ≤ (2*j+4)*(2*X+2) :=
  (Nat.mul_le_mul_left _ (unique_count hx s skip)).trans (Tuned.bound test t)

/-- No change of population. The same screen must enforce both conditions. -/
theorem combine_gains {j e a m u g X : ℕ} (pick : Tuned.Pick j e a m u g)
    (size : 2*X+2 = 2^j) (hx : 3 ≤ X) {s : Screen}
    (test : usesTwo s) (skip : skipsThree s) :
    (∀ z, 2^(z+3*z*z) ≤ 2*X+2 → z ≤ e) ∧
    2^(g+1) * (2^e*(pairCount X s - T X)) ≤ (4*j+8)*(2*X+2) := by
  refine ⟨(pick.compare size hx test).1, ?_⟩
  have t : Tuned.Ticket (2*X+2) j a m u :=
    ⟨(Nat.pow_le_pow_right (by decide) pick.room).trans_eq size.symm,size.le,pick.price⟩
  rw [pow_succ,mul_comm (2^g),mul_assoc,←mul_assoc (2^g),←pow_add,add_comm g,←pick.rise]
  exact (Nat.mul_le_mul_left 2 (finite_bound hx test skip t)).trans_eq (by ring)

theorem at4096 {X : ℕ} (size : 2*X+2 = 2^4096) (hx : 3 ≤ X)
    {s : Screen} (test : usesTwo s) (skip : skipsThree s) :
    64 * (2^36*(pairCount X s - T X)) ≤ (4*4096+8)*(2*X+2) :=
  (combine_gains Tuned.sample4096 size hx test skip).2

def lower {X : ℕ} (s : Screen) (cap : ℕ) (h : pairCount X s - T X ≤ cap) :
    SieveKit.Floor X :=
  ⟨pairCount X s - cap, Nat.sub_le_iff_le_add.mpr (Nat.sub_le_iff_le_add'.mp h)⟩

/-- The extra tests can change from interval to interval. -/
def both (rs : List Screen) := Bank.guard (fermat 3 :: rs)

theorem split_three (rs : List Screen) : skipsThree (both rs) :=
  joint fermat_three (fermat 2 :: fermat 3 :: rs) (by simp)

def finite_floor {X j a m u : ℕ} (hx : 3 ≤ X)
    (t : Tuned.Ticket (2*X+2) j a m u) (rs : List Screen) : SieveKit.Floor X :=
  lower (both rs) (((2*j+4)*(2*X+2))/2^a) (by
    rw [Nat.le_div_iff_mul_le (by positivity),mul_comm]
    exact finite_bound hx (Bank.enforced _) (split_three rs) t)

theorem never_worse {X j a m u : ℕ} (hx : 3 ≤ X)
    (t : Tuned.Ticket (2*X+2) j a m u) (rs : List Screen) :
    (Tuned.floor hx t (fermat 3 :: rs)).value ≤ (finite_floor hx t rs).value :=
  Nat.sub_le_sub_left (Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega))) _

#print axioms at4096
#print axioms never_worse

end
end SingleBase.Pom

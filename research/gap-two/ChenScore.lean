import ChenWidth

namespace GapTwo.Chen
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple
open ArithmeticFunction hiding log
open GapTwo.Lift GapTwo.Moments
noncomputable section

def corrected (d X : ℕ) :=
  estimate (2*d+1) (ratioRate X) X + floorPrice (2*d+1)*resolution X

theorem late (d : ℕ) : ∀ᶠ X : ℕ in atTop,
    corrected d X ≤ ((Soft.twins X).card:ℝ) := by
  filter_upwards [underestimate d] with X g
  unfold corrected resolution
  rw [←mul_div_assoc]
  linarith only [g]

theorem sufficient (d : ℕ) (g : arbitrarily (fun X => 0 < corrected d X)) : Shared.Goal := by
  obtain ⟨n,t⟩ := eventually_atTop.mp (late d)
  intro N
  obtain ⟨X,x,a⟩ := g (n+N)
  have h : 0 < (Soft.twins X).card := (Nat.cast_pos (α:=ℝ)).mp
    (a.trans_le (t X (by omega)))
  obtain ⟨p,u⟩ := card_pos.mp h
  obtain ⟨i,j⟩ := mem_filter.mp u
  obtain ⟨m,z⟩ := mem_filter.mp i
  exact ⟨p,(show N ≤ X by omega).trans_lt (mem_Ioc.mp m).1,z,j⟩

theorem first_price : floorPrice 1 = 0.01608975 := by
  norm_num [floorPrice,capacity,tri,Nat.factorial]

/-- The weighted sums may fall short of the original target by
a proved amount. This is a sufficient condition, not a sign estimate. -/
theorem relaxed (g : arbitrarily (fun X =>
    Soft.mass (ratioRate X) X <
    2 * Soft.mass (ratioRate X/2) X + 0.01608975 * resolution X)) : Shared.Goal := by
  apply sufficient 0
  intro N
  obtain ⟨X,h,w⟩ := g N
  refine ⟨X,h,?_⟩
  change 0 < corrected 0 X
  unfold corrected Lift.estimate
  norm_num [extrapolate,first_price]
  linarith only [w]

#print axioms late
#print axioms sufficient
#print axioms first_price
#print axioms relaxed
end
end GapTwo.Chen

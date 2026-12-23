import PairedBound

namespace GapTwo.Paired
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen hiding charge
open GapTwo.Lift hiding charge
open GapTwo.Moments
open GapTwo.Profile
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

theorem coefficient (m : ℕ) (a : ℝ) :
    0.34325 * generator m a = 0.34325 * full m a + 0.34325 * Chen.term m a m := by
  unfold full
  ring

theorem first_credit : 0.34325 * Chen.term 1 (1/2) 1 = 0.04290625 := by
  rw [leading_term]
  norm_num [tri]

theorem first_pair_band :
    0.062590925944 < 0.34325 * generator 1 (1/2) ∧
      0.34325 * generator 1 (1/2) < 0.062590925945 := by
  rw [coefficient,first_credit]
  constructor <;> linarith only [first_band.1,first_band.2]

def gapAt (X : ℕ) :=
  Soft.mass (ratioRate X) X - Soft.mass (ratioRate X/2) X

def extra (X : ℕ) := 0.04290625 * resolution X - ratioRate X * gapAt X
def bestLower (X : ℕ) :=
  Lift.estimate 1 (ratioRate X) X + 0.019684675944 * resolution X + max 0 (extra X)

theorem equivalence {X : ℕ} (w : 0 < Drift.scale X) :
    0 < extra X ↔ gapAt X < 0.0858125 * forecast X := by
  have y : (0:ℝ) < 2*Drift.scale X := by positivity
  rw [extra,sub_pos,ratioRate,resolution,div_mul_eq_mul_div,one_mul,←mul_div_assoc,
    div_lt_div_iff₀ y w]
  constructor
  · intro h
    apply lt_of_mul_lt_mul_right _ w.le
    linarith only [h]
  intro h
  linarith only [mul_lt_mul_of_pos_right h w]

theorem better (X : ℕ) :
    bestLower X = max
      (Lift.estimate 1 (ratioRate X) X + 0.019684675944 * resolution X)
      (joined (fun t => Soft.mass t X) 1 (ratioRate X) + 0.062590925944 * resolution X) := by
  rw [bestLower,add_max,add_zero,two,extra,gapAt]
  congr 1
  norm_num [Lift.estimate,extrapolate]
  ring

theorem safe : ∀ᶠ X : ℕ in atTop, bestLower X < (Soft.twins X).card := by
  filter_upwards [adjusted 0 (by norm_num) first_pair_band.1,
    Chen.bound (by norm_num) 0 threshold] with X q h
  rw [better,ratioRate,←div_div]
  exact max_lt h q

theorem either (u : arbitrarily fun X => 0 ≤ bestLower X) : Shared.Goal := by
  obtain ⟨m,f⟩ := eventually_atTop.mp safe
  intro N
  obtain ⟨X,x,q⟩ := u (m+N)
  have w : 0 < (Soft.twins X).card := (Nat.cast_pos (α:=ℝ)).mp (q.trans_lt (f X (by omega)))
  obtain ⟨p,s⟩ := card_pos.mp w
  obtain ⟨i,j⟩ := mem_filter.mp s
  obtain ⟨k,l⟩ := mem_filter.mp i
  exact ⟨p,(show N ≤ X by omega).trans_lt (mem_Ioc.mp k).1,l,j⟩

#print axioms coefficient
#print axioms first_credit
#print axioms first_pair_band
#print axioms equivalence
#print axioms better
#print axioms safe
#print axioms either
end
end GapTwo.Paired

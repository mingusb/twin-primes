module
public import GapEndpointPrice

@[expose] public section


/-! The top-block inequality is the same pointwise test at zero
discarded coordinates. It does not require a bound on the average size
of either discarded coordinate. -/
namespace PrimeWindows.Gap.Bare.Price
open Finset Classical Progression
noncomputable section

def Linked {H : Finset ℕ} (s : Trial H) (m : Border) : Prop :=
  ∀ n ∈ s.s, ∃ z u w₀ : ℝ,
    s.t n = signed (s.y n) z (s.v n) u ∧
    (s.y n)^2-z^2 ≤ w₀ ∧
    s.w n = w₀ + (lower m (s.y n) z (s.v n) u - ((s.y n)^2-z^2))

theorem double {H : Finset ℕ} {s : Trial H} {m : Border}
    (linked : Linked s m) {C : ℝ} (ok : test m C) {n : ℕ} (hn : n ∈ s.s) :
    2*s.t n-s.w n ≤ C*(s.y n)^2 := by
  obtain ⟨z,u,w,a,b,c⟩ := linked n hn
  linarith only [a,b,c,pointwise ok (s.y n) z (s.v n) u]

theorem budget {H : Finset ℕ} {s : Trial H} {m : Border}
    (linked : Linked s m) {C : ℝ} (ok : test m C)
    (two : ∀ n ∈ s.s, (hits H n).card ≤ 2) :
    s.prime - s.total ≤ C * s.pairMass := by
  unfold Trial.prime Trial.total Trial.pairMass energy Trial.pairs
  rw [← sum_sub_distrib,sum_filter,mul_sum]
  apply sum_le_sum
  intro i hi
  have nn := s.measure i hi
  have u := two i hi
  rw [←mul_sub]
  split
  next a =>
    rw [show (hits H i).card = 2 by omega,Nat.cast_ofNat,mul_comm (s.t i),mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (double linked ok hi) nn
  next a =>
    rw [mul_zero]
    apply mul_nonpos_of_nonneg_of_nonpos nn
    rcases Nat.eq_zero_or_pos (hits H i).card with h|h
    · rw [h,Nat.cast_zero,mul_zero]
      exact sub_nonpos.mpr (s.ordinary _ hi)
    rw [show (hits H i).card = 1 by omega,Nat.cast_one,mul_one]
    exact sub_nonpos.mpr (s.minor _ hi)

def cost1 : ℝ := 0.0000062278165
def cost2 : ℝ := 0.000011714549

theorem old_floor {H : Finset ℕ} {s : Trial H}
    (linked : Linked s source) (two : ∀ n ∈ s.s, (hits H n).card ≤ 2)
    (p : 0.9553671275858655 - ε ≤ s.prime) (w : s.total ≤ 0.95536081653125+ε) :
    cost1 < s.pairMass := by
  have h := budget linked original two
  unfold ε at p w
  unfold cost1
  linarith only [h,p,w]

theorem new_floor {H : Finset ℕ} {s : Trial H}
    (linked : Linked s changed) (two : ∀ n ∈ s.s, (hits H n).card ≤ 2)
    {P W : ℝ} (d : Projection.LossData P W)
    (p : P - ε ≤ s.prime) (w : s.total ≤ W+ε) :
    cost2 < s.pairMass := by
  have h := budget linked revised two
  obtain ⟨a,b⟩ := Projection.endpoints d
  unfold ε at p w
  unfold cost2
  linarith only [h,p,w,a,b]

theorem increases :
    11.848 * baseMass < cost1 ∧ 4.258 * newMass < cost2 ∧ 1.881 * cost1 < cost2 := by
  norm_num [baseMass,newMass,cost1,cost2]

#print axioms budget
#print axioms old_floor
#print axioms new_floor
#print axioms increases
end
end PrimeWindows.Gap.Bare.Price

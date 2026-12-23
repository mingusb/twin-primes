import PeriodicTrap
import ScaleUpper
import OneCharge

/-! At arbitrarily large scales, every safe screen with the given
period accepts more than R false neighbours per true twin (in counts).
It may change between scales. A twin-free interval needs no exception. -/
namespace PeriodicTrap
open Finset SieveKit ShiftTest ShiftTest.Facts ShiftTransfer Classical
noncomputable section

def hits (s : Screen) (X : ℕ) :=
  (band X).filter fun p => p.Prime ∧ s.keep (p+2) = true

theorem disjoint_count {j : ℕ} (hj : 2 ≤ j) (s : Screen) (k : ℕ) :
    T (2^j) + (misses s k j).card ≤ (hits s (2^j)).card := by
  have big : 4 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  have dis : Disjoint (truePairs (2^j)) (misses s k j) := by
    apply disjoint_left.mpr
    intro p pt pm
    exact (mem_filter.mp pm).2.2.2.2 (mem_filter.mp pt).2.2
  have sub : truePairs (2^j) ∪ misses s k j ⊆ hits s (2^j) := by
    intro p hp
    rcases mem_union.mp hp with t|u
    · obtain ⟨w,pr,pq⟩ := mem_filter.mp t
      have := (inside.mp w).1
      exact mem_filter.mpr ⟨w,pr,s.safe _ (by omega) pq⟩
    obtain ⟨w,pr,ok,_⟩ := mem_filter.mp u
    rw [pow_succ'] at w
    exact mem_filter.mpr ⟨w,pr,ok⟩
  rw [show T (2^j) = (truePairs (2^j)).card by rfl,← card_union_of_disjoint dis]
  exact card_le_card sub

/-- All quantifiers over screens follow the choice of interval. -/
theorem overwhelm {m : ℕ} (hm : 0 < m) (R k b : ℕ) :
    ∃ j > b, ∀ s : Screen, testPeriod s m (2^j) →
      R*T (2^j) < (misses s k j).card ∧
      (2^j)^2 < (misses s k j).card^3 ∧
      T (2^j) + (misses s k j).card ≤ (hits s (2^j)).card := by
  let A := 2*(modulus m k).totient
  obtain ⟨j,hj,all⟩ := plentiful hm k (b+201+A+576*A*R)
  refine ⟨j,by omega,fun s h => ?_⟩
  let f := (misses s k j).card
  have n : 2^j < A*(j+1)*f := all s h
  have jbig : 201 ≤ j := by omega
  refine ⟨?_,?_,disjoint_count (by omega) s k⟩
  · apply Nat.lt_of_mul_lt_mul_left (a:=(j+1)^2)
    calc
      _ = R*((j+1)^2*T (2^j)) := by ring
      _ ≤ R*(576*2^j) := Nat.mul_le_mul_left R (TwinUpper.quantitative jbig)
      _ ≤ R*(576*(A*(j+1)*f)) := Nat.mul_le_mul_left R (Nat.mul_le_mul_left 576 n.le)
      _ = (576*A*R)*((j+1)*f) := by ring
      _ < (j+1)*((j+1)*f) := Nat.mul_lt_mul_of_pos_right (by omega)
        (Nat.mul_pos (by omega) (Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at n; exact (Nat.zero_le _).not_gt n)))
      _ = _ := by unfold f; ring
  have t : A*(j+1) ≤ (2*j+1)^2 := by
    rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have d : (A*(j+1))^3 ≤ 2^j := by
    apply (Nat.pow_le_pow_left t 3).trans
    rw [← pow_mul]
    exact TwinUpper.room (by omega)
  apply Nat.lt_of_mul_lt_mul_left (a:=2^j)
  rw [show 2^j * (2^j)^2 = (2^j)^3 by ring]
  apply (Nat.pow_lt_pow_left n (by decide : 3 ≠ 0)).trans_le
  rw [mul_pow]
  exact Nat.mul_le_mul_right _ d

theorem trial_period {d X : ℕ} (hd : d < X) :
    testPeriod (trial d) d.factorial X := by
  intro u v hu hv eq
  apply Bool.eq_iff_iff.mpr
  simp only [trial,List.all_eq_true,List.mem_range,divisor,decide_eq_true_eq]
  have each (i : ℕ) (hi : i < d+1) : (i ∣ u ↔ i ∣ v) := by
    rcases i.eq_zero_or_pos with rfl|hp
    · simp [show u ≠ 0 by omega,show v ≠ 0 by omega]
    exact eq.dvd_iff (Nat.dvd_factorial hp (by omega))
  constructor <;> intro h i hi <;> specialize h i hi <;>
    have e := each i hi <;> simp only [e] at * <;> omega

theorem trials (d R k b : ℕ) :
    ∃ j > b, ∀ i ≤ d, R*T (2^j) < (misses (trial i) k j).card ∧
      (2^j)^2 < (misses (trial i) k j).card^3 := by
  obtain ⟨j,hj,all⟩ := overwhelm (Nat.factorial_pos d) R k (b+d)
  refine ⟨j,by omega,fun i hi => ?_⟩
  have z := all (trial i) (by
    intro u v hu hv e
    have iw : i < 2^j := lt_trans (by omega : i < j) Nat.lt_two_pow_self
    exact trial_period iw u v hu hv (e.of_dvd (Nat.factorial_dvd_factorial hi)))
  exact ⟨z.1,z.2.1⟩

#print axioms overwhelm
#print axioms trials
end
end PeriodicTrap

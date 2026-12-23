import OneTestLimit
import PeriodicBarrier

/-! Compare the numbers retained in the very same windows. Every
fixed-period screen is even given the correct prime starts. The
base-two screen can operate directly on integers. -/
namespace SingleBase
open Finset ShiftTest ShiftTransfer PeriodicTrap SieveKit SieveFusion
noncomputable section

theorem eventual_ceiling :
    ∃ B : ℕ, ∀ j ≥ B, ∀ s : Screen, usesTwo s →
      j^2*pairCount (2^j) s ≤ 577*2^j := by
  obtain ⟨B,h⟩ := uniform 1 2
  refine ⟨max 201 B,fun j le s test => ?_⟩
  obtain ⟨big,t⟩ := max_le_iff.mp le
  have z := h _ (t.trans (Nat.lt_two_pow_self (n:=j)).le) s test
  rw [Nat.log_pow (by decide : 1 < 2), mul_one] at z
  have u := (Nat.mul_le_mul_right (T (2^j))
    (Nat.pow_le_pow_left (Nat.le_succ j) 2)).trans (TwinUpper.quantitative big)
  have ok : 3 ≤ 2^j := by have := Nat.lt_two_pow_self (n:=j); omega
  rw [Nat.mul_sub_left_distrib, Nat.sub_lt_iff_lt_add (Nat.mul_le_mul_left _
    (pair_bounds ok s).1)] at z
  omega

/-- Both screens may be selected after the interval is chosen. Even
discarding an extra D X / j² rows cannot erase the separation. -/
theorem separation {m : ℕ} (hm : 0 < m) (R k D b : ℕ) :
    ∃ j > b, ∀ w : Screen, testPeriod w m (2^j) →
    ∀ s : Screen, usesTwo s → ∀ e : ℕ, j^2*e ≤ D*2^j →
      R*(pairCount (2^j) s + e) < (misses w k j).card := by
  obtain ⟨B,h⟩ := eventual_ceiling
  let A := 2*(modulus m k).totient
  obtain ⟨j,hj,t⟩ := plentiful hm k (b+B+2*A*R*(577+D))
  refine ⟨j,by omega,fun w hw s hs e he => ?_⟩
  let F := (misses w k j).card
  have p : 2^j < A*(j+1)*F := t w hw
  have fp : 0 < F := Nat.pos_of_mul_pos_left (lt_of_le_of_lt (Nat.zero_le _) p)
  have jp : 0 < j := by omega
  have row : j^2*(pairCount (2^j) s + e) ≤ (577+D)*2^j := by
    rw [mul_add,add_mul]
    exact Nat.add_le_add (h j (by omega) s hs) he
  apply Nat.lt_of_mul_lt_mul_left (a:=j^2)
  calc
    _ = R*(j^2*(pairCount (2^j) s+e)) := by ring
    _ ≤ R*((577+D)*2^j) := Nat.mul_le_mul_left _ row
    _ ≤ R*((577+D)*(A*(2*j)*F)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (p.le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))))
    _ = (2*A*R*(577+D))*(j*F) := by ring
    _ < j*(j*F) := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos jp fp)
    _ = _ := by unfold F; ring

theorem main {m : ℕ} (hm : 0 < m) (R k b : ℕ) :
    ∃ j > b, ∀ w : Screen, testPeriod w m (2^j) →
      R*pairCount (2^j) (fermat 2) < (misses w k j).card := by
  obtain ⟨j,h,t⟩ := separation hm R k 0 b
  exact ⟨j,h,fun w per => by simpa using t w per _ just_two 0 (by simp)⟩

#print axioms separation
#print axioms main
end
end SingleBase

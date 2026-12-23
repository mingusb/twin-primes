import PeriodicBarrier

/-! A comparison at the same gap and the same scale. No assertion that
twins exist is required. Even sparse repairs to a periodic screen lose
against the two-sided count with the growing trial cutoff. -/
namespace PeriodicTrap
open ShiftTest SieveKit ShiftTransfer Finset
noncomputable section

theorem dominates {m : ℕ} (hm : 0 < m) (R k b : ℕ) :
    ∃ j > b, ∀ s : Screen, testPeriod s m (2^j) →
      ∀ e : ℕ, e^3 ≤ (2^j)^2 → R*(T (2^j) + e) < (misses s k j).card := by
  let A := 2*(modulus m k).totient
  let B := b+201+576*A*(2*R)+2*R*A
  obtain ⟨j,hj,all⟩ := plentiful hm k B
  unfold B at hj
  refine ⟨j,by omega,fun s h e small => ?_⟩
  let f := (misses s k j).card
  have n : 2^j < A*(j+1)*f := all s h
  have t : 2*R*T (2^j) < f := by
    apply Nat.lt_of_mul_lt_mul_left (a:=(j+1)^2)
    calc
      _ = 2*R*((j+1)^2*T (2^j)) := by ring
      _ ≤ 2*R*(576*2^j) := Nat.mul_le_mul_left _ (TwinUpper.quantitative (by omega))
      _ ≤ 2*R*(576*(A*(j+1)*f)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ n.le)
      _ = (576*A*(2*R))*((j+1)*f) := by ring
      _ < (j+1)*((j+1)*f) := Nat.mul_lt_mul_of_pos_right (by omega)
        (Nat.mul_pos (by omega) (Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at n; exact (Nat.zero_le _).not_gt n)))
      _ = _ := by ring
  have price : A*(j+1)*(2*R) ≤ (2*j+1)^2 := by
    rw [sq, mul_comm _ (2*R),← mul_assoc]
    exact Nat.mul_le_mul (by omega) (by omega)
  have price3 : (A*(j+1)*(2*R))^3 ≤ 2^j := by
    apply (Nat.pow_le_pow_left price _).trans
    rw [← pow_mul]
    exact TwinUpper.room (by omega)
  have u : 2*R*e < f := by
    apply Nat.lt_of_mul_lt_mul_left (a:=A*(j+1))
    apply lt_of_le_of_lt _ n
    apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    rw [← mul_assoc,mul_pow,show (2^j:ℕ)^3 = 2^j*(2^j)^2 by ring]
    exact Nat.mul_le_mul price3 small
  change R*(T (2^j) + e) < f
  rw [mul_add]
  rw [mul_assoc] at t u
  omega

def dropped (X : ℕ) (s t : Screen) := hits s X \ hits t X

/-- Any repair which deletes at most X^(2/3) starts is insufficient.
The new test can depend arbitrarily on X. -/
theorem contrast {m : ℕ} (hm : 0 < m) (R b : ℕ) :
    ∃ j > b, ∀ s t : Screen, testPeriod s m (2^j) →
      (dropped (2^j) s t).card^3 ≤ (2^j)^2 →
      ∀ u : ℕ, 2*2^j+2 < (u+1)^3 →
      R*count (2^j) u < (hits t (2^j)).card := by
  obtain ⟨j,hj,univ⟩ := dominates hm (R+1) 0 (b+46)
  refine ⟨j,by omega,fun s t period sparse u size => ?_⟩
  let X := 2^j
  have big : 2^46 ≤ X := Nat.pow_le_pow_right (by decide) (by omega)
  have err := (power_cutoff big size).le
  let E := max (dropped X s t).card (count X u - T X)
  have cap : E^3 ≤ X^2 := by
    unfold E
    rcases le_total (dropped X s t).card (count X u - T X) with h|h
    · rwa [max_eq_right h]
    rwa [max_eq_left h]
  have left := univ s period E cap
  have high := disjoint_count (j:=j) (by omega) s 0
  have incl : hits s X ⊆ dropped X s t ∪ hits t X := by
    intro p hp
    by_cases h : p ∈ hits t X
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hp,h⟩)
  have c := (card_le_card incl).trans (card_union_le _ _)
  have e : count X u ≤ T X + E := by unfold E; omega
  change R * count X u < (hits t X).card
  have v : (dropped X s t).card ≤ E := le_max_left _ _
  rw [add_mul,one_mul] at left
  exact (Nat.mul_le_mul_left R e).trans_lt (by unfold X at *; omega)

#print axioms dominates
#print axioms contrast
end
end PeriodicTrap

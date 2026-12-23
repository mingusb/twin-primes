import LiftExact
import RatioPower

namespace GapTwo.Lift
open Strip Finset Filter Real Classical
open GapTwo.Moments
noncomputable section

theorem exact_count {r : ℝ} (u : 0 ≤ r) (b : r ≤ 1) (X : ℕ) :
    let m := 2*depth X+1
    ((Soft.twins X).card:ℝ) - 1 < value (depth X) r X / gain m ∧
      value (depth X) r X / gain m ≤ ((Soft.twins X).card:ℝ) := by
  intro m
  have p := dominates X
  have s : 0 < gain m := lt_of_le_of_lt (Nat.cast_nonneg _) p
  have h : debt m r X < gain m := (remainder u b m X).trans_lt
    ((mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ u b)).trans_lt p)
  rw [breakdown,lt_div_iff₀ s,div_le_iff₀ s]
  change _ ∧ gain m * _ - debt m r X ≤ _
  constructor
  · unfold m at *;linarith only [h]
  · linarith only [debt_nonnegative u m X]

def succeeds (X : ℕ) := 0 < value (depth X) (ratioRate X) X

theorem window_exact : ∀ᶠ X : ℕ in atTop,
    succeeds X ↔ ∃ p : ℕ, X < p ∧ p ≤ 2*X ∧ p.Prime ∧ (p+2).Prime := by
  filter_upwards [rate_small] with X g
  rw [succeeds,decision g.1.le g.2,card_pos]
  simp only [Finset.Nonempty,Soft.twins,primes,mem_filter,mem_Ioc,and_assoc]

theorem goal : arbitrarily succeeds ↔ Shared.Goal := by
  obtain ⟨k,h⟩ := eventually_atTop.mp window_exact
  constructor
  · intro g N
    obtain ⟨X,u,p⟩ := g (N+k)
    obtain ⟨q,v,_,a,b⟩ := (h X (by omega)).mp p
    exact ⟨q,by omega,a,b⟩
  intro g N
  obtain ⟨p,u,v,w⟩ := g (N+k+1)
  exact ⟨p-1,by omega,(h _ (by omega : k ≤ p-1)).mpr ⟨p,by omega,by omega,v,w⟩⟩

theorem dyads : (∀ N : ℕ, ∃ n ≥ N, succeeds (2^n)) ↔ Shared.Goal := by
  obtain ⟨k,h⟩ := eventually_atTop.mp window_exact
  constructor
  · intro g N
    obtain ⟨n,v,t⟩ := g (N+k)
    have l : n < 2^n := Nat.lt_two_pow_self
    obtain ⟨p,c,_,a,b⟩ := (h _ (by omega : k ≤ 2^n)).mp t
    exact ⟨p,by omega,a,b⟩
  intro g N
  obtain ⟨p,t,a,b⟩ := g (2^(N+k)+1)
  let n := Nat.log 2 (p-1)
  have x : 2^(N+k) ≤ p-1 := by omega
  have y : N+k ≤ n := Nat.le_log_of_pow_le (by decide : 1 < 2) x
  have u : 2^n ≤ p-1 := Nat.pow_log_le_self 2 ((by positivity : 0 < 2^(N+k)).trans_le x).ne'
  have z : p-1 < 2^(n+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (p-1)
  have l : n < 2^n := Nat.lt_two_pow_self
  rw [pow_succ'] at z
  exact ⟨n,by omega,(h _ (by omega : k ≤ 2^n)).mpr ⟨p,by omega,by omega,a,b⟩⟩

#print axioms exact_count
#print axioms goal
#print axioms dyads
end
end GapTwo.Lift

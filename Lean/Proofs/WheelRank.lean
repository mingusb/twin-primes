module
public import WheelChoice
public import AutoCombine
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section


/-! Every centre contributes its distances to both ends of its block.
Summing a local sieve bound over ranks puts the unknown mean inside
a smaller interval. No distribution within the block is postulated. -/
namespace PrimeWindows.Brun
open Finset

def M : ℕ := 6*D

def Capacity (s : Finset ℕ) (h : Line) :=
  ∀ a b : ℕ, a ≤ b → M * (s.filter (fun x => a ≤ x ∧ x < b)).card ≤
    h.rate*(b-a) + M*h.cost

def Safe (s : Finset ℕ) : Prop :=
  ∀ x ∈ s, x ≡ 0 [MOD 6] ∧ ∀ p ∈ primes, ¬ x ≡ 1 [MOD p] ∧ ¬ x ≡ p-1 [MOD p]

theorem bound {s : Finset ℕ} (ok : Safe s) {h : Line} (v : High primes h) :
    Capacity s h := by
  intro a b ab
  have c : s.filter (fun x => a ≤ x ∧ x < b) ⊆ rows primes 6 0 a b := by
    intro x hx
    obtain ⟨k,i⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_Ico.mpr i,ok x k⟩
  unfold M
  rw [mul_comm 6 D]
  exact (Nat.mul_le_mul_left _ (card_le_card c)).trans (v _ by_six 0 a b ab)

def rank (s : Finset ℕ) (x : ℕ) := (s.filter fun y => y ≤ x).card
def back (s : Finset ℕ) (x : ℕ) := (s.filter fun y => x ≤ y).card

theorem ranks (s : Finset ℕ) :
    s.card*s.card ≤ 2*∑ x ∈ s, rank s x ∧
    s.card*s.card ≤ 2*∑ x ∈ s, back s x := by
  have e : ∑ x ∈ s, rank s x = ∑ x ∈ s, back s x := by
    simp only [rank,back,card_filter]
    rw [sum_comm]
  have h : ∑ _x ∈ s, s.card ≤ ∑ x ∈ s, (rank s x + back s x) := by
    apply sum_le_sum
    intro x _
    have c := card_filter_add_card_filter_not (s:=s) (fun y => y ≤ x)
    have k : (s.filter (fun y => ¬ y ≤ x)).card ≤ back s x := by
      apply card_le_card
      intro y hy
      obtain ⟨a,b⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨a,by omega⟩
    unfold rank
    omega
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,sum_add_distrib] at h
  omega

/-- Floor the displacement, always toward the safe end. -/
def inset (h : Line) (n : ℕ) : ℕ :=
  M*(n-2*h.cost)/(2*h.rate)-1

theorem shrink {h : Line} {n l f : ℕ}
    (r : n*n ≤ 2*f)
    (estimate : M*f ≤ h.rate*l + n*(M*h.cost)) :
    n * (inset h n) + n ≤ l ∨ inset h n = 0 := by
  by_cases z : inset h n = 0
  · exact Or.inr z
  left
  have pos : 0 < h.rate := by
    by_contra! e
    simp [inset,Nat.eq_zero_of_le_zero e] at z
  have k : n * (M*(n-2*h.cost)) ≤ 2*h.rate*l := by
    rw [Nat.mul_sub,Nat.mul_sub]
    apply Nat.sub_le_iff_le_add.mpr
    linarith only [Nat.mul_le_mul_left M r,estimate]
  have e : (inset h n + 1)*(2*h.rate) ≤ M*(n-2*h.cost) := by
    unfold inset at z ⊢
    rw [Nat.sub_add_cancel (by omega)]
    exact Nat.div_mul_le_self .. 
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*h.rate by omega)
  linarith only [Nat.mul_le_mul_left n e,k]

end PrimeWindows.Brun

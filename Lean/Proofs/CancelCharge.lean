module
public import ChenRows

@[expose] public section


/-! A receipt is attached to a number once, even when several divisors
satisfy the test. These predicates use the actual prime factors of p+2. -/
namespace Calculator.ChenCharge.Coupon
open Finset Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {x p d r s t y z : ℕ}


def Old (x p : ℕ) : Prop :=
  1 ≤ j x p ∧ ∃ d ∈ middle x p, k x p = eligible x p d ∧ 3 ≤ eligible x p d

def More (x p : ℕ) : Prop :=
  (j x p = 0 ∧ (∃ d ∈ middle x p, 3 ≤ eligible x p d) ∧
    ∃ z ∈ middle x p, eligible x p z ≤ 1) ∨
  (1 ≤ j x p ∧ k x p = 4 ∧ ∃ d, middle x p = {d} ∧ eligible x p d = 3)

theorem exclusive (a : Old x p) (b : More x p) : False := by
  obtain ⟨h,d,m,u,_⟩ := a
  rcases b with ⟨v,_⟩ | ⟨_,v,t,w,n⟩
  · omega
  · rw [w,mem_singleton] at m
    subst d
    omega

theorem yes (m : d ∈ middle x p) (n : 3 ≤ eligible x p d) : 1 ≤ positive x p := by
  have a : (3:ℝ) ≤ eligible x p d := by exact_mod_cast n
  unfold positive
  apply le_trans _ (Finset.single_le_sum (fun _ _ => le_max_left (0:ℝ) _) m)
  exact le_trans (by linarith only [a]) (le_max_right ..)

theorem no (m : z ∈ middle x p) (n : eligible x p z ≤ 1) : 1 ≤ deficit x p := by
  have a : (eligible x p z:ℝ) ≤ 1 := by exact_mod_cast n
  unfold deficit
  apply le_trans _ (Finset.single_le_sum (fun _ _ => le_max_left (0:ℝ) _) m)
  exact le_trans (by linarith only [a]) (le_max_right ..)

theorem funded (n : 1 ≤ j x p) : 1 ≤ deficit x p + j x p := by
  have v : 0 ≤ deficit x p := sum_nonneg fun _ _ => le_max_left _ _
  have q : (1:ℝ) ≤ j x p := by exact_mod_cast n
  linarith only [q,v]

theorem saves (h : Old x p ∨ More x p) : 1 ≤ positive x p - residual x p := by
  rw [pool]
  rcases h with ⟨a,d,m,_,n⟩ | ⟨_,⟨d,u,v⟩,z,m,n⟩ | ⟨a,_,d,m,n⟩
  · exact le_min (yes m n) (funded a)
  · exact le_min (yes u v) (le_add_of_le_of_nonneg (no m n) (Nat.cast_nonneg _))
  · exact le_min (yes (show d ∈ middle x p by simp [m]) n.ge) (funded a)

def once (P : Prop) : ℝ := if P then 1 else 0

theorem local_sum (x p : ℕ) :
    residual x p + once (Old x p) + once (More x p) ≤ positive x p := by
  unfold once
  split_ifs with a b c
  · exact False.elim (exclusive a b)
  · linarith only [saves (Or.inl a)]
  · linarith only [saves (Or.inr c)]
  · have f : 0 ≤ positive x p := sum_nonneg fun _ _ => le_max_left _ _
    have g : 0 ≤ deficit x p := sum_nonneg fun _ _ => le_max_left _ _
    have p0 := pool x p
    linarith only [p0,le_min f (add_nonneg g (Nat.cast_nonneg (j x p)))]

def count (F : ℕ → ℕ → Prop) (x : ℕ) := ∑ p ∈ supp x, once (F x p)
def positiveSum (x : ℕ) := ∑ p ∈ supp x, positive x p

theorem charge (x : ℕ) : extra x + count Old x + count More x ≤ positiveSum x := by
  unfold extra count positiveSum
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_le_sum fun p _ => local_sum x p



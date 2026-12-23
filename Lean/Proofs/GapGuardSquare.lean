module
public import GapGuard
public import FactSieveCharge

@[expose] public section


/-! The mask may vary with the test. The error term is uniform. -/
namespace PrimeWindows.Gap.Guard
open Finset Classical ShiftTest.Facts.Sieve
noncomputable section

def pool (P : Finset ℕ) (M : ℕ) := P.powerset.filter fun S => modulus S ≤ M
def amount (A : Mask) (P : Finset ℕ) (M : ℕ) := ∑ S ∈ pool P M, volume A S
def full (A : Mask) (P : Finset ℕ) := ∏ p ∈ P, (1+odds A p)
def eligible (A : Mask) (P : Finset ℕ) (n : ℕ) := ∀ p ∈ P, (n:ZMod p) ∉ A p

variable {A : Mask} {P S T : Finset ℕ} {M : ℕ}

theorem volume_nn (a : Safe A S) : 0 ≤ volume A S :=
  prod_nonneg fun _ m => (bounds a m).2.1

theorem row_pair (a : Safe A S) (b : Safe A T)
    (s : modulus S ≤ M) (t : modulus T ≤ M) (L : ℕ) :
    ∑ n ∈ range L, row A S n * row A T n ≤ L * diag A S T + (M:ℝ)^2 := by
  let Q := modulus (S ∪ T)
  have per (n : ℕ) : row A S (Q+n) * row A T (Q+n) = row A S n * row A T n := by
    have hs : ∀ l ∈ S, l ∣ Q :=
      fun l hl => dvd_prod_of_mem (fun i => i) (mem_union_left T hl)
    have ht : ∀ l ∈ T, l ∣ Q :=
      fun l hl => dvd_prod_of_mem (fun i => i) (mem_union_right S hl)
    rw [periodic hs,periodic ht]
  have pos : 0 ≤ diag A S T := by
    unfold diag
    split
    · exact volume_nn a
    · exact le_rfl
  have bound (r : ℕ) : row A S r * row A T r ≤ 1 := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (tall b r)).trans (tall a r)
  have e := incomplete (fun n => row A S n * row A T n)
    (modulus_pos (admissible_union a.1 b.1)) pos zero_le_one (complete a b) per bound L
  rw [mul_one] at e
  exact e.trans (add_le_add_right (by exact_mod_cast union_small a.1 s t) _)

theorem included (s : Safe A P) (m : S ∈ pool P M) : Safe A S :=
  s.restrict (mem_powerset.mp (mem_filter.mp m).1)

theorem small_family (s : Safe A P) (M : ℕ) : (pool P M).card ≤ M := by
  have sub : pool P M ⊆ supports M := fun S h =>
    supports_iff.mpr ⟨fun p m => ((included s h).1 p m).1,(mem_filter.mp h).2⟩
  exact (card_le_card sub).trans (card_image_le.trans (by rw [Nat.card_Icc,Nat.add_sub_cancel]))

theorem square (s : Safe A P) {L : ℕ} {G : Finset ℕ}
    (sub : G ⊆ range L) (keep : ∀ n ∈ G, eligible A P n) (M : ℕ) :
    G.card * amount A P M ^ 2 ≤ L * amount A P M + (M:ℝ)^4 := by
  let score (n : ℕ) := ∑ S ∈ pool P M, row A S n
  have eq (n : ℕ) (m : n ∈ G) : score n = amount A P M := by
    apply sum_congr rfl
    intro S h
    apply prod_congr rfl
    intro p hp
    exact ite_eq_right (keep n m p ((mem_powerset.mp (mem_filter.mp h).1) hp))
  have split : (∑ n ∈ range L, (score n)^2) =
      ∑ S ∈ pool P M, ∑ T ∈ pool P M, ∑ n ∈ range L, row A S n * row A T n := by
    simp only [score,sq,sum_mul_sum]
    rw [sum_comm]
    exact sum_congr rfl (fun _ _ => sum_comm)
  have d : ∑ S ∈ pool P M, ∑ T ∈ pool P M, diag A S T = amount A P M := by
    apply sum_congr rfl
    intro S hs
    unfold diag
    rw [sum_ite_eq,ite_eq_left hs]
  calc
    _ = ∑ _n ∈ G, amount A P M ^ 2 := by rw [sum_const,nsmul_eq_mul]
    _ = ∑ n ∈ G, score n ^ 2 := sum_congr rfl fun n h => by rw [eq n h]
    _ ≤ ∑ n ∈ range L, score n ^ 2 :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)
    _ ≤ ∑ S ∈ pool P M, ∑ T ∈ pool P M, ((L:ℝ)*diag A S T + (M:ℝ)^2) := by
      rw [split]
      exact sum_le_sum fun _ a => sum_le_sum fun _ b =>
        row_pair (included s a) (included s b) (mem_filter.mp a).2 (mem_filter.mp b).2 L
    _ = L * amount A P M + ((pool P M).card:ℝ)^2 * (M:ℝ)^2 := by
      simp only [sum_add_distrib,←mul_sum,d,sum_const,nsmul_eq_mul]
      ring
    _ ≤ _ := by
      have q : ((pool P M).card:ℝ) ≤ M := by exact_mod_cast small_family s M
      apply add_le_add_right
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) q 2)
        (sq_nonneg _)).trans_eq (by ring)

#print axioms square
end
end PrimeWindows.Gap.Guard

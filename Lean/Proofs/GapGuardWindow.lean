module
public import GapGuardEuler

@[expose] public section


/-! Upper bound on the number of translates in a window having an
unmarked prime. All statements are finite and uniform in the width. -/
namespace PrimeWindows.Gap.Guard
open Flanks Classical Finset
noncomputable section
variable {D R Z M L : ℕ} {H E : Finset ℕ}

def neighbors (H : Finset ℕ) (D R : ℕ) :=
  (Icc (-(R:ℤ)) (D+R : ℤ)).filter fun j : ℤ => ∀ a ∈ H, j ≠ a

def waste (D R Z M L : ℕ) :=
  2*(L:ℝ)*wall (sectionPrimes (max 140 D) Z) * (136*(D+R:ℝ)) +
    (D+2*R+1:ℝ)*(4*(M:ℝ)^4)

theorem prime_limits {W Z p : ℕ} (h : p ∈ sectionPrimes W Z) :
    Nat.Prime p ∧ W < p ∧ p ≤ Z := by
  obtain ⟨a,b⟩ := mem_sdiff.mp h
  obtain ⟨hi,pr⟩ := Nat.mem_primesLE.mp a
  exact ⟨pr, lt_of_not_ge fun l => b (Nat.mem_primesLE.mpr ⟨l,pr⟩), hi⟩

set_option maxRecDepth 4096 in
theorem window {s : Finset ℕ} (size : H.card = 34) (small : ∀ a ∈ H, a ≤ D)
    (z : 1 < Z) (cut : Z^280 ≤ M) (sub : s ⊆ range L)
    (late : ∀ n ∈ E, Z+R < n) (rest : E ⊆ s)
    (clear : ∀ n ∈ E, Clear H Z n) (other : ∀ n ∈ E, ¬Quiet H D R n) :
    (E.card:ℝ) ≤ waste D R Z M L := by
  let G := neighbors H D R
  let P := sectionPrimes (max 140 D) Z
  have pr (p) (m : p ∈ P) := (prime_limits m).1
  have hi (p) (m : p ∈ P) := lt_of_le_of_lt (le_max_right ..) (prime_limits m).2.1
  have big (p) (m : p ∈ P) := lt_of_le_of_lt (le_max_left ..) (prime_limits m).2.1
  have limit (p) (m : p ∈ P) := (prime_limits m).2.2
  let C (j : ℤ) := E.filter fun n : ℕ => ∃ k : ℕ, Nat.Prime k ∧ Z < k ∧ (k:ℤ) = n+j
  have cover : E ⊆ G.biUnion C := by
    intro n m
    have h := other n m
    unfold Quiet at h
    push Not at h
    obtain ⟨k,q,l,u,v⟩ := h
    have r := late n m
    refine mem_biUnion.mpr ⟨(k:ℤ)-n,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩,
      mem_filter.mpr ⟨m,k,q,by omega, by omega⟩⟩
    exact fun a ha => by have := v a ha; omega
  have one (j : ℤ) (_m : j ∈ G) : ((C j).card:ℝ) ≤
      2*(L:ℝ) * (wall P * factor H P j) + 4*(M:ℝ)^4 :=
    extra size small pr hi big limit z cut ((filter_subset _ _).trans (rest.trans sub))
      (fun n h => ⟨clear n (mem_filter.mp h).1,(mem_filter.mp h).2⟩)
  have bound (j : ℤ) (m : j ∈ G) :
      -(R:ℤ) ≤ j ∧ j ≤ (D:ℤ)+R ∧ ∀ a ∈ H, j ≠ a := by
    obtain ⟨r,v⟩ := mem_filter.mp m
    exact ⟨(mem_Icc.mp r).1,(mem_Icc.mp r).2,v⟩
  have howmany : (G.card:ℝ) ≤ (D:ℝ)+2*R+1 := by
    have k := card_le_card (show G ⊆ Icc (-(R:ℤ)) (D+R:ℤ) from filter_subset _ _)
    rw [Int.card_Icc] at k
    exact_mod_cast (show G.card ≤ D+2*R+1 by omega)
  have pos : 0 ≤ wall P := by rw [wall_eq]; exact pow_nonneg (tone pr).le _
  apply (count_bad cover one).trans
  rw [sum_add_distrib,←mul_sum,←mul_sum,sum_const,nsmul_eq_mul,←mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (total_factor pr big size small bound)
    (by positivity)) (mul_le_mul_of_nonneg_right howmany (by positivity))

#print axioms window
end
end PrimeWindows.Gap.Guard

module
public import GapGuardSquare
public import GapHarmonic

@[expose] public section


/-! Truncation loses at most half of the product if each prime excludes
at most 35 residues, the primes are at most Z, and M ≥ Z^280. -/
namespace PrimeWindows.Gap.Guard
open Finset Classical ShiftTest.Facts.Sieve Real
noncomputable section

variable {A : Mask} {P S : Finset ℕ} {p M Z : ℕ}
theorem all_mass (A : Mask) (P : Finset ℕ) :
    full A P = ∑ S ∈ P.powerset, volume A S := prod_one_add P

theorem unit (s : Safe A P) : 1 ≤ full A P :=
  one_le_prod₀ fun _ hp => le_add_of_nonneg_right (bounds s hp).2.1

theorem member (s : Safe A P) (hp : p ∈ P) :
    (∑ S ∈ P.powerset.filter (fun T => p ∈ T), volume A S) ≤ odds A p * full A P := by
  let F := P.powerset.filter (fun T => p ∈ T)
  let f := fun U : Finset ℕ => U.erase p
  have inj : Set.InjOn f F := by
    intro U hu V hv eq
    exact (insert_erase (mem_filter.mp hu).2).symm.trans
      ((congrArg (insert p) eq).trans (insert_erase (mem_filter.mp hv).2))
  have sub : F.image f ⊆ P.powerset := by
    intro U h
    obtain ⟨V,m,rfl⟩ := mem_image.mp h
    exact mem_powerset.mpr ((erase_subset ..).trans (mem_powerset.mp (mem_filter.mp m).1))
  have a : (∑ U ∈ F.image f, volume A U) ≤ full A P := by
    rw [all_mass]
    exact sum_le_sum_of_subset_of_nonneg sub fun _ m _ =>
      volume_nn (s.restrict (mem_powerset.mp m))
  rw [sum_image inj] at a
  apply le_trans _ (mul_le_mul_of_nonneg_left a (bounds s hp).2.1)
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun U m =>
    (mul_prod_erase U (odds A) (mem_filter.mp m).2).symm)

theorem first_moment (s : Safe A P) :
    (∑ U ∈ P.powerset, volume A U * Real.log (modulus U)) ≤
      (∑ p ∈ P, Real.log p * odds A p) * full A P := by
  have e (U) (h : U ∈ P.powerset) :
      volume A U * Real.log (modulus U) =
        ∑ p ∈ P, if p ∈ U then Real.log p * volume A U else 0 := by
    have sub := mem_powerset.mp h
    have r (p : ℕ) (m : p ∈ U) : (p:ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (s.1 p (sub m)).1.ne_zero
    rw [←sum_filter,filter_mem_eq_inter, inter_eq_right.mpr sub,←sum_mul,modulus,
      Nat.cast_prod,Real.log_prod r,mul_comm]
  rw [sum_congr rfl e,sum_comm,sum_mul]
  apply sum_le_sum
  intro p hp
  rw [←sum_filter,←mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (member s hp)
    (Real.log_nonneg (by exact_mod_cast (s.1 p hp).1.pos))

theorem control (s : Safe A P) (z : 1 < Z)
    (limit : ∀ p ∈ P, p ≤ Z) (size : ∀ p ∈ P, (A p).card ≤ 35) :
    (∑ p ∈ P, Real.log p * odds A p) ≤ 140 * Real.log Z := by
  have est (p) (m : p ∈ P) : Real.log p * odds A p ≤ 70*(Real.log p / p) := by
    have l : (0:ℝ) < p := by exact_mod_cast (s.1 p m).1.pos
    have r : 0 < (p:ℝ)-(A p).card := (bounds s m).1
    have e : 2*((A p).card:ℝ) ≤ p := by exact_mod_cast s.2 p m
    have v : ((A p).card:ℝ) ≤ 35 := by exact_mod_cast size p m
    have t : odds A p ≤ 70/(p:ℝ) := by
      unfold odds
      field_simp
      nlinarith only [e,mul_le_mul_of_nonneg_right v l.le]
    rw [mul_div_left_comm]
    exact mul_le_mul_of_nonneg_left t (log_nonneg (by exact_mod_cast (s.1 p m).1.pos))
  have h := sum_le_sum est
  rw [←mul_sum] at h
  have t := Bare.finite_mertens (by omega : 0 < Z) (fun p m => (s.1 p m).1) limit
  linarith only [h,t]

set_option maxRecDepth 4096 in
theorem half (s : Safe A P) (z : 1 < Z)
    (limit : ∀ p ∈ P, p ≤ Z) (size : ∀ p ∈ P, (A p).card ≤ 35)
    (cut : Z^280 ≤ M) : full A P ≤ 2 * amount A P M := by
  have pos : 0 < Real.log (Z:ℝ) := Real.log_pos (by exact_mod_cast z)
  have k (U : Finset ℕ) (m : U ∈ P.powerset) :
      volume A U * (280*Real.log Z) ≤
       volume A U * Real.log (modulus U) +
       (if modulus U ≤ M then volume A U * (280*Real.log Z) else 0) := by
    have adm := s.restrict (mem_powerset.mp m)
    have l := volume_nn adm
    split
    · exact le_add_of_nonneg_left (mul_nonneg l (Real.log_nonneg
        (by exact_mod_cast modulus_pos adm.1)))
    next u =>
      rw [add_zero]
      have a : 0 < (Z:ℝ) := by exact_mod_cast (show 0 < Z by omega)
      have t := Real.log_le_log (pow_pos a 280)
        (show (Z:ℝ)^280 ≤ modulus U by exact_mod_cast cut.trans (le_of_not_ge u))
      rw [Real.log_pow] at t
      exact mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_ofNat] using t) l
  have h := sum_le_sum k
  rw [←sum_mul,←all_mass,sum_add_distrib,←sum_filter,←sum_mul] at h
  have t := (first_moment s).trans
    (mul_le_mul_of_nonneg_right (control s z limit size) (zero_le_one.trans (unit s)))
  unfold amount pool
  apply le_of_mul_le_mul_right _ pos
  linarith only [h,t]

theorem upper (s : Safe A P) (z : 1 < Z)
    (limit : ∀ p ∈ P, p ≤ Z) (size : ∀ p ∈ P, (A p).card ≤ 35)
    (cut : Z^280 ≤ M) {L : ℕ} {G : Finset ℕ}
    (sub : G ⊆ range L) (keep : ∀ n ∈ G, eligible A P n) :
    (G.card:ℝ) ≤ 2*L / full A P + 4*(M:ℝ)^4 := by
  have h := half s z limit size cut
  have u := unit s
  have b := square s sub keep M
  have l : 0 < full A P := by linarith only [u]
  have a : 0 < amount A P M := by linarith only [h,u]
  have t : (L:ℝ) * amount A P M ≤ 2*L/full A P * amount A P M ^ 2 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ l]
    have q := mul_le_mul_of_nonneg_left h (show 0 ≤ (L:ℝ)*amount A P M by positivity)
    linarith only [q]
  have r : (M:ℝ)^4 ≤ 4*(M:ℝ)^4*amount A P M ^ 2 := by
    have g : (1:ℝ) ≤ 4*amount A P M ^ 2 := by nlinarith only [h,u,sq_nonneg (2*amount A P M-1)]
    linarith only [mul_le_mul_of_nonneg_left g (show 0 ≤ (M:ℝ)^4 by positivity)]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos a)
  rw [add_mul]
  exact b.trans (add_le_add t r)

#print axioms half
#print axioms upper
end
end PrimeWindows.Gap.Guard

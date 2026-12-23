module
public import GapOutside

@[expose] public section


/-! Bound the average extra singular factor from an unmarked site.
The finite bound 2 is independent of the number of available primes. -/
namespace PrimeWindows.Gap.Flanks
open Finset Classical
noncomputable section

def fee (p : ℕ) : ℝ := 1 + 1 / ((p:ℝ)-35)

theorem one_fee {p : ℕ} (h : 140 < p) :
    1 ≤ fee p ∧ fee p ^ 34 ≤ 1 + 70/(p:ℝ) := by
  have h' : (140:ℝ) < p := by exact_mod_cast h
  have d : 0 < (p:ℝ)-35 := by linarith
  have j : 0 < (p:ℝ)-34 := by linarith
  have v : 0 < (p:ℝ) := by linarith
  have t : 1/((p:ℝ)-34) < 1 := (div_lt_one j).mpr (by linarith)
  have a := one_add_mul_le_pow (show (-2:ℝ) ≤ -(1/((p:ℝ)-34)) by linarith) 34
  norm_num only [Nat.cast_ofNat,mul_neg,←sub_eq_add_neg] at a
  have inv : fee p * (1-1/((p:ℝ)-34)) = 1 := by unfold fee; field_simp; ring
  refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
  apply le_of_mul_le_mul_right _ (pow_pos (sub_pos.mpr t) 34)
  rw [←mul_pow,inv,one_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left a (by positivity))
  field_simp
  linarith

def running (a : ℕ) : ℝ := 1-70/(a:ℝ)

theorem running_step {i j : ℕ} (lo : 140 ≤ i) (hi : i < j) :
    running i * (1+(70:ℝ)/j/j) ≤ running j := by
  have a : (140:ℝ) ≤ i := by exact_mod_cast lo
  have b : (i:ℝ)+1 ≤ j := by exact_mod_cast hi
  have k : 0 < (i:ℝ) := by linarith
  have u : 0 < (j:ℝ) := by linarith
  unfold running
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right b u.le,b]

theorem telescope {P : Finset ℕ} (large : ∀ p ∈ P, 140 < p) :
    (∏ p ∈ P, (1+(70:ℝ)/p/p)) ≤ 2 := by
  have aux (s : Finset ℕ) (a : ℕ) (b : 140 ≤ a) (low : ∀ p ∈ s, 140 < p)
      (up : ∀ p ∈ s, p ≤ a) :
      (1/2:ℝ)*(∏ p ∈ s, (1+(70:ℝ)/p/p)) ≤ running a := by
    induction s using Finset.induction_on_max generalizing a with
    | empty =>
      have t : (140:ℝ) ≤ a := by exact_mod_cast b
      rw [prod_empty,mul_one,running]
      have p : 0 < (a:ℝ) := by linarith
      field_simp
      linarith
    | insert i s lt ih =>
      have h := low _ (mem_insert_self i s)
      have j := up _ (mem_insert_self i s)
      have k := ih (i-1) (by omega) (fun n m => low n (mem_insert_of_mem m))
        (fun n m => Nat.le_sub_one_of_lt (lt _ m))
      have t := running_step (i := i-1) (j := i) (by omega) (by omega)
      have inv : running i ≤ running a := by
        unfold running
        exact sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num)
          (by exact_mod_cast (show 0 < i by omega)) (by exact_mod_cast j)) _
      rw [prod_insert (by intro m; exact (lt_irrefl i) (lt i m)),mul_comm (1+(70:ℝ)/i/i),
        ←mul_assoc]
      exact (mul_le_mul_of_nonneg_right k (by positivity)).trans (t.trans inv)
  have r := aux P (max 140 (P.sup id)) (le_max_left ..) large
    (fun _ m => (le_sup (f := id) m).trans (le_max_right ..))
  have u : running (max 140 (P.sup id)) ≤ 1 := sub_le_self _ (by positivity)
  linarith only [r,u]

def inflation (P : Finset ℕ) (n : ℕ) : ℝ :=
  ∏ p ∈ P, (1 + if p ∣ n then 70/(p:ℝ) else 0)

theorem average {P : Finset ℕ} (pr : ∀ p ∈ P, Nat.Prime p) (large : ∀ p ∈ P, 140 < p)
    (N : ℕ) : (∑ n ∈ Ioc 0 N, inflation P n) ≤ (N:ℝ)*2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (telescope large) (Nat.cast_nonneg N))
  unfold inflation
  simp_rw [prod_one_add]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro T ht
  let w := ∏ p ∈ T, (70:ℝ)/p
  let k := ∏ p ∈ T, p
  have kp : 0 < k := prod_pos fun p m => (pr p (mem_powerset.mp ht m)).pos
  have eq (n : ℕ) (hn : n ∈ Ioc 0 N) :
      (∏ p ∈ T, if p ∣ n then (70:ℝ)/p else 0) = if k ∣ n then w else 0 := by
    split_ifs with h
    · exact prod_congr rfl fun p m => ite_eq_left (dvd_trans (dvd_prod_of_mem id m) h)
    · have d : ¬∀ p ∈ T, p ∣ n := by
        intro all
        have sub : T ⊆ n.primeFactors := fun p hp =>
          Nat.mem_primeFactors.mpr ⟨pr p (mem_powerset.mp ht hp), all p hp,(mem_Ioc.mp hn).1.ne'⟩
        exact h ((prod_dvd_prod_of_subset _ _ _ sub).trans (Nat.prod_primeFactors_dvd n))
      push Not at d
      obtain ⟨p,hp,nd⟩ := d
      exact prod_eq_zero hp (ite_eq_right nd)
  rw [sum_congr rfl eq,←sum_filter,sum_const,nsmul_eq_mul,Nat.Ioc_filter_dvd_card_eq_div,
    prod_div_distrib,←Nat.cast_prod]
  change ((N/k:ℕ):ℝ)*w ≤ (N:ℝ)*(w/k)
  have bound : ((N/k:ℕ):ℝ)*k ≤ (N:ℝ) := by exact_mod_cast Nat.div_mul_le_self N k
  have pos : 0 < (k:ℝ) := by exact_mod_cast kp
  have nn : 0 ≤ w := prod_nonneg fun _ _ => by positivity
  rw [←mul_div_assoc,le_div_iff₀ pos,mul_right_comm]
  exact mul_le_mul_of_nonneg_right bound nn

#print axioms average
#print axioms one_fee
end
end PrimeWindows.Gap.Flanks

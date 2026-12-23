import ScreenDominate

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

variable {P : Finset ℕ} {D X t z : ℕ} {B : ℝ}

theorem pointwise (h : Tail.Good P) (D t p : ℕ) :
    |localSum (modulus P) D p *
     (mask (modulus P).divisors mu (p+2) - mask (short P t) parity (p+2))| ≤
      ∑ d ∈ outer (modulus P) D, ∑ k ∈ fringe P t, |mu d| *
        (if d*k ∣ p+2 then 1 else 0) := by
  rw [abs_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (cutoff_error h (by omega) t) (abs_nonneg _)) ?_
  unfold localSum mask unitWeight
  refine le_trans (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _)
    (sum_nonneg (fun _ _ => by split <;> norm_num))) ?_
  rw [sum_mul]
  refine sum_le_sum fun d i => ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun k j => ?_
  obtain ⟨S,m,rfl⟩ := mem_image.mp j
  have a := mem_powerset.mp (mem_filter.mp m).1
  have b : modulus S ∣ modulus P := prod_dvd_prod_of_subset S P id a
  have c := Nat.Coprime.of_dvd_right b (mem_filter.mp i).2
  by_cases u : d ∣ p+2
  · by_cases v : modulus S ∣ p+2
    · rw [if_pos u,if_pos v,if_pos (c.mul_dvd_of_dvd_of_dvd u v),mul_one,mul_one,entry,abs_mul]
      have y := ticket (p:=p) (odds_iff.mp (mem_filter.mp i).1).1
        (Nat.le_of_dvd (by omega) u)
      rw [abs_of_nonneg y.1]
      exact mul_le_of_le_one_right (abs_nonneg _) y.2
    · rw [if_neg v,mul_zero]
      split <;> positivity
  · rw [if_neg u,abs_zero,zero_mul]
    split <;> positivity

theorem actual_error (g : Tail.Good P) (l : ∀ q ∈ P, q ≤ z) (a : 1 ≤ z)
    (h : D*z^(t+1) ≤ panModulusCutoff (Strip.scale X) B) (v : D*z^(t+1) ≤ X) :
    |actual (modulus P) D X (modulus P).divisors mu -
     actual (modulus P) D X (short P t) parity| ≤
       volume (modulus P) D * (primes X).card * center (fringe P t) unitWeight + tolls X B := by
  have i := pack_bound g l a (t:=t) (f:= (· = t+1)) (fun _ e => e.le)
  rw [actual,actual,←sum_sub_distrib]
  simp only [←mul_sub]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun p _ => pointwise g D t p)).trans
    (le_trans ?_ (all_pay (Tail.odd_number g) i.1 i.2 h v)))
  rw [sum_comm]
  refine sum_le_sum fun d _ => ?_
  rw [sum_comm]
  simp only [classSize,Finset.mul_sum,fringe]
  exact le_rfl

#print axioms pointwise
#print axioms actual_error
end
end GapTwo.Screen

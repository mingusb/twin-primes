module
public import ThinMain

@[expose] public section


/-! Give a neighbour n the value r to the power of its number of
distinct divisors in the panel. The nonnegative boundary terms in
the Buchstab recursion supply the pointwise inequality. -/
namespace GapTwo.Thin
open Strip Strip.Survivor Finset Real Classical
open MathlibNt.SieveTheory.LinearSieve
noncomputable section

variable {D n X : ℕ} {P : Finset ℕ} {r : ℝ}

def factor (P : Finset ℕ) (r : ℝ) (n : ℕ) := r^(Tail.hit P n).card
def coeff (D : ℕ) (r : ℝ) (s : Finset ℕ) := upperRosserSetWeight D s * (1-r)^s.card

theorem point (h : Tail.Good P) (d : 1 < D) (l : ∀ q ∈ P, q < D)
    (a : 0 ≤ r) (b : r ≤ 1) :
    r^P.card ≤ upperRosserSetDensitySum (fun _ => 1-r) D P := by
  induction P using Finset.induction_on_min with
  | empty => simp [upperRosserSetDensitySum_empty _ d]
  | @insert q P m ih =>
    have u : q ∉ P := fun v => (lt_irrefl _ (m q v))
    have g := mem_insert_self q P
    have e := ih (h.sub (subset_insert _ _)) (fun _ t => l _ ((subset_insert _ _) t))
    rw [upperRosserSetDensitySum_insert_eq_euler_add_boundary _ u (h _ g).2 (l _ g)
      (fun p t => (m p t).le),card_insert_of_notMem u,pow_succ',sub_sub_cancel]
    apply le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left e a)
    exact mul_nonneg (sub_nonneg.mpr b) (sum_nonneg (fun _ _ =>
      prod_nonneg (fun _ _ => sub_nonneg.mpr b)))

theorem majorant (h : Tail.Good P) (d : 1 < D) (l : ∀ q ∈ P, q < D)
    (a : 0 ≤ r) (b : r ≤ 1) (n : ℕ) (v : 0 < n) :
    factor P r n ≤ ∑ s ∈ P.powerset, coeff D r s * (if modulus s ∣ n then (1:ℝ) else 0) := by
  have g : P.powerset.filter (fun s => modulus s ∣ n) = (Tail.hit P n).powerset := by
    ext s
    rw [mem_filter,mem_powerset,mem_powerset]
    exact ⟨fun ⟨t,i⟩ => (Tail.sub_iff h t v).mpr i,fun j =>
      let c := j.trans (filter_subset _ _)
      ⟨c,(Tail.sub_iff h c v).mp j⟩⟩
  have k := point (h.sub (filter_subset (fun q => q ∣ n) _)) d
    (fun _ m => l _ (mem_filter.mp m).1) a b
  simp only [mul_ite,mul_one,mul_zero,←sum_filter,g]
  simpa only [factor,Tail.hit,upperRosserSetDensitySum,coeff,prod_const] using k

theorem expected (h : Tail.Good P) (X D : ℕ) (r : ℝ) :
    upperRosserSetDensitySum (unit r) D P * (primes X).card =
    ∑ s ∈ P.powerset, coeff D r s * mean X (modulus s) := by
  rw [upperRosserSetDensitySum,sum_mul]
  apply sum_congr rfl
  intro s m
  have hs := h.sub (mem_powerset.mp m)
  have z := (arithmetic (s:=s) (fun _ a => (hs _ a).2)).2
  have eq : (∏ q ∈ s, Barrier.g q) = ∏ q ∈ s, ((↑(q-1):ℝ))⁻¹ := by
    apply prod_congr rfl
    intro q hq
    rw [Barrier.g,Nat.cast_sub (hs q hq).2.one_le,Nat.cast_one]
  simp only [unit,prod_mul_distrib,prod_const,mean,z,coeff,Nat.cast_prod,eq,prod_inv_distrib]
  ring

theorem total (h : Tail.Good P) (d : 1 < D) (l : ∀ q ∈ P, q < D)
    (a : 0 ≤ r) (b : r ≤ 1) (X : ℕ) :
    (∑ p ∈ primes X, factor P r (p+2)) ≤
      upperRosserSetDensitySum (unit r) D P * (primes X).card +
      ∑ s ∈ P.powerset, coeff D r s * remainder X (modulus s) := by
  refine (sum_le_sum (fun p _ => majorant h d l a b (p+2) (by omega))).trans_eq ?_
  rw [sum_comm,expected h,←sum_add_distrib]
  apply sum_congr rfl
  intro s _
  rw [←Finset.mul_sum,←mul_add,remainder,add_sub_cancel,classSize]

#print axioms total
end
end GapTwo.Thin

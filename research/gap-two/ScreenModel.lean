import ScreenRealError

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

open Strip.Survivor.Barrier (g V)
variable {P S : Finset ℕ} {a t : ℕ}

def drop (P : Finset ℕ) (t : ℕ) :=
  ∑ S ∈ P.powerset with ¬ S.card ≤ t, ∏ q ∈ S, g q
def grow (P : Finset ℕ) (a : ℕ) := ∏ q ∈ P, (1+(a:ℝ)*g q)

theorem gnn (h : Tail.Good P) (s : S ⊆ P) : 0 ≤ ∏ q ∈ S, g q :=
  prod_nonneg fun q m => (Barrier.g_pos (h q (s m)).1).1

theorem coeff (h : Tail.Good P) :
    ((modulus P).totient:ℝ)⁻¹ = ∏ q ∈ P, g q := by
  rw [(arithmetic (s:=P) (fun _ m => (h _ m).2)).2,Nat.cast_prod,←prod_inv_distrib]
  exact prod_congr rfl fun q m => by rw [g,Nat.cast_sub (h q m).2.one_le,Nat.cast_one]

theorem model_error (h : Tail.Good P) (t : ℕ) :
    |V P - center (short P t) parity| ≤ drop P t := by
  have prod : V P = ∑ S ∈ P.powerset, (-1:ℝ)^S.card * ∏ q ∈ S, g q := by
    simpa only [show ∀ q : ℕ, 1 + (-1:ℝ)*g q = 1 - g q by intro q;ring,prod_mul_distrib,prod_const,V] using
      prod_one_add (f:=fun q => (-1:ℝ)*g q) P
  have z : center (short P t) parity =
      ∑ S ∈ P.powerset with S.card ≤ t, (-1:ℝ)^S.card * ∏ q ∈ S, g q := by
    rw [short,combos,center,sum_image (fun _ i _ j e => Tail.distinct h
      (mem_filter.mp i).1 (mem_filter.mp j).1 e)]
    refine sum_congr rfl fun S i => ?_
    have m := h.sub (mem_powerset.mp (mem_filter.mp i).1)
    rw [parity,Tail.factors m,coeff m]
  rw [prod,←sum_filter_add_sum_filter_not _ (fun S => S.card ≤ t),z,add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun S m => ?_)
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg (gnn h (mem_powerset.mp (mem_filter.mp m).1))]

theorem fringe_cost (h : Tail.Good P) (t : ℕ) :
    center (fringe P t) unitWeight ≤ drop P t := by
  rw [fringe,combos,center,sum_image (fun _ i _ j e => Tail.distinct h
    (mem_filter.mp i).1 (mem_filter.mp j).1 e)]
  refine (le_trans (b:=∑ S ∈ P.powerset with S.card = t+1, ∏ q ∈ S, g q) ?_ ?_)
  · exact sum_le_sum fun S i => by
      rw [unitWeight,one_mul,coeff (h.sub (mem_powerset.mp (mem_filter.mp i).1))]
  · exact sum_le_sum_of_subset_of_nonneg (fun _ m =>
      mem_filter.mpr ⟨(mem_filter.mp m).1,by have := (mem_filter.mp m).2;omega⟩)
       (fun _ m _ => gnn h (mem_powerset.mp (mem_filter.mp m).1))

theorem tail_bound (h : Tail.Good P) (c : 1 ≤ a) (t : ℕ) :
    (a:ℝ)^(t+1) * drop P t ≤ grow P a := by
  rw [drop,Finset.mul_sum,grow,prod_one_add]
  refine (le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun S => ¬S.card ≤ t)
    P.powerset) ?_))
  · refine sum_le_sum fun S i => ?_
    have b := (mem_filter.mp i)
    rw [prod_mul_distrib,prod_const]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (Nat.one_le_cast.mpr c)
      (Nat.lt_of_not_ge b.2)) (gnn h (mem_powerset.mp b.1))
  · exact fun _ i _ => prod_nonneg fun q m =>
      mul_nonneg (Nat.cast_nonneg _) (Barrier.g_pos (h q (mem_powerset.mp i m)).1).1

#print axioms model_error
#print axioms fringe_cost
#print axioms tail_bound
end
end GapTwo.Screen

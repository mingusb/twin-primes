import ScreenCensus

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

open Strip.Triple (Y yp)
variable {k X p : ℕ}

theorem above (x : 2 ≤ X) (m : p ∈ rough X k) :
    ∀ q ∈ (p+2).primeFactorsList, edge X k < (q:ℝ) := by
  obtain ⟨a,b⟩ := mem_filter.mp m
  have h : Tail.Good (panel X k) := Chen.good X _
  have u := (mem_Ioc.mp (mem_filter.mp a).1).1
  have o : Odd (p+2) := ((mem_filter.mp a).2.odd_of_ne_two (by omega)).add_even (by decide)
  intro q i
  obtain ⟨r,d⟩ := (Nat.mem_primeFactorsList (by omega : p+2 ≠ 0)).mp i
  have e : 3 ≤ q := by
    have := r.two_le
    obtain ⟨t,g⟩ := o.of_dvd_nat d
    omega
  by_contra! l
  have t : q ∈ panel X k := (Barrier.head_iff (Chen.ep X _).le).mpr ⟨e,l,r⟩
  have w : q ∈ Tail.hit (panel X k) (p+2) := mem_filter.mpr ⟨t,d⟩
  rw [(allowed h _).mp b] at w
  exact notMem_empty _ w

theorem high_prod {z : ℝ} (y : 0 < z) (l : List ℕ) (b : ∀ q ∈ l, z < (q:ℝ)) :
    z^l.length ≤ (l.prod:ℝ) ∧ (l ≠ [] → z^l.length < (l.prod:ℝ)) := by
  induction l with
  | nil => simp
  | cons q l ih =>
    rw [List.length_cons,List.prod_cons,Nat.cast_mul,pow_succ']
    have d := (ih (fun i e => b i (List.mem_cons_of_mem q e))).1
    have c := b q List.mem_cons_self
    have i := (mul_lt_mul_of_pos_right c (pow_pos y l.length)).trans_le
      (mul_le_mul_of_nonneg_left d (y.trans c).le)
    exact ⟨i.le,fun _ => i⟩

theorem degree_bound (x : 2 ≤ X) (a : 0 < k) (m : p ∈ rough X k) :
    cardFactors (p+2) < k := by
  have w := (high_prod (Chen.ep X _) _ (above x m)).2
    ((Nat.primeFactorsList_ne_nil _).mpr (by omega))
  rw [Nat.prod_primeFactorsList (by omega)] at w
  have t : p+2 ≤ Y X := by
    have := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp m).1).1).2
    unfold Y
    omega
  have b : 1 ≤ edge X k := Real.one_le_rpow (yp X).le (by positivity)
  have f : edge X k ^ k = (Y X:ℝ) := by
    rw [edge,Chen.edge,←Real.rpow_mul_natCast (Chen.yp0 X).le,one_div,inv_mul_cancel₀
      (by positivity),Real.rpow_one]
  by_contra! u
  have j := pow_le_pow_right₀ b u
  rw [f] at j
  exact (w.trans_le (Nat.cast_le.mpr t)).not_ge j

#print axioms above
#print axioms high_prod
#print axioms degree_bound
end
end GapTwo.Screen

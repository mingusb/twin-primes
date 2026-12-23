module
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import ScreenPack

@[expose] public section


namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

variable {P : Finset ℕ} {q t n : ℕ}

theorem cancellation (a : q ∉ P) (t : ℕ) :
    (∑ S ∈ (insert q P).powerset with S.card ≤ t, (-1:ℝ)^S.card) =
       (P.card.choose t:ℝ) * (-1:ℝ)^t := by
  rw [sum_filter,sum_powerset_insert a,←sum_add_distrib]
  have f : (∑ S ∈ P.powerset with S.card = t, (-1:ℝ)^t) =
      (P.card.choose t:ℝ) * (-1:ℝ)^t := by
    rw [←powersetCard_eq_filter,sum_const,nsmul_eq_mul,card_powersetCard]
  rw [←f,sum_filter]
  apply sum_congr rfl
  intro S i
  have b : q ∉ S := fun x => a (mem_powerset.mp i x)
  rw [card_insert_of_notMem b,pow_succ]
  rcases lt_trichotomy S.card t with h|h|h
  · rw [if_pos h.le,if_pos (by omega),if_neg h.ne]
    ring
  · simp [h]
  · rw [if_neg (by omega),if_neg (by omega),if_neg h.ne']
    ring

theorem allowed (h : Tail.Good P) (n : ℕ) :
    n.Coprime (modulus P) ↔ Tail.hit P n = ∅ := by
  rw [modulus,Nat.coprime_prod_right_iff]
  constructor
  · intro v
    refine eq_empty_of_forall_notMem fun q e => ?_
    obtain ⟨m,d⟩ := mem_filter.mp e
    exact ((h q m).2.coprime_iff_not_dvd.mp (v q m).symm) d
  intro e q m
  apply Nat.Coprime.symm
  exact (h q m).2.coprime_iff_not_dvd.mpr fun u =>
    notMem_empty q (e ▸ (show q ∈ Tail.hit P n from mem_filter.mpr ⟨m,u⟩))

/-- Pointwise Bonferroni error. No bound on the number of factors of n. -/
theorem cutoff_error (h : Tail.Good P) (v : 0 < n) (t : ℕ) :
    |mask (modulus P).divisors mu n - mask (short P t) parity n| ≤
      mask (fringe P t) unitWeight n := by
  rw [sieve (Tail.positive h) v,short_value h v,fringe_value h v]
  simp only [allowed h]
  generalize Tail.hit P n = A
  induction A using Finset.induction_on with
  | empty => simp [Finset.filter_singleton]
  | @insert a A m _ =>
    rw [if_neg (insert_nonempty a A).ne_empty,zero_sub,abs_neg,cancellation m,
      abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_pow,abs_neg,abs_one,one_pow,mul_one,
      card_insert_of_notMem m,Nat.choose_succ_succ,Nat.cast_add]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)




end
end GapTwo.Screen

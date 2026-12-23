import LadderSigns

namespace GapTwo.Ladder
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror hiding hits short
open GapTwo.Screen
open Strip.Survivor.Barrier (K W V)
noncomputable section

open Strip.Survivor.Barrier (g)
variable {P S F : Finset ℕ} {d t : ℕ}

theorem signed_sum (s : S ⊆ P) (h : Tail.Good P) (c : d.Coprime (modulus P))
    (t X : ℕ) (a : short (P \ S) t ⊆ (modulus (P \ S)).divisors) :
    0 ≤ (-1:ℝ)^t * ((∑ f ∈ short (P \ S) t, parity f * census S X (d*f)) - census P X d) := by
  rw [←(parts s).1,Nat.coprime_mul_iff_right] at c
  rw [remove s,←cross c.1 a,←sum_sub_distrib,Finset.mul_sum]
  refine sum_nonneg fun p _ => ?_
  by_cases e : d ∣ p+2
  · simpa only [if_pos e,one_mul] using actual_side
      (h.sub (sdiff_subset (s:=P) (t:=S))) (by omega : 0 < p+2) t
  · simp [e]

theorem pair (F : Finset ℕ) (t : ℕ) :
    (-1:ℝ)^t * (approx F t - V F) + (-1:ℝ)^(t+1) * (approx F (t+1) - V F) =
      Drift.sym (t+1) F g := by
  have z : ((-1:ℝ)^t)^2 = 1 := by rw [←pow_mul,mul_comm,pow_mul];norm_num
  rw [advance,pow_succ]
  linear_combination (Drift.sym (t+1) F g) * z

theorem choose_depth (h : Tail.Good F) (x : ℝ) (t : ℕ) :
    ∃ r, r ≤ t+1 ∧ |x| = (-1:ℝ)^r * x ∧
      (-1:ℝ)^r * (approx F r - V F) ≤ Drift.sym (t+1) F g := by
  have e := pair F t
  have u : |(-1:ℝ)^t * x| = |x| := by rw [abs_mul,abs_pow];simp
  by_cases a : 0 ≤ (-1:ℝ)^t * x
  · rw [abs_of_nonneg a] at u
    exact ⟨t,by omega,u.symm,le_trans (le_add_of_nonneg_right (model_side h (t+1))) e.le⟩
  · rw [abs_of_neg (lt_of_not_ge a)] at u
    exact ⟨t+1,le_rfl,by rw [←u,pow_succ];ring,
       le_trans (le_add_of_nonneg_left (model_side h t)) e.le⟩

#print axioms signed_sum
#print axioms pair
#print axioms choose_depth
end
end GapTwo.Ladder

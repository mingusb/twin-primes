import LadderBlock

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

variable {P S F A : Finset ℕ} {X d : ℕ}

theorem main_nn (h : Tail.Good P) (X d : ℕ) : 0 ≤ main P X d :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (v01 h).1) (by positivity)

theorem factor (s : S ⊆ P) (X d : ℕ) : main P X d = main S X d * V (P \ S) := by
  rw [main,main,←(parts s).2];ring

theorem add_model (c : d.Coprime (modulus F)) (a : A ⊆ (modulus F).divisors)
    (S : Finset ℕ) (X : ℕ) (u : ℕ → ℝ) :
    ∑ f ∈ A, u f * main S X (d*f) = main S X d * center A u := by
  rw [center,Finset.mul_sum]
  refine sum_congr rfl fun f i => ?_
  rw [main,main,Nat.totient_mul (Nat.Coprime.of_dvd_right (Nat.mem_divisors.mp (a i)).1 c),
    Nat.cast_mul,mul_inv]
  ring

theorem mu_shift (h : Tail.Good F) (c : d.Coprime (modulus F))
    {f : ℕ} (a : f ∈ (modulus F).divisors) : |mu (d*f)| = |mu d| := by
  have l := (Nat.mem_divisors.mp a).1
  have e : mu f^2 = 1 := by
    unfold mu
    exact_mod_cast moebius_sq_eq_one_of_squarefree ((Chen.squarefree h).squarefree_of_dvd l)
  have w : |mu f| = 1 := by rw [←Real.sqrt_sq_eq_abs,e,sqrt_one]
  have p : mu (d*f) = mu d * mu f := by
    simp only [mu,isMultiplicative_moebius.map_mul_of_coprime
      (Nat.Coprime.of_dvd_right l c),Int.cast_mul]
  rw [p,abs_mul,w,mul_one]

theorem cells (h : Tail.Good F) (c : d.Coprime (modulus F)) (a : A ⊆ (modulus F).divisors)
    (S : Finset ℕ) (X : ℕ) {u : ℕ → ℝ} (e : ∀ f, |u f| = 1) :
    |mu d| * |(∑ f ∈ A, u f * census S X (d*f)) - main S X d * center A u| ≤
      ∑ f ∈ A, loss S X (d*f) := by
  rw [←add_model c a,←sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (abs_nonneg _)).trans ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun f i => ?_
  rw [←mul_sub,abs_mul,e,one_mul,loss,mu_shift h c (a i)]

#print axioms main_nn
#print axioms factor
#print axioms add_model
#print axioms mu_shift
#print axioms cells
end
end GapTwo.Ladder

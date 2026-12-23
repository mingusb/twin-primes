import MirrorExample

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

/-- Q is the product of the primes to be excluded. A is a set of
admissible small divisors coprime to Q, K a set of divisors of Q. -/
def outer (Q D : ℕ) := (odds D).filter (fun d => d.Coprime Q)
def pack (a : ℕ × ℕ) := a.1*a.2

variable {D Q R X : ℕ} {B : ℝ} {K : Finset ℕ}

theorem distinct (s : K ⊆ Q.divisors) :
    Set.InjOn pack ↑(outer Q D ×ˢ K) := by
  rintro ⟨d,k⟩ i ⟨e,l⟩ j eq
  obtain ⟨x,y⟩ := mem_product.mp i
  obtain ⟨z,t⟩ := mem_product.mp j
  change d*k=e*l at eq
  have g : (d*k).gcd Q = k := by
    rw [(mem_filter.mp x).2.gcd_mul_left_cancel,Nat.gcd_eq_left (Nat.mem_divisors.mp (s y)).1]
  have h : (e*l).gcd Q = l := by
    rw [(mem_filter.mp z).2.gcd_mul_left_cancel,Nat.gcd_eq_left (Nat.mem_divisors.mp (s t)).1]
  rw [eq,h] at g
  subst l
  have v := Nat.pos_of_mem_divisors (s y)
  exact Prod.ext (Nat.eq_of_mul_eq_mul_right v eq) rfl

theorem included (o : Odd Q) (s : K ⊆ Q.divisors) (r : ∀ k ∈ K, k ≤ R) :
    (outer Q D ×ˢ K).image pack ⊆ odds (D*R) := by
  intro n m
  obtain ⟨⟨d,k⟩,i,rfl⟩ := mem_image.mp m
  obtain ⟨a,b⟩ := mem_product.mp i
  obtain ⟨v,w,u⟩ := odds_iff.mp (mem_filter.mp a).1
  have t := o.of_dvd_nat (Nat.mem_divisors.mp (s b)).1
  exact odds_iff.mpr ⟨Nat.mul_pos v t.pos,Nat.mul_le_mul w (r k b),u.mul t⟩

theorem budget (o : Odd Q) (s : K ⊆ Q.divisors) (r : ∀ k ∈ K, k ≤ R)
    (h : D*R ≤ panModulusCutoff (Strip.scale X) B) :
    ∑ d ∈ outer Q D, ∑ k ∈ K, toll X (d*k) ≤ tolls X B := by
  have sub : (outer Q D ×ˢ K).image pack ⊆ Icc 1 (panModulusCutoff (Strip.scale X) B) := by
    intro n m
    obtain ⟨i,j,_⟩ := odds_iff.mp (included o s r m)
    exact mem_Icc.mpr ⟨i,j.trans h⟩
  have b := sum_le_sum_of_subset_of_nonneg sub (f:=toll X) (fun _ _ _ =>
    mul_nonneg (by norm_num) (standardPrimeAPPrefixMaxError_nonneg _ _))
  rw [sum_image (distinct s),sum_product] at b
  rw [tolls,Finset.mul_sum]
  exact b

#print axioms distinct
#print axioms budget
end
end GapTwo.Screen

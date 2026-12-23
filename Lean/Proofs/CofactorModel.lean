module
public import Quad
public import LiftBillUpper

@[expose] public section


/-! Removal of a prescribed odd divisor Q of p+2 changes the local
density on primes dividing Q. There it is 1/q, not 1/(q-1). -/
namespace GapTwo.Cof
open Strip Strip.Survivor Strip.Survivor.Ordinary Finset Filter Real Classical
open MathlibNt.SieveTheory.LinearSieve MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.MertensTheorem
open AnalyticNumberTheory.Sieve (sieveProductPrimeFactors)
noncomputable section

def unit (Q p : ℕ) : ℝ := if p ∣ Q then (p:ℝ)⁻¹ else Barrier.g p
def nu (Q : ℕ) := ArithmeticFunction.prodPrimeFactors (unit Q)

variable {q Q X : ℕ}

theorem unit_pos (Q : ℕ) (h : q.Prime) : 0 < unit Q q := by
  have t : (2:ℝ) ≤ q := by exact_mod_cast h.two_le
  unfold unit Barrier.g
  split <;> apply inv_pos.mpr <;> linarith

theorem unit_le (Q : ℕ) (h : q.Prime) : unit Q q ≤ Barrier.g q := by
  have t : (2:ℝ) ≤ q := by exact_mod_cast h.two_le
  unfold unit Barrier.g
  split
  · exact (inv_le_inv₀ (by linarith : 0 < (q:ℝ)) (by linarith : (0:ℝ) < q-1)).mpr (by linarith)
  exact le_rfl

theorem g_lt (h : 3 ≤ q) : Barrier.g q < 1 := by
  have t : (3:ℝ) ≤ q := by exact_mod_cast h
  rw [Barrier.g,←one_div,div_lt_iff₀ (by linarith)]
  linarith

theorem nu_eq (Q : ℕ) (p : q.Prime) : nu Q q = unit Q q := by
  simp [nu, ArithmeticFunction.prodPrimeFactors_apply p.ne_zero,p.primeFactors]

def model (Q X : ℕ) : BoundingSieve where
  support := (primes X).image (· + 2)
  prodPrimes := modulus (small X)
  prodPrimes_squarefree := Ordinary.squarefree X
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := ((primes X).card:ℝ)/Q.totient
  nu := nu Q
  nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _
  nu_pos_of_prime := by
    intro q p _
    rw [nu_eq Q p]
    exact unit_pos Q p
  nu_lt_one_of_prime := by
    intro q p dv
    have m := Nat.mem_primeFactors.mpr ⟨p,dv,(Ordinary.squarefree X).ne_zero⟩
    rw [Ordinary.all_factors] at m
    rw [nu_eq Q p]
    exact (unit_le Q p).trans_lt (g_lt (Barrier.lower3 m))

theorem active (Q X : ℕ) : (model Q X).prodPrimes.primeFactors = small X :=
  Ordinary.all_factors X

theorem dimension : ∃ C : ℝ, 2 ≤ C ∧
    ∀ Q X : ℕ, HasDimensionOneLocalProductBound (model Q X) C := by
  obtain ⟨C,b,k⟩ := Ordinary.dimension
  refine ⟨C,b,?_⟩
  intro Q X a z p t
  have w := k X a z p t
  rw [active]
  rw [active_primes] at w
  apply le_trans _ w
  apply Finset.prod_le_prod₀
  · intro q m
    have pr := factor_prime (mem_filter.mp m).1
    change 0 ≤ (1 - nu Q q)⁻¹
    rw [nu_eq Q pr]
    exact inv_nonneg.mpr (sub_nonneg.mpr ((unit_le Q pr).trans
      (Barrier.g_pos (Barrier.lower3 (mem_filter.mp m).1)).2.1))
  intro q m
  have pr := factor_prime (mem_filter.mp m).1
  change (1 - nu Q q)⁻¹ ≤ (1 - AnalyticNumberTheory.Sieve.goldbachNu q)⁻¹
  rw [nu_eq Q pr,AnalyticNumberTheory.Sieve.goldbachNu_apply_prime pr,one_div]
  exact (inv_le_inv₀ (sub_pos.mpr ((unit_le Q pr).trans_lt (g_lt
    (Barrier.lower3 (mem_filter.mp m).1)))) (sub_pos.mpr (g_lt
    (Barrier.lower3 (mem_filter.mp m).1)))).mpr (sub_le_sub_left (unit_le Q pr) _)

theorem product_le (Q X : ℕ) :
    Barrier.W (endpoint X) ≤ sieveProductPrimeFactors (model Q X) := by
  rw [sieveProductPrimeFactors,active,Barrier.W,Barrier.V,←small_eq]
  apply Finset.prod_le_prod₀
  · exact fun p m => sub_nonneg.mpr (g_lt (Barrier.lower3 m)).le
  intro p m
  change 1 - Barrier.g p ≤ 1 - nu Q p
  rw [nu_eq Q (factor_prime m)]
  exact sub_le_sub_left (unit_le Q (factor_prime m)) _

#print axioms dimension
#print axioms product_le
end
end GapTwo.Cof

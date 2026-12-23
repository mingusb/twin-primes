module
public import LiftPlan

@[expose] public section


namespace GapTwo.Chen
open Strip Strip.Survivor Finset Filter Real Classical
open MathlibNt.SieveTheory.LinearSieve MathlibNt.SieveTheory.SwitchingPrinciple
open AnalyticNumberTheory.Sieve (sieveProductPrimeFactors)
open MathlibNt.SieveTheory.MertensTheorem
variable {P : Finset ℕ}
noncomputable section

/-- Sieve the quotient (p+2)/Q. The same dimension constant works for every
panel of odd primes, every Q and both signs of the Rosser weights. -/
def model (Q : ℕ) (h : Tail.Good P) : BoundingSieve where
  support := ∅
  prodPrimes := modulus P
  prodPrimes_squarefree := (arithmetic (s:=P) (fun _ m => (h _ m).2)).1
  weights := fun _ => 0
  weights_nonneg := fun _ => le_rfl
  totalMass := 0
  nu := Cof.nu Q
  nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _
  nu_pos_of_prime := by
    intro q p _
    rw [Cof.nu_eq Q p]
    exact Cof.unit_pos Q p
  nu_lt_one_of_prime := by
    intro q p d
    have m := Nat.mem_primeFactors.mpr ⟨p,d,(Tail.positive h).ne'⟩
    rw [Tail.factors h] at m
    rw [Cof.nu_eq Q p]
    exact (Cof.unit_le Q p).trans_lt (Cof.g_lt (h q m).1)

theorem active (Q : ℕ) (h : Tail.Good P) :
    (model Q h).prodPrimes.primeFactors = P := Tail.factors h

theorem dimension : ∃ C : ℝ, 2 ≤ C ∧
    ∀ {P : Finset ℕ} (Q : ℕ) (h : Tail.Good P),
      HasDimensionOneLocalProductBound (model Q h) C := by
  obtain ⟨c,hc,w⟩ := exists_goldbach_inverse_interval_bound
  refine ⟨c+1,by linarith,?_⟩
  intro P Q h x y p q
  rw [active]
  let A := P.filter fun v : ℕ => x ≤ (v:ℝ) ∧ (v:ℝ) < y
  have sub : A ⊆ P := filter_subset _ _
  have e := w A (fun _ m => ⟨(h _ (sub m)).2,(h _ (sub m)).1⟩) x y p q
    (fun _ m => (mem_filter.mp m).2)
  refine le_trans ?_ (e.trans ?_)
  · apply Finset.prod_le_prod₀
    · intro i m
      obtain ⟨u,t⟩ := h i (sub m)
      change 0 ≤ (1-Cof.nu Q i)⁻¹
      rw [Cof.nu_eq _ t]
      exact inv_nonneg.mpr (sub_nonneg.mpr ((Cof.unit_le Q t).trans (Cof.g_lt u).le))
    intro i m
    obtain ⟨u,t⟩ := h i (sub m)
    change (1-Cof.nu Q i)⁻¹ ≤ _
    rw [Cof.nu_eq _ t,one_div]
    exact (inv_le_inv₀ (sub_pos.mpr ((Cof.unit_le Q t).trans_lt (Cof.g_lt u)))
      (sub_pos.mpr (Cof.g_lt u))).mpr (sub_le_sub_left (Cof.unit_le Q t) _)
  have l := Real.log_pos (by linarith : 1 < x)
  have k := Real.log_pos (by linarith : 1 < y)
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith) l.le)) (by positivity)


end
end GapTwo.Chen

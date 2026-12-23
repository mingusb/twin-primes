module
public import MovingPenalty
public import MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiUpperRosserDensityEndpointDirect
public import MathlibNt.SieveTheory.JurkatRichert1965Section13HatSource

@[expose] public section


/-! Thinning a one-dimensional sieve. Replacing g(q) by (1-r)g(q)
shrinks each inverse local factor. The same dimension bound therefore
works uniformly for every finite panel and every discount in [0,1). -/
namespace GapTwo.Thin
open Strip Strip.Survivor Finset Real Classical
open MathlibNt.SieveTheory.LinearSieve MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.MertensTheorem
noncomputable section

def unit (r : ℝ) (q : ℕ) := (1-r) * Barrier.g q
def nu (r : ℝ) := ArithmeticFunction.prodPrimeFactors (unit r)

variable {q X : ℕ} {P : Finset ℕ} {r : ℝ}

theorem unit_pos (a : r < 1) (h : q.Prime) : 0 < unit r q := by
  have t : (2:ℝ) ≤ q := by exact_mod_cast h.two_le
  exact mul_pos (sub_pos.mpr a) (inv_pos.mpr (by linarith))

theorem unit_le (b : 0 ≤ r) (h : q.Prime) : unit r q ≤ Barrier.g q := by
  have t : (2:ℝ) ≤ q := by exact_mod_cast h.two_le
  exact mul_le_of_le_one_left (inv_nonneg.mpr (by linarith)) (sub_le_self _ b)

theorem nu_eq (r : ℝ) (p : q.Prime) : nu r q = unit r q := by
  simp [nu, ArithmeticFunction.prodPrimeFactors_apply p.ne_zero,p.primeFactors]

def model (h : Tail.Good P) (a : 0 ≤ r) (b : r < 1) : BoundingSieve where
  support := ∅
  prodPrimes := modulus P
  prodPrimes_squarefree := (arithmetic (s:=P) (fun _ m => (h _ m).2)).1
  weights := fun _ => 0
  weights_nonneg := fun _ => le_rfl
  totalMass := 0
  nu := nu r
  nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _
  nu_pos_of_prime := by
    intro q p _
    rw [nu_eq r p]
    exact unit_pos b p
  nu_lt_one_of_prime := by
    intro q p d
    have m := Nat.mem_primeFactors.mpr ⟨p,d,(Tail.positive h).ne'⟩
    rw [Tail.factors h] at m
    rw [nu_eq r p]
    exact (unit_le a p).trans_lt (Cof.g_lt (h q m).1)

theorem active (h : Tail.Good P) (a : 0 ≤ r) (b : r < 1) :
    (model h a b).prodPrimes.primeFactors = P := Tail.factors h

theorem dimension : ∃ C : ℝ, 2 ≤ C ∧
    ∀ {P : Finset ℕ} {r : ℝ} (h : Tail.Good P) (a : 0 ≤ r) (b : r < 1),
      HasDimensionOneLocalProductBound (model h a b) C := by
  obtain ⟨c,hc,w⟩ := exists_goldbach_inverse_interval_bound
  refine ⟨c+1,by linarith,?_⟩
  intro P r h a b x y p q
  rw [active]
  let A := P.filter fun v : ℕ => x ≤ (v:ℝ) ∧ (v:ℝ) < y
  have sub : A ⊆ P := filter_subset _ _
  have e := w A (fun _ m => ⟨(h _ (sub m)).2,(h _ (sub m)).1⟩) x y p q
    (fun _ m => (mem_filter.mp m).2)
  refine le_trans ?_ (e.trans ?_)
  · apply Finset.prod_le_prod₀
    · intro i m
      obtain ⟨u,t⟩ := h i (sub m)
      change 0 ≤ (1-nu r i)⁻¹
      rw [nu_eq _ t]
      exact inv_nonneg.mpr (sub_nonneg.mpr ((unit_le a t).trans (Cof.g_lt u).le))
    intro i m
    obtain ⟨u,t⟩ := h i (sub m)
    change (1-nu r i)⁻¹ ≤ _
    rw [nu_eq _ t,one_div]
    exact (inv_le_inv₀ (sub_pos.mpr ((unit_le a t).trans_lt (Cof.g_lt u)))
      (sub_pos.mpr (Cof.g_lt u))).mpr (sub_le_sub_left (unit_le a t) _)
  have l := Real.log_pos (by linarith : 1 < x)
  have k := Real.log_pos (by linarith : 1 < y)
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith) l.le)) (by positivity)

#print axioms dimension
end
end GapTwo.Thin

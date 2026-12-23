import ScreenPolynomial

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

/-- Fixed negative instance in the real histogram model. The zero bin
has no mass and every other bin has mass one. -/
def baseline (i : ℕ) : ℝ := if i=0 then 0 else 1

def radius (n : ℕ) (c : ℕ → ℝ) := 1 + ∑ i ∈ range n, |c i|
def addSmall (n : ℕ) (c : ℕ → ℝ) (i : ℕ) := baseline i + (radius n c)⁻¹ * c i

theorem room (c : ℕ → ℝ) (n : ℕ) : 0 < radius n c :=
  add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => abs_nonneg _)

theorem move (n : ℕ) (c : ℕ → ℝ) (p : 0 < c 0) :
    0 < addSmall n c 0 ∧ ∀ i < n, 0 < addSmall n c i := by
  have f := room c n
  have a : 0 < addSmall n c 0 := by
    rw [addSmall,baseline,if_pos rfl,zero_add]
    exact mul_pos (inv_pos.mpr f) p
  refine ⟨a,fun i e => ?_⟩
  by_cases b : i=0
  · rwa [b]
  have z := single_le_sum (f:= fun k => |c k|) (fun _ _ => abs_nonneg _) (mem_range.mpr e)
  have g : -(radius n c) < c i := by
    unfold radius
    linarith only [z,neg_le_abs (c i)]
  rw [addSmall,baseline,if_neg b,add_comm,←neg_lt_iff_pos_add,lt_inv_mul_iff₀ f,mul_neg,mul_one]
  exact g

theorem unchanged {n : ℕ} {c : ℕ → ℝ} {z : ℂ} (e : reading n c z = 0) :
    reading n (addSmall n c) z = reading n baseline z := by
  unfold reading at *
  simp only [addSmall,Complex.ofReal_add,Complex.ofReal_mul,add_mul,sum_add_distrib,
    mul_assoc,←Finset.mul_sum,e,mul_zero,add_zero]

/-- Even granting the whole complex value of each probe, the same all-one
positive-degree bins can be matched by an alternative with a positive constant term.
A may be the final set of probes chosen on that fixed input. -/
theorem few_queries {A : Finset ℂ} {m : ℕ} (s : A.card < m) (b : ∀ z ∈ A, z ≠ 0) :
    baseline 0 = 0 ∧ (∀ i, 0 ≤ baseline i) ∧
    ∃ c : ℕ → ℝ, 0 < c 0 ∧ (∀ i < 2*m+1, 0 < c i) ∧
      reading (2*m+1) c 1 = reading (2*m+1) baseline 1 ∧
      ∀ z ∈ A, reading (2*m+1) c z = reading (2*m+1) baseline z := by
  have v : (vanish A).natDegree < 2*m+1 := by have := vanish_degree A;omega
  have f := move (2*m+1) _ (first_pos A b)
  refine ⟨if_pos rfl,(fun i => by unfold baseline;split <;> norm_num),addSmall (2*m+1)
    (vanish A).coeff,f.1,f.2,unchanged ?_,fun z i => unchanged ?_⟩
  · exact (polynomial_reading _ v _).trans (vanishing A).1
  exact (polynomial_reading _ v _).trans ((vanishing A).2 z i)

#print axioms move
#print axioms unchanged
#print axioms few_queries
end
end GapTwo.Screen

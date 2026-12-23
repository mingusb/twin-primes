module
public import CofactorMean

@[expose] public section

/-! Use the same ordinary Rosser estimate for a new local density.
The constants in the imported theorem are uniform over the sieve. -/
namespace GapTwo.Cof
open Strip Strip.Survivor Strip.Survivor.Ordinary Finset Real Filter Classical
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open AnalyticNumberTheory.Sieve (sieveProductPrimeFactors)
open GapTwo.Left
noncomputable section

variable {α : ℝ}

theorem rosser (a : 6/11 < α) (b : α ≤ 5/8) :
    ∃ B : ℝ, ∀ᶠ X : ℕ in atTop, ∀ Q : ℕ,
      sieveProductPrimeFactors (model Q X) * (jr1965f (ratio X α)-correction X α B) ≤
        density Q X (power X α) := by
  obtain ⟨C,c,k⟩ := dimension
  obtain ⟨A,_,h⟩ := MathlibNt.SieveTheory.exists_actual_lowerRosser_jr_powerBudget
  refine ⟨A * exp (√C),?_⟩
  have p : 0 < α := by linarith
  have u := ratio_limit p
  have m := height_log p
  filter_upwards [eventually_ge_atTop (3^9),(height_limit p).eventually (eventually_ge_atTop 2),
    u.eventually (lt_mem_nhds (by linarith : 2 < α/(3/11))),
    u.eventually (gt_mem_nhds (by linarith : α/(3/11) < 4)),
    m.eventually (eventually_ge_atTop ((4:ℝ)^13)),
    m.eventually (eventually_ge_atTop (exp 1))] with X x d l r g j
  intro Q
  have z : 0 < Ordinary.endpoint X := by unfold Ordinary.endpoint; positivity
  have pr (q : ℕ) (mq : q ∈ (model Q X).prodPrimes.primeFactors) : (q:ℝ) < Ordinary.endpoint X+1 := by
    rw [active,small_eq,Barrier.head_iff z.le] at mq
    linarith [mq.2.1]
  have t := h (model Q X) C c (k Q X) (height X α) (Ordinary.endpoint X+1) d
    (by linarith) pr l.le ((pow_le_pow_left₀ (by linarith) r.le 13).trans g) j
  rw [Cof.match_density Q x (by linarith) b] at t
  exact t

def D (X : ℕ) := power (Quad.cut X) 0.624

theorem main :
    ∀ᶠ X : ℕ in atTop, ∀ Q : ℕ,
      forecast X < density Q (Quad.cut X) (D X) * (primes X).card := by
  have a : (6:ℝ)/11 < 0.624 := by norm_num
  have u : (0.624:ℝ) ≤ 5/8 := by norm_num
  have r : (0:ℝ) < 0.801 := by norm_num
  obtain ⟨B,t⟩ := rosser a u
  have h : 1 < coefficient 0.624 / 0.801 := by
    have k := Real.sum_range_le_log_div (by norm_num : (0:ℝ) ≤ 18/143)
      (by norm_num) 1
    norm_num [coefficient,Finset.sum_range_succ] at k ⊢
    linarith only [k]
  have g : 2*c₂ < 2*c₂*(coefficient 0.624/0.801) :=
    lt_mul_of_one_lt_right (mul_pos (by norm_num) positive_c₂) h
  filter_upwards [(height_limit r).eventually t,(moved_limit r a u B).eventually
    (lt_mem_nhds g),eventually_gt_atTop 1] with X k m x
  intro Q
  have l := Real.log_pos (by exact_mod_cast x : 1 < (X:ℝ))
  have p : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have v := mul_lt_mul_of_pos_right m (by positivity : 0 < (X:ℝ)/(log X)^2)
  have w : forecast X < Barrier.W (Ordinary.endpoint (Quad.cut X)) *
      (jr1965f (ratio (Quad.cut X) 0.624)-correction (Quad.cut X) 0.624 B) *
        (primes X).card := by
    unfold forecast Quad.cut auxSize at *
    convert v using 1 <;> first | rfl | field_simp
  have cp := positive_c₂
  have f : 0 < forecast X := by unfold forecast;positivity
  have wn : 0 ≤ Barrier.W (Ordinary.endpoint (Quad.cut X)) := by
    unfold Barrier.W
    refine Barrier.V_pos ?_
    intro q z
    exact (mem_Icc.mp (mem_filter.mp z).1).1
  have d := pos_of_mul_pos_left (f.trans w) (Nat.cast_nonneg _)
  have y := pos_of_mul_pos_right d wn
  exact w.trans_le (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (product_le Q _) y.le).trans (k Q)) (Nat.cast_nonneg _))

#print axioms main
end
end GapTwo.Cof

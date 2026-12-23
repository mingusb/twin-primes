import SlideScale

namespace GapTwo.Slide
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open Strip.Survivor.Ordinary
open Strip.Triple (Y yp yl y_top)
open Wu2004MeanValue MathlibNt.SieveTheory.LinearSieve
open GapTwo.Screen
open GapTwo.Linear (rad baseSet kept)
open Strip.Triple (atLog)
open GapTwo.Quartic
open MathlibNt.SieveTheory.BombieriVinogradov
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open MathlibNt.SieveTheory.SwitchingPrinciple
open GapTwo.Linear (expected payoff depthAt weights)
noncomputable section

variable {a : ℕ → ℝ} {δ : ℝ}

theorem main_term (m : Motion a) (d : 0 < δ) (l : δ ≤ 1/100) :
    ∃ B : ℝ, ∀ᶠ X : ℕ in atTop,
      Barrier.V (baseSet X (4+a X)) * payoff X (4+a X) (exponent δ (a X)) B ≤
        (Chen.model 1 (Chen.good X (1/(4+a X)))).mainSum
          (weights X (4+a X) (exponent δ (a X))) := by
  obtain ⟨C,c,j⟩ := Chen.dimension
  obtain ⟨A,_,h⟩ := MathlibNt.SieveTheory.exists_actual_lowerRosser_jr_powerBudget
  refine ⟨A * exp (√C),?_⟩
  have g := level_growth m d l
  filter_upwards [m.small,parameters m d l,g.eventually (eventually_ge_atTop (3^13)),
    g.eventually (eventually_ge_atTop (exp 1))] with X y v r e
  obtain ⟨i,_,b,t,_⟩ := v
  have hg : Tail.Good (baseSet X (4+a X)) := Chen.good X _
  have z : 0 < rad X (4+a X) := Chen.ep X _
  have pr (q : ℕ) (mq : q ∈ (Chen.model 1 hg).prodPrimes.primeFactors) :
      (q:ℝ) < rad X (4+a X) + 1 := by
    rw [Chen.active,baseSet,Barrier.head_iff z.le] at mq
    linarith only [mq.2.1]
  have p : 2 ≤ stage δ a X := by
    linarith only [b,mul_pos (by linarith : 0 < 1/2-δ) y.1]
  have u : stage δ a X ≤ 3 := by linarith only [y.2,t]
  rw [←Linear.unit hg]
  exact h (Chen.model 1 hg) C c (j 1 _) (levelAt δ a X) (rad X (4+a X)+1) i
    (by linarith only [z]) pr p ((pow_le_pow_left₀ (by linarith only [p]) u 13).trans r) e

theorem rosser (m : Motion a) (d : 0 < δ) (l : δ ≤ 1/100) :
    ∃ B : ℝ, ∀ᶠ X : ℕ in atTop, Linear.expected X (4+a X) *
      (jr1965f (stage δ a X) - toll δ a X B) ≤ crowd (a X) X + δ*a X*forecast X := by
  obtain ⟨B,b⟩ := main_term m d l
  refine ⟨B,?_⟩
  filter_upwards [b,noise m d l,parameters m d l] with X i n y
  have g : Tail.Good (baseSet X (4+a X)) := Chen.good X _
  have f := Chen.lower X (by decide : 0 < 1) g y.2.2.2.2
  rw [Linear.same,Chen.expansion g,Nat.totient_one,Nat.cast_one,div_one] at f
  have j := mul_le_mul_of_nonneg_right i (Nat.cast_nonneg (α:=ℝ) (primes X).card)
  have v := (abs_le.mp (n _ g)).1
  rw [Linear.expected,show Barrier.W (rad X (4+a X)) = Barrier.V (baseSet X (4+a X)) by rfl]
  rw [mul_assoc,mul_comm _ (Barrier.V (baseSet X (4+a X)) * _)]
  refine j.trans ?_
  rw [←sub_le_iff_le_add,sub_eq_add_neg]
  exact (add_le_add le_rfl v).trans f

#print axioms main_term
#print axioms rosser
end
end GapTwo.Slide

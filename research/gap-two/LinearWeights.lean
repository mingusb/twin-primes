import LinearShape

namespace GapTwo.Linear
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror hiding hits short
open GapTwo.Screen
open Strip.Survivor.Barrier (K W V)
open GapTwo.Ladder Strip.Survivor.Ordinary
open Strip.Triple (Y yp yl y_top)
open MathlibNt.SieveTheory.LinearSieve MathlibNt.SieveTheory.SwitchingPrinciple
open AnalyticNumberTheory.Sieve (sieveProductPrimeFactors)
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
noncomputable section

variable {k a ε : ℝ} {P : Finset ℕ}

def weights (X : ℕ) (k : ℝ) (a : ℝ) := lowerRosserWeight (modulus (baseSet X k)) (height X a)

theorem same (X : ℕ) (k : ℝ) : Chen.rows X 1 (baseSet X k) = kept X k := by
  ext p
  simp only [Chen.rows,kept,admitted,mem_filter,one_dvd,true_and,Nat.div_one]
  exact and_congr_right' Nat.coprime_comm

theorem unit (h : Tail.Good P) :
    sieveProductPrimeFactors (Chen.model 1 h) = V P := by
  simpa [Chen.price,V] using Chen.euler h (by decide : 0 < 1) (by simp)

theorem jurkat (p : 0 < k) (u : 0 < a) (l : 2 < a*k) :
    ∃ B : ℝ, ∀ᶠ X : ℕ in atTop,
      V (baseSet X k) * payoff X k a B ≤
        (Chen.model 1 (Chen.good X (1/(k:ℝ)))).mainSum (weights X k a) := by
  obtain ⟨C,c,j⟩ := Chen.dimension
  obtain ⟨A,_,h⟩ := MathlibNt.SieveTheory.exists_actual_lowerRosser_jr_powerBudget
  refine ⟨A * exp (√C),?_⟩
  have d := depth_limit p u
  filter_upwards [(height_limit u).eventually (eventually_ge_atTop 2),
    d.eventually (lt_mem_nhds l),d.eventually (gt_mem_nhds (lt_add_one (a*k))),
    (height_log u).eventually (eventually_ge_atTop ((a*k+1)^13)),
    (height_log u).eventually (eventually_ge_atTop (exp 1))] with X i b t r e
  have m : Tail.Good (baseSet X k) := Chen.good X _
  have z : 0 < rad X k := Chen.ep X _
  have pr (q : ℕ) (mq : q ∈ (Chen.model 1 m).prodPrimes.primeFactors) :
      (q:ℝ) < rad X k + 1 := by
    rw [Chen.active,baseSet,Barrier.head_iff z.le] at mq
    linarith only [mq.2.1]
  rw [←unit m]
  exact h (Chen.model 1 m) C c (j 1 _) (height X a) (rad X k+1) i
    (by linarith only [z]) pr b.le ((pow_le_pow_left₀ (by linarith only [b]) t.le 13).trans r) e

theorem rosser (p : 0 < k) (u : 0 < a) (l : 2 < a*k) (s : a < 1/2) (e : 0 < ε) :
    ∃ B : ℝ, ∀ᶠ X : ℕ in atTop, expected X k * payoff X k a B ≤
      ((kept X k).card:ℝ) + ε * forecast X := by
  obtain ⟨B,b⟩ := jurkat p u l
  refine ⟨B,?_⟩
  filter_upwards [b,small_noise u s e,shorter p u l] with X i n y
  have g : Tail.Good (baseSet X k) := Chen.good X _
  have f := Chen.lower X (by decide : 0 < 1) g y
  rw [same,Chen.expansion g,Nat.totient_one,Nat.cast_one,div_one] at f
  have j := mul_le_mul_of_nonneg_right i (Nat.cast_nonneg (α:=ℝ) (primes X).card)
  have v := (abs_le.mp (n _ g)).1
  rw [expected,show W (rad X k) = V (baseSet X k) by rfl]
  unfold weights at j
  rw [mul_assoc,mul_comm _ (V (baseSet X k) * payoff X k a B)]
  refine j.trans ?_
  rw [←sub_le_iff_le_add,sub_eq_add_neg]
  exact (add_le_add le_rfl v).trans f

#print axioms same
#print axioms unit
#print axioms jurkat
#print axioms rosser
end
end GapTwo.Linear

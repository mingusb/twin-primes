import TailReward

/-! A dyadic loss forces a loss on one of its aligned blocks, even
when individual blocks need not contain any primes. -/
namespace GapTwo.Tail
open Strip Finset Filter ArithmeticFunction
noncomputable section

def block (f : ℕ → ℝ) (a b : ℕ) : ℝ :=
  ∑ p ∈ Ioc a b, if p.Prime then f (cardFactors (p+2)) else 0

theorem block_total (f : ℕ → ℝ) (X : ℕ) :
    block f X (2*X) = total f X := by
  rw [block,total,primes,sum_filter]

theorem negative_piece (f : ℕ → ℝ) (w a n : ℕ) (h : block f a (a+n*w) < 0) :
    ∃ i < n, block f (a+i*w) (a+(i+1)*w) < 0 := by
  induction n with
  | zero => simp [block] at h
  | succ n ih =>
    by_cases b : block f a (a+n*w) < 0
    · obtain ⟨i,v,y⟩ := ih b
      exact ⟨i,by omega,y⟩
    refine ⟨n,by omega,?_⟩
    have l : a ≤ a+n*w := by omega
    have u : a+n*w ≤ a+(n+1)*w := by rw [Nat.add_mul,one_mul];omega
    have g : block f a (a+n*w) + block f (a+n*w) (a+(n+1)*w) =
        block f a (a+(n+1)*w) := by
      unfold block
      have d : Disjoint (Ioc a (a+n*w)) (Ioc (a+n*w) (a+(n+1)*w)) := by
        rw [disjoint_left]
        intro z s t
        exact (mem_Ioc.mp t).1.not_ge (mem_Ioc.mp s).2
      have q : Ioc a (a+n*w) ∪ Ioc (a+n*w) (a+(n+1)*w) = Ioc a (a+(n+1)*w) := by
        ext x
        simp only [mem_union,mem_Ioc]
        omega
      rw [←sum_union d,q]
    linarith only [g,h,b]

theorem losses (K w : ℕ) (hw : 0 < w) :
    ∀ cutoff : ℕ, ∃ i ≥ cutoff, block (rule K) (i*w) ((i+1)*w) < 0 := by
  obtain ⟨t,h⟩ := eventually_atTop.mp (eventually_loses K)
  intro cutoff
  let n := max t cutoff
  have u : n ≤ n*w := Nat.le_mul_of_pos_right _ hw
  have s := h (n*w) (le_trans (le_max_left _ _) u)
  rw [←block_total,two_mul] at s
  obtain ⟨i,_,r⟩ := negative_piece _ w _ n s
  refine ⟨n+i, le_trans (le_max_right _ _) (by omega : n ≤ n+i), ?_⟩
  rw [add_assoc n i 1,add_mul n i w,add_mul n (i+1) w]
  exact r

#print axioms losses
end
end GapTwo.Tail

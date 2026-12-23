module
public import BrunPadding

@[expose] public section


namespace PrimeWindows.Brun.Repair
open Finset PrimeWindows.checks Real Sample
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

/-- The supporting line can be evaluated on additional real locations
even though they are not prime centers. -/
theorem supported {s : Finset ℕ} {a b z t n x : ℕ}
    (p : ∀ v ∈ s, 1 < v) (y : 1 < x) (ha : 0 < a) (ht : 0 < t)
    (h : s.card ≤ n) (e : Balanced n a b z ((∑ i ∈ s, i)+(n-s.card)*x)) :
    (n:ℝ)*level (anchor a b z t) t ≤
      (t:ℝ)^2 * (∑ i ∈ s, weight i) + 2*((∑ i ∈ s, i : ℕ):ℝ) +
      (↑(n-s.card:ℕ):ℝ)*((t:ℝ)^2*weight x + 2*x) := by
  have c := corrected ha ht e
  let r : ℝ := anchor a b z t
  have hp : 0 < r := by unfold r; exact_mod_cast anchor_pos ha b z t
  have one (i : ℕ) (v : i ∈ s) :
      level r t + slope r t * ((i:ℝ)-r) ≤ (t:ℝ)^2 * weight i + 2*i :=
    under (by exact_mod_cast p _ v) hp _
  have tot := sum_le_sum one
  simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,sum_sub_distrib] at tot
  have added : level r t + slope r t * ((x:ℝ)-r) ≤ (t:ℝ)^2 * weight x + 2*x :=
    under (by exact_mod_cast y) hp _
  have g := mul_le_mul_of_nonneg_left added (Nat.cast_nonneg (α:=ℝ) (n-s.card))
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sum,Nat.cast_sub h] at c
  rw [Nat.cast_sub h] at g
  rw [Nat.cast_sum,Nat.cast_sub h]
  change 0 ≤ slope r t *((∑ i ∈ s, (i:ℝ)) + ((n:ℝ)-s.card)*x - n*r) at c
  change (n:ℝ)*level r t ≤ _
  linarith only [tot,g,c]

theorem supplement {q : Row} {s : Finset ℕ} {t w : ℕ}
    (ha : 402 ≤ q.start) (width : q.stop = q.start+w)
    (fit : 160*q.count ≤ w) (ht : 0 < t)
    (sub : s ⊆ centers q.start q.stop) (few : s.card ≤ q.count) :
    (q.score lanes t:ℝ) ≤ K*((t:ℝ)^2 * (partialSum q.stop - partialSum q.start)
      + (q.moment:ℝ) + (↑(q.count-s.card:ℕ):ℝ)*((t:ℝ)^2*weight (fill q.start q.count)
      + 2*fill q.start q.count)) := by
  have ap : 0 < q.start := by omega
  have g := subset_location sub ha
  rw [width] at g
  have h := padded few fit (a:=q.start) (q:=∑ i ∈ s, i) g
  rw [← width] at h
  have e := supported (s:=s) (fun v hv => lt_of_lt_of_le (by decide)
    (positive (mem_filter.mp (sub hv)).2)) (by unfold fill;omega) ap ht few h
  have m : ∑ x ∈ s, weight x ≤ ∑ x ∈ centers q.start q.stop, weight x := by
    refine sum_le_sum_of_subset_of_nonneg sub (fun i v _ => ?_)
    simpa only [term,ite_eq_left (mem_filter.mp v).2] using nonneg i
  have pos : (∑ x ∈ s, x) ≤ ∑ x ∈ centers q.start q.stop, x :=
    sum_le_sum_of_subset sub
  rw [Row.score,←add_block (show q.start ≤ q.stop by omega),add_sub_cancel_left,
    Row.moment,Nat.cast_mul,Nat.cast_ofNat]
  refine (floor_price ap _ _ _).trans (mul_le_mul_of_nonneg_left (e.trans ?_) (Nat.cast_nonneg _))
  exact add_le_add_left (add_le_add (mul_le_mul_of_nonneg_left m (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr pos) (by norm_num))) _

#print axioms supported
#print axioms supplement

end
end PrimeWindows.Brun.Repair

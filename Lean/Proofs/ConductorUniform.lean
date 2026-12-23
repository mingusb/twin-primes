module
public import ConductorPass

@[expose] public section


namespace PrimeWindows.Brun.Pole.Gu
open Real Set MeasureTheory Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600

theorem uniform_local (p q d e : ℕ) {l : ℕ} (h : 2 < l) :
    |mainEntry p q l d * mainEntry p q l e +
     diag p l*(extraEntry l d*extraEntry l e)| ≤ 2 := by
  have a (t : ℕ) : |mainEntry p q l t| ≤ 1 := by
    unfold mainEntry
    split
    · exact ratio_abs _ _ h
    · norm_num
  have c (t : ℕ) : |extraEntry l t| ≤ 1 := by unfold extraEntry; split <;> norm_num
  have b : |diag p l| ≤ 1 := by
    unfold diag
    split
    · exact size l h
    · norm_num
  have k {a b : ℝ} (x : |a| ≤ 1) (y : |b| ≤ 1) : |a*b| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) y).trans x
  refine (abs_add_le ..).trans ?_
  linarith only [k (a d) (a e),k b (k (c d) (c e))]

def budgetN (N : ℕ) : ℝ := N^2*(2:ℝ)^(blocks N).card

theorem one_row (p q N d e : ℕ) :
    base (log p) d * base (log p) e *
    ∏ l ∈ blocks N, (mainEntry p q l d * mainEntry p q l e +
     diag p l*(extraEntry l d*extraEntry l e)) ≤ (2:ℝ)^(blocks N).card := by
  have s (i : ℕ) : base (log p) i ≤ 1 := by
    have h : r0 (log p) ^ i ≤ 1 := pow_le_one₀ (r0p (log p)).le (r0s _).le
    exact (tame ..).2.trans ((mul_le_of_le_one_right (pow_nonneg (r0p _).le _) h).trans h)
  have small := (mul_le_of_le_one_right (tame (log p) d).1 (s e)).trans (s d)
  apply le_trans (le_abs_self _)
  rw [abs_mul,abs_of_nonneg (mul_nonneg (tame ..).1 (tame ..).1),abs_prod]
  apply le_trans (mul_le_of_le_one_left (prod_nonneg (fun _ _ => abs_nonneg _)) small)
  have z := Finset.prod_le_prod₀
    (s:=blocks N) (fun _ _ => abs_nonneg _)
    (fun i hi => uniform_local p q d e (mem_filter.mp hi).2.2)
  simpa using z

theorem form_small (N p q : ℕ) :
    form (blocks N) (range N) (base (log p)) (mainEntry p q) extraEntry (diag p) ≤
    budgetN N := by
  unfold form
  apply le_trans (sum_le_sum (fun d _ => sum_le_sum (fun e _ => one_row p q N d e)))
  simp [budgetN,sq,mul_assoc]

theorem wheel_le (p q : ℕ) : wheel p q ≤ 8 := by
  have u {l : ℕ} (h : 2 < l) : 1+ratio p q l ≤ 2 := by
    linarith only [(abs_le.mp (ratio_abs p q h)).2]
  have v {l : ℕ} (h : 2 < l) : 0 ≤ 1+ratio p q l := by
    linarith only [(abs_le.mp (ratio_abs p q h)).1]
  unfold wheel
  rw [show (8:ℝ)=1*2*2*2 by norm_num]
  exact mul_le_mul (mul_le_mul (mul_le_mul (by norm_num [delta]) (u (by decide))
    (v (by decide)) (by norm_num)) (u (by decide)) (v (by decide)) (by norm_num))
      (u (by decide)) (v (by decide)) (by norm_num)

#print axioms form_small
end
end PrimeWindows.Brun.Pole.Gu

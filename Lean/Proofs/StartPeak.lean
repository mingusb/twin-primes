module
public import StartCalls

@[expose] public section


namespace PrimeWindows.Gap.Frequency
open Finset Classical Filter Bare Guard Flanks Progression Extract RootBasis
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000


open Erase
variable {H : Finset ℕ} {x n : ℕ} {β K : ℝ}
def spike (K β : ℝ) := K*2^⌈68/β⌉₊*20^34

theorem envelope (R : Roots H x) (v : Legal R) (h : Late x)
    (size : H.card = 34)
    (small : ∀ i ∈ H, i ≤ Localize.cutoff x)
    (n : ℕ) (f : Form.Vec) (b : ∀ i ∈ R.labels, |f i| ≤ K) (k : 0 ≤ K) :
    |∑ i ∈ R.labels, f i * ∏ t ∈ H, column (R.atMark i t) (n+t)| ≤
      K*(2^(calls H x n).card*(20*Erase.scale x)^34) := by
  let F := RootBasis.assign R
  let P := allPrimes x
  have t := fullNet (visible v) (localSize n) (fun _ _ => abs_nonneg _)
  have j : (∏ p ∈ P, ∑ a : Site H, localSize n p a) ≤
      (∏ p ∈ P, (if p ∈ calls H x n then (2:ℝ) else 1)*eu p^H.card) :=
    less (fun p _ => sum_nonneg (fun _ _ => abs_nonneg _)) (fun p i => cost_at n small i)
  have id : (P.filter fun p => p ∈ calls H x n) = calls H x n := by
    ext p
    simp only [mem_filter]
    exact ⟨And.right,fun w => ⟨(mem_filter.mp w).1,w⟩⟩
  rw [prod_mul_distrib,← prod_filter (fun p => p ∈ calls H x n) (fun _ => (2:ℝ)),
    id,prod_const,size,prod_pow] at j
  have z : (∏ p ∈ P, eu p)^34 ≤ (20*Erase.scale x)^34 :=
    pow_le_pow_left₀ (prod_nonneg fun p i =>
      zero_le_one.trans (weight1 (ends_rough i).2.2)) (compare h.ok h.lg) _
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (t.trans (j.trans
      (mul_le_mul_of_nonneg_left z (by positivity)))) k))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [coords (routing v) hi,abs_mul,channel,abs_prod]
  exact mul_le_mul_of_nonneg_right (b i hi) (prod_nonneg fun p _ => abs_nonneg _)

theorem peak (R : Roots H x) (v : Legal R) (h : Late x) (hx : 1 < x)
    (size : H.card = 34) (small : ∀ i ∈ H, i ≤ Localize.cutoff x)
    (hn : 0 < n) (high : ∀ i ∈ H, n+i ≤ 2*x)
    (pos : 0 < β) (z : Clear H (depth β x) n)
    (f : Form.Vec) (b : ∀ i ∈ R.labels, |f i| ≤ K) (k : 0 ≤ K) :
    |Erase.full R n f| ≤ spike K β := by
  have a := call_count size hx hn high pos z
  have t := positive_scale h.lg
  have e := envelope R v h size small n f b k
  rw [Erase.full,abs_mul,abs_of_pos (by positivity : 0 < (Erase.scale x)⁻¹^34)]
  refine (mul_le_mul_of_nonneg_left e (by positivity)).trans ?_
  have r : (2:ℝ)^(calls H x n).card ≤ 2^⌈68/β⌉₊ := pow_le_pow_right₀ (by norm_num) a
  refine le_trans (b:=(Erase.scale x)⁻¹^34 * (K*(2^⌈68/β⌉₊*(20*Erase.scale x)^34))) ?_ ?_
  · gcongr
  · unfold spike
    exact le_of_eq (by field_simp)
#print axioms peak

end
end PrimeWindows.Gap.Frequency

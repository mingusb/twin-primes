module
public import MirrorHarmonic

@[expose] public section


namespace GapTwo.Mirror
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

def localC (q : ℕ) := (1-Barrier.g q)/(1-(q:ℝ)⁻¹)
def costAt (q : ℕ) := log q/(1-Barrier.g q)
def tax (q : ℕ) := (Barrier.g q - (q:ℝ)⁻¹) * costAt q / (1-(q:ℝ)⁻¹)
def factor (P : Finset ℕ) := ∏ q ∈ P, localC q
def overhead (P : Finset ℕ) := ∑ q ∈ P, tax q

variable {P : Finset ℕ} {q : ℕ}

theorem local_pos (a : 3 ≤ q) :
    0 ≤ Barrier.g q ∧ 0 < 1-Barrier.g q ∧
    0 ≤ Barrier.g q - (q:ℝ)⁻¹ ∧ 0 < 1-(q:ℝ)⁻¹ := by
  have i := Barrier.g_pos a
  have h : 0 < 1-Barrier.g q := sub_pos.mpr (Cof.g_lt a)
  have k : (q:ℝ)⁻¹ ≤ Barrier.g q := by simpa using i.2.2
  exact ⟨i.1,h,sub_nonneg.mpr k,by linarith⟩

theorem factor_pos (v : Tail.Good P) : 0 < factor P :=
  prod_pos fun q i => div_pos (local_pos (v q i).1).2.1 (local_pos (v q i).1).2.2.2

theorem overhead_pos (v : Tail.Good P) : 0 ≤ overhead P := by
  refine sum_nonneg fun q i => ?_
  have a := (v q i).1
  obtain ⟨_,h,j,k⟩ := local_pos a
  have t := log_nonneg (Nat.one_le_cast.mpr (by omega) : (1 : ℝ) ≤ q)
  exact div_nonneg (mul_nonneg j (div_nonneg t h.le)) k.le

theorem lower_step (p : q.Prime) (a : 3 ≤ q) (j : q ∉ P) (v : Tail.Good P)
    (f : ∀ D, span D - overhead P ≤ 2 * factor P * part P D) (D : ℕ) :
    (Barrier.g q - (q:ℝ)⁻¹) * (span D - overhead P - costAt q) ≤
      (1 - Barrier.g q) * (2 * factor P * changeAt P q D) := by
  obtain ⟨u,w,b,_⟩ := local_pos a
  have z : 0 ≤ 2 * factor P := mul_nonneg (by norm_num) (factor_pos v).le
  have t := log_nonneg (Nat.one_le_cast.mpr (by omega) : (1 : ℝ) ≤ q)
  induction D using Nat.strongRecOn with
  | ind D ih =>
    rcases D.eq_zero_or_pos with i|i
    · rw [i, show changeAt P q 0 = 0 by simp [changeAt,part,odds],mul_zero,mul_zero,
        show span 0 = 0 by simp [span]]
      exact mul_nonpos_of_nonneg_of_nonpos b (by
        linarith only [overhead_pos v, show 0 ≤ costAt q from div_nonneg t w.le])
    have t1 := mul_le_mul_of_nonneg_left
      (ih (D/q) (Nat.div_lt_self i p.one_lt)) u
    have t2 := mul_le_mul_of_nonneg_left (f (D/q)) (mul_nonneg w.le b)
    have t3 := mul_le_mul_of_nonneg_left (span_cut p.pos D) b
    have t4 : (1-Barrier.g q) * costAt q = log q := by
      rw [costAt,mul_div_cancel₀ _ w.ne']
    rw [step D p a j]
    linear_combination t1 + t2 + t3 - (Barrier.g q - (q:ℝ)⁻¹) * t4


end
end GapTwo.Mirror

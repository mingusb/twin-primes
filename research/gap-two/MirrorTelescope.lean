import MirrorFinite

namespace GapTwo.Mirror
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

def credit (n : ℕ) := log n / (n-2) + 1/((n:ℝ)-1)

theorem payment {n : ℕ} (h : 3 ≤ n) :
    0 ≤ tax n ∧ tax n ≤ credit n - credit (n+1) := by
  have b : (3:ℝ) ≤ n := by exact_mod_cast h
  have p : 0 < (n:ℝ) := by linarith
  have r : 0 < (n:ℝ)-1 := by linarith
  have s : 0 < (n:ℝ)-2 := by linarith
  rw [tax_eq h]
  refine ⟨div_nonneg (log_nonneg (by linarith)) (by positivity),?_⟩
  have a : log ((n:ℝ)+1) - log n ≤ 1/(n:ℝ) := by
    rw [←log_div (by positivity) p.ne']
    exact (log_le_sub_one_of_pos (by positivity)).trans_eq (by field_simp;ring)
  rw [credit,credit,Nat.cast_add,Nat.cast_one,show (n:ℝ)+1-2 = n-1 by ring,
    add_sub_cancel_right]
  have v := div_le_div_of_nonneg_right a r.le
  linarith only [v, show log n / (((n:ℝ)-1)*(n-2)) + log n / (n-1) =
    log n /(n-2) by field_simp;ring, show 1/((n:ℝ)-1)-1/(n:ℝ) =
    1/(n:ℝ)/(n-1) by field_simp;ring,
    show (log ((n:ℝ)+1)-log n)/((n:ℝ)-1) =
      log ((n:ℝ)+1)/((n:ℝ)-1) - log n/((n:ℝ)-1) by ring]

theorem budget (D : ℕ) : overhead (Barrier.head D) ≤ log 3 + 1/2 := by
  have s : Barrier.head D ⊆ Ico 3 (D+3) := by
    intro q m
    obtain ⟨a,b,_⟩ := (Barrier.head_iff (Nat.cast_nonneg D)).mp m
    exact mem_Ico.mpr ⟨a,lt_of_le_of_lt (Nat.cast_le.mp b) (by omega)⟩
  have u := sum_le_sum_of_subset_of_nonneg s (f := tax)
    (fun _ m _ => (payment (mem_Ico.mp m).1).1)
  have v := sum_le_sum (s:=Ico 3 (D+3)) (f:=tax) (g:=fun n => credit n-credit (n+1))
    (fun n m => (payment (mem_Ico.mp m).1).2)
  have h := sum_Ico_sub credit (show 3 ≤ D+3 by omega)
  rw [sum_sub_distrib] at v h
  have a : credit 3 = log 3 + 1/2 := by norm_num [credit]
  have b : 0 ≤ credit (D+3) := by
    have w : (3:ℝ) ≤ (↑(D+3:ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ D+3)
    exact add_nonneg (div_nonneg (log_nonneg (by linarith)) (by linarith))
      (div_nonneg zero_le_one (by linarith))
  unfold overhead
  linarith only [u,v,h,a,b]

#print axioms payment
#print axioms budget
end
end GapTwo.Mirror

import BranchRatio

namespace Calculator.Branch
open Real Finset Filter
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 4600

theorem union (g : ℕ → ℝ) (h : Good g) (s : List ℕ) :
    1-live g s ≤ (s.map g).sum := by
  induction s with
  | nil => simp [live]
  | cons p s ih =>
    rw [List.map_cons,List.sum_cons,live]
    linarith only [ih,mul_le_of_le_one_right (h p).1 (live_good h s).2]

theorem loss {m : ℕ} (hm : 0 < m) {s : List ℕ} (a : s.Nodup)
    (h : ∀ p ∈ s, Nat.Prime p) :
    1-live (miss m) s ≤ ∑ p ∈ m.primeFactors, density p := by
  have u : s.toFinset.filter (fun p => p ∣ m) ⊆ m.primeFactors := by
    intro p hp
    obtain ⟨w,k⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨h p (List.mem_toFinset.mp w),k,hm.ne'⟩
  refine (union _ (remove m).loss s).trans ?_
  rw [← List.sum_toFinset _ a]
  unfold miss
  rw [← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg u (fun i _ _ => (density_good i).1)

theorem count {r m n : ℕ} (hm : 0 < m) (hr : 1 < r) (q : r ≤ m.minFac)
    (v : m < r^(n+1)) : m.primeFactors.card ≤ n := by
  have u : ∏ _ ∈ m.primeFactors, r ≤ ∏ p ∈ m.primeFactors, p := by
    refine Finset.prod_le_prod fun p hp => ?_
    obtain ⟨a,b,_⟩ := Nat.mem_primeFactors.mp hp
    exact q.trans (Nat.minFac_le_of_dvd a.two_le b)
  rw [prod_const] at u
  have lt := (u.trans (Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd _))).trans_lt v
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right hr).mp lt)

theorem loss_bound {r m n : ℕ} (_hm : 0 < m) (hr : 1 < r) (q : r ≤ m.minFac)
    (z : m.primeFactors.card ≤ n) :
    (∑ p ∈ m.primeFactors, density p) ≤ (n:ℝ)/(r-1:ℝ) := by
  have ps : (1:ℝ) < r := by exact_mod_cast hr
  have ge : 0 ≤ 1/(r-1:ℝ) := by apply div_nonneg (by norm_num);linarith
  calc
    _ ≤ ∑ _ ∈ m.primeFactors, 1/(r-1:ℝ) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨a,b,_⟩ := Nat.mem_primeFactors.mp hp
      have x : (r:ℝ) ≤ p := by exact_mod_cast q.trans (Nat.minFac_le_of_dvd a.two_le b)
      unfold density
      split
      · exact one_div_le_one_div_of_le (by linarith) (by linarith)
      · exact ge
    _ = (m.primeFactors.card:ℝ)*(1/(r-1:ℝ)) := by simp
    _ ≤ n*(1/(r-1:ℝ)) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr z) ge
    _ = _ := by ring

theorem Tree.penalty (t : Tree) (nd : t.all.Nodup)
    (hp : ∀ p ∈ t.all, Nat.Prime p)
    {r m n : ℕ} (hm : 0 < m) (hr : 1 < r) (q : r ≤ m.minFac)
    (c : m.primeFactors.card ≤ n) :
    (1-(n:ℝ)/(r-1:ℝ))*t.net (primeMean m) ≤ t.net density := by
  have b := (loss hm nd hp).trans (loss_bound hm hr q c)
  exact (mul_le_mul_of_nonneg_right (by linarith : 1-(n:ℝ)/(r-1:ℝ) ≤ live (miss m) t.all)
    (t.nn (remove m).newval)).trans (t.coprime m)

#print axioms count
#print axioms Tree.penalty
end
end Calculator.Branch

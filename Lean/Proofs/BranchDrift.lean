module
public import BranchRough

@[expose] public section


namespace Calculator.Branch
open Real Finset Filter
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 4600

variable {x n j : ℕ} {t : Tree} {ε : ℝ}

theorem absorb {a b : ℝ} (u : 0 ≤ a) (p : 0 < ε) (k : 0 < (j:ℝ))
    (h : 12*(1+ε) ≤ ε*j) (g : (1-12/(j:ℝ))*a ≤ b) :
    a ≤ (1+ε)*b := by
  have l : (12:ℝ)/j*(1+ε) ≤ ε := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ k).mpr h
  linarith only [mul_le_mul_of_nonneg_right l u,
    mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ 1+ε)]

theorem drift (h : 2 < x) (d : n ≤ x) (r : Raw x n) (a : Valid n t)
    (p : 0 < ε) (k : 0 < j) (z : (j+1)^12 < x)
    (b : 12*(1+ε) ≤ ε*j) :
    t.net (primeMean (n+2)) ≤ (1+ε)*t.net density := by
  have v := t.penalty a.once (fun i hi => (a.test i hi).1)
    (by omega : 0 < n+2) (by omega : 1 < j+1)
    (lower_carrier j z r).le (few h d r)
  push_cast at v
  rw [add_sub_cancel_right] at v
  exact absorb (t.nn (remove _).newval) p (by exact_mod_cast k) b v

theorem uniform (p : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ n ≤ x, Raw x n → ∀ t : Tree, Valid n t →
      t.net (primeMean (n+2)) ≤ (1+ε)*t.net density := by
  obtain ⟨k,hk⟩ := exists_nat_gt (12*(1+ε)/ε)
  have v : 0 < k := by exact_mod_cast (by exact lt_trans (by positivity) hk : (0:ℝ) < k)
  have b : 12*(1+ε) ≤ ε*k := ((div_lt_iff₀' p).mp hk).le
  filter_upwards [eventually_gt_atTop 2,eventually_gt_atTop ((k+1)^12)] with x h z
  exact fun _ d r _ a => drift h d r a p v z b



end
end Calculator.Branch

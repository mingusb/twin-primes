module
public import MirrorSum

@[expose] public section


namespace GapTwo.Mirror
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

variable {θ : ℝ} {D X : ℕ}

theorem covered (x : 2 ≤ X) (t : θ ≤ 1)
    (cut : (D : ℝ) ≤ (X : ℝ)^θ) : odds D ⊆ low X θ := by
  have dx : D ≤ X := Nat.cast_le.mp (cut.trans
    (rpow_le_self_of_one_le (Nat.one_le_cast.mpr (by omega)) t))
  intro d m
  obtain ⟨u,b,o⟩ := odds_iff.mp m
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨u,b.trans dx⟩,o,(Nat.cast_le.mpr b).trans cut⟩

theorem cost (x : 2 ≤ X) (t : θ ≤ 1) (h : 1 ≤ D)
    (cut : (D : ℝ) ≤ (X : ℝ)^θ) :
    |left D X - log D * (primes X).card| ≤ total D * (log D * smallError X θ) := by
  rw [←main h X,left,mix,model,←sum_sub_distrib,total,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k m => ?_)
  have u := (odds_iff.mp m).1
  rw [←mul_sub,abs_mul,abs_of_nonneg (pos k),short_total x u,←sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) (pos k)
  have g := log_nonneg (Nat.one_le_cast.mpr h : (1 : ℝ) ≤ D)
  have c : ∑ d ∈ odds D, |remainder X d| ≤ smallError X θ :=
    sum_le_sum_of_subset_of_nonneg (covered x t cut) (fun _ _ _ => abs_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left c g)
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro d v
  rw [←mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_right (coeff_bound u (odds_iff.mp v).1 h) (abs_nonneg _)

/-- After normalization by the total weight, every admissible dividing
line has the very same uniform absolute error certificate. -/
theorem uniform (t : 0 ≤ θ) (s : θ < 1/2) (j : ℕ) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ D : ℕ, 1 ≤ D → (D:ℝ) ≤ (X:ℝ)^θ →
      (log X)^j * |(log D * (primes X).card - right D X) / total D - capital X|
        ≤ ε * forecast X := by
  filter_upwards [distribution t s (j+1) e,eventually_ge_atTop 2] with X v x D h cut
  have d := cut.trans (rpow_le_self_of_one_le
    (Nat.one_le_cast.mpr (by omega)) (by linarith))
  have w : 0 < total D := lt_of_lt_of_le zero_lt_one (total_ge h)
  have b : 0 ≤ smallError X θ := sum_nonneg fun _ _ => abs_nonneg _
  have a := cost x (by linarith) h cut
  have eq : (log D * (primes X).card - right D X) / total D - capital X =
      -(left D X - log D * (primes X).card) / total D := by
    rw [div_sub' w.ne']
    congr 1
    rw [←mixed]
    ring
  rw [eq,abs_div,abs_neg,abs_of_pos w]
  rw [pow_succ,mul_assoc] at v
  have l := log_nonneg (Nat.one_le_cast.mpr (by omega) : (1 : ℝ) ≤ X)
  exact le_trans (mul_le_mul_of_nonneg_left ((div_le_iff₀ w).mpr
    (a.trans (le_of_eq (mul_comm _ _))) |>.trans
      (mul_le_mul_of_nonneg_right (log_le_log (Nat.cast_pos.mpr h) d) b))
    (pow_nonneg l _)) v



end
end GapTwo.Mirror

module
public import RootNormal

@[expose] public section


namespace PrimeWindows.Gap.RootBasis
open Finset Localize Progression Erase Form TrialBounds Filter
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500


open Real

theorem polylog (k : ℕ) {a : ℝ} (h : 0 < a) :
    Tendsto (fun t : ℝ => log t ^ k / t ^ a) atTop (nhds 0) := by
  simpa only [Real.rpow_natCast] using
    (isLittleO_log_rpow_rpow_atTop (↑k) h).tendsto_div_nhds_zero

theorem wheel_exp {n : ℕ} (hn : 0 < n) : (wheel n:ℝ) ≤ exp ((n:ℝ)^2) := by
  have nn : (0:ℝ)<n := by positivity
  have pp (p : ℕ) (h : p ∈ n.primesLE) : (0:ℝ)<p :=
    Nat.cast_pos.mpr (Nat.mem_primesLE.mp h).2.pos
  have k : (n.primesLE.card:ℝ) ≤ n := by
    have e : n.primesLE ⊆ Icc 1 n := fun _ i =>
      mem_Icc.mpr ⟨(Nat.mem_primesLE.mp i).2.pos,(Nat.mem_primesLE.mp i).1⟩
    exact_mod_cast (show n.primesLE.card ≤ n by simpa using card_le_card e)
  rw [← Real.log_le_iff_le_exp (Nat.cast_pos.mpr (wheel_pos n)),wheel,Nat.cast_prod,
    Real.log_prod (fun p h => (pp p h).ne')]
  have g : ∀ p ∈ n.primesLE, log p ≤ (n:ℝ) := by
    intro p hp
    have l : (p:ℝ) ≤ n := Nat.cast_le.mpr (Nat.mem_primesLE.mp hp).1
    exact (Real.log_le_sub_one_of_pos (pp p hp)).trans (by linarith)
  have b := sum_le_sum g
  rw [sum_const,nsmul_eq_mul] at b
  exact b.trans ((mul_le_mul_of_nonneg_right k nn.le).trans_eq (by ring))

structure Late (x : ℕ) : Prop where
  pos : 0 < x
  low : 0 < cutoff x
  ok : cutoff x ≤ x
  lg : 1 ≤ log x
  cap : (wheel (cutoff x):ℝ) ≤ log x

theorem late : ∀ᶠ x in atTop, Late x := by
  have t : Tendsto (fun x : ℕ => log x) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have u : Tendsto (fun x : ℕ => log (log x)) atTop atTop := Real.tendsto_log_atTop.comp t
  have z := (polylog 2 (show (0:ℝ)<1 by norm_num)).comp u
  filter_upwards [eventually_gt_atTop 0,grows.eventually (eventually_gt_atTop 0),
    t.eventually (eventually_ge_atTop 1),u.eventually (eventually_ge_atTop 1),
    z.eventually (gt_mem_nhds zero_lt_one)] with x xp lo hl hh he
  have a : 0 < log x := zero_lt_one.trans_le hl
  have b : 0 < log (log x) := zero_lt_one.trans_le hh
  have k := Nat.floor_le (Real.log_nonneg hh)
  change (cutoff x:ℝ) ≤ log (log (log x)) at k
  have r : (cutoff x:ℝ) ≤ x := by
    linarith only [k,Real.log_le_sub_one_of_pos a,Real.log_le_sub_one_of_pos b,
      Real.log_le_sub_one_of_pos (show (0:ℝ)<x by positivity)]
  refine ⟨xp,lo,by exact_mod_cast r,hl,(wheel_exp lo).trans ?_⟩
  change log (log (log x))^2 / (log (log x))^(1:ℝ) < 1 at he
  rw [Real.rpow_one,div_lt_one b] at he
  rw [← Real.le_log_iff_exp_le a]
  exact (pow_le_pow_left₀ (by positivity) k 2).trans he.le

theorem scale_high {x : ℕ} (h : Late x) : 1 ≤ Erase.scale x := by
  have wp := wheel_pos (cutoff x)
  have l : (1:ℝ) ≤ (wheel (cutoff x)).totient := by
    exact_mod_cast Nat.totient_pos.mpr wp
  unfold Erase.scale
  dsimp
  rw [one_le_div (by positivity)]
  exact h.cap.trans (le_mul_of_one_le_left (zero_le_one.trans h.lg) l)
#print axioms late

end
end PrimeWindows.Gap.RootBasis

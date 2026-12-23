module
public import FactorBand

@[expose] public section


/-! Reuse the short-interval upper sieve with the largest available
lower bound for the unrestricted population. Nonuniform thresholds
are allowed. No explicit size where they begin is inferred. -/
namespace PrimeWindows.Benchmark
open Filter Real FactorRange
noncomputable section

/-- The normalized T₃ estimate. Removing the first x^(1-d) starts
permits a small fixed slack at the lower limit of the factor sum. -/
def BandPrice (u v : ℕ) (c : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ d : ℝ, 0 < d ∧ d < 1 ∧ ∀ᶠ x : ℕ in atTop,
    (switched u v x ⌈(x:ℝ)^(1-d)⌉₊ : ℝ) ≤ (c+η)*forecast x

theorem initial_cost {η d : ℝ} (h : 0 < η) (pos : 0 < d) (lt : d < 1) :
    ∀ᶠ x : ℕ in atTop, (⌈(x:ℝ)^(1-d)⌉₊:ℝ) + 2 ≤ η * forecast x := by
  have g := (isLittleO_log_rpow_rpow_atTop 2 pos).bound
    (by positivity : 0 < η / 4)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually g,
    eventually_gt_atTop (1:ℕ)] with x cost hx
  have x1 : 1 < (x:ℝ) := by exact_mod_cast hx
  have xp : 0 < (x:ℝ) := by linarith
  have lx : 0 < log (x:ℝ) := log_pos x1
  have xl := Real.one_le_rpow x1.le (sub_nonneg.mpr lt.le)
  have top : (⌈(x:ℝ)^(1-d)⌉₊:ℝ)+2 ≤ 4*(x:ℝ)^(1-d) := by
    linarith only [xl,Nat.ceil_lt_add_one (Real.rpow_nonneg xp.le (1-d))]
  have lc : (log (x:ℝ))^2 ≤ η/4 * (x:ℝ)^d := by
    simpa only [Real.norm_eq_abs,Real.rpow_two,abs_of_nonneg (sq_nonneg (log (x:ℝ))),
      abs_of_nonneg (Real.rpow_nonneg xp.le d)] using cost
  apply top.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (scale x) h.le)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left lc (by positivity : 0 ≤ 4*(x:ℝ)^(1-d))).trans
  have e : (x:ℝ)^(1-d) * (x:ℝ)^d = (x:ℝ) := by
    rw [← Real.rpow_add xp,sub_add_cancel,Real.rpow_one]
  exact le_of_eq (by linear_combination η*e)

theorem strip_transfer {a b c : ℝ} {u v : ℕ} (large : LargePool a)
    (cost : BandPrice u v b) (gain : c < a-b) :
    ∀ᶠ x : ℕ in atTop, c*forecast x < ((pool u v x).card:ℝ) := by
  let η := (a-b-c)/3
  have h : 0 < η := by unfold η; linarith only [gain]
  obtain ⟨d,p,l,g⟩ := cost η h
  filter_upwards [large,g,initial_cost h p l,eventually_gt_atTop 1] with x low high first big
  have main := after_sieve u v x ⌈(x:ℝ)^(1-d)⌉₊
  have margin := mul_pos h (forecast_gt big)
  have identity : a-b-c = η+η+η := by unfold η; ring
  linarith only [margin,low,high,first,main,congrArg (fun z => z * forecast x) identity]

/-- Li and Liu, (6.37)–(6.38). This is a literature input, not an axiom. -/
def LiLiuBand := BandPrice 3 4 1.07537

theorem reinforced (h : ChenLi) (g : LiLiuBand) :
    ∀ᶠ x : ℕ in atTop, 0.20052*forecast x < restricted x :=
  strip_transfer (a:=1.2759) (b:=1.07537) h g (by norm_num)

theorem feed (h : ChenLi) (g : LiLiuBand) : SmallPool 0.20052 :=
  (reinforced h g).mono fun _ hg => hg.le

theorem upgrade_credit (x : ℕ) (ε l r : ℝ) :
    credit 3.203 1.2759 0.036 ε x l r ≤ credit 3.203 1.2759 0.20052 ε x l r :=
  credit_improves (forecast_ge _) (forecast_ge _) le_rfl le_rfl (by norm_num) le_rfl le_rfl

#print axioms initial_cost
#print axioms strip_transfer
#print axioms reinforced
#print axioms upgrade_credit
end
end PrimeWindows.Benchmark

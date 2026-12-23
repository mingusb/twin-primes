import MirrorToll

namespace GapTwo.Mirror
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
noncomputable section

/-- All dividing lines use the same error, including any line selected
after looking at the data. The exponent B may depend on the requested
logarithmic saving j. -/
theorem simultaneous (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, ∀ D ≤ X,
      D ≤ panModulusCutoff (Strip.scale X) B →
      (log X)^j * |surplus D X - (Soft.twins X).card| ≤ ε * forecast X := by
  obtain ⟨B,b,w⟩ := toll_control j
  refine ⟨B,b,fun ε e => ?_⟩
  filter_upwards [eventually_ge_atTop 2,w _ (half_pos e),overpayment j (half_pos e)]
    with X x a c D v h
  have t : surplus D X - (Soft.twins X).card =
      -(shortBill D X - funds D X) + reserve X := by
    rw [surplus];linarith only [precise D X]
  have l := pow_nonneg (log_natCast_nonneg X) j
  rw [t]
  have g := abs_add_le (-(shortBill D X - funds D X)) (reserve X)
  rw [abs_neg,abs_of_nonneg (residue X)] at g
  have f := mul_le_mul_of_nonneg_left
    (g.trans (add_le_add_left (estimate x v h) (reserve X))) l
  rw [mul_add] at f
  linarith only [f,a,c]

theorem below {θ : ℝ} (t : 0 ≤ θ) (s : θ < 1/2) (j : ℕ) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ D : ℕ, (D:ℝ) ≤ (X:ℝ)^θ →
      (log X)^j * |surplus D X - (Soft.twins X).card| ≤ ε * forecast X := by
  obtain ⟨B,_,r⟩ := simultaneous j
  filter_upwards [r ε e,eventually_gt_atTop 1,Strip.scale_limit.eventually
    (eventually_log_rpow_le_rpow B (1/2-θ) (by linarith))] with X h x y D m
  have p : 1 < (X:ℝ) := by exact_mod_cast x
  have u : (X:ℝ) ≤ Strip.scale X := by
    exact_mod_cast (show X ≤ Strip.scale X by unfold Strip.scale;omega)
  have g := Real.log_pos (p.trans_le u)
  have z : 0 < (Strip.scale X:ℝ) := by linarith
  apply h D (Nat.cast_le.mp (m.trans (rpow_le_self_of_one_le p.le (by linarith))))
  apply Nat.le_floor
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul (m.trans (Real.rpow_le_rpow (by positivity) u t)) y
    (by positivity) (by positivity)).trans_eq (by rw [←Real.rpow_add z,add_sub_cancel])

theorem exact_exchange {θ : ℝ} (t : 0 ≤ θ) (s : θ < 1/2) (j : ℕ) {a b : ℝ}
    (g : b < a) :
    ∀ᶠ X : ℕ in atTop, ∀ D : ℕ, (D:ℝ) ≤ (X:ℝ)^θ →
    (a*forecast X ≤ (log X)^j * surplus D X → b*forecast X < (log X)^j * (Soft.twins X).card) ∧
    (a*forecast X ≤ (log X)^j * (Soft.twins X).card → b*forecast X < (log X)^j * surplus D X) := by
  filter_upwards [below t s j (half_pos (sub_pos.mpr g)),eventually_gt_atTop 1]
    with X h x D d
  have e := h D d
  have u := abs_le.mp (show |(log X)^j * (surplus D X - (Soft.twins X).card)| ≤
      (a-b)/2*forecast X by rw [abs_mul,abs_of_nonneg (pow_nonneg (log_natCast_nonneg X) j)];exact e)
  have p := mul_lt_mul_of_pos_right g (Moving.positive x)
  constructor <;> intro m <;> linarith only [u.1,u.2,p,m]

#print axioms simultaneous
#print axioms below
#print axioms exact_exchange
end
end GapTwo.Mirror

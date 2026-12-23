import ThinDensity

/-! The tilted sum of the number of panel hits, at discount 1/log log X,
is bounded by a constant times the twin-prime forecast. -/
namespace GapTwo.Thin
open Strip Strip.Survivor Strip.Survivor.Ordinary Filter Real Finset Classical
noncomputable section

def cutoff (e : ℝ) (X : ℕ) := (X:ℝ)^e
def panel (e : ℝ) (X : ℕ) := Barrier.head (cutoff e X)
def discount (X : ℕ) := (Drift.scale X)⁻¹
def budget (e : ℝ) := C * (2*Barrier.K/e) * exp 6 / c₂ + 1

variable {e : ℝ}

theorem kpos : 0 < Barrier.K :=
  mul_pos (mul_pos (by norm_num) positive_c₂) (exp_pos _)

theorem bpos (h : 0 < e) : 0 < budget e := by
  have c := Cpos
  have p := kpos
  have t := positive_c₂
  unfold budget
  positivity

theorem panel_good (e : ℝ) (X : ℕ) : Tail.Good (panel e X) :=
  good (by unfold cutoff;positivity)

theorem any_panel : ∃ Z : ℝ, 2 ≤ Z ∧ ∀ᶠ X : ℕ in atTop, ∀ y : ℝ,
    0 < y → y ≤ 1/8 → Z ≤ cutoff y X →
    (∑ p ∈ primes X, factor (panel y X) (discount X) (p+2)) ≤ budget y * forecast X := by
  obtain ⟨z₀,w⟩ := full
  have cp := kpos
  have t := positive_c₂
  have c := Cpos
  obtain ⟨z₁,J⟩ := eventually_atTop.mp
    (Barrier.W_limit.eventually (gt_mem_nhds (show Barrier.K < 2*Barrier.K by linarith)))
  refine ⟨max 2 (max z₀ z₁),le_max_left _ _,?_⟩
  filter_upwards [w,cost,band_limit.eventually (gt_mem_nhds (show (1:ℝ)<2 by norm_num)),
    Drift.scale_limit.eventually (eventually_gt_atTop 1),eventually_gt_atTop 1]
      with X g j s m x
  intro y h u r0
  obtain ⟨y0,l0⟩ := max_le_iff.mp r0
  obtain ⟨l,i⟩ := max_le_iff.mp l0
  have xp : 1 < (X:ℝ) := by exact_mod_cast x
  have px : 0 < (X:ℝ) := by linarith only [xp]
  have xl := Real.log_pos xp
  have u0 : cutoff y X ≤ X := Real.rpow_le_self_of_one_le xp.le (by linarith)
  have z : (cutoff y X)^2 ≤ (X:ℝ)^(1/4:ℝ) := by
    rw [cutoff,←Real.rpow_mul_natCast px.le]
    exact Real.rpow_le_rpow_of_exponent_le xp.le (by push_cast;linarith)
  have r : 0 < Drift.scale X := by linarith
  have b : 0 ≤ discount X := inv_nonneg.mpr r.le
  have f := g _ l y0 z _ b (inv_lt_one_of_one_lt₀ m)
  have o := j _ (by linarith only [y0] : 0 ≤ cutoff y X) u0 _ b
    (le_of_eq (inv_mul_cancel₀ r.ne'))
  have v := J _ i
  have q : Barrier.W (cutoff y X) ≤ 2*Barrier.K/y/log X := by
    change Barrier.W (cutoff y X) * log ((X:ℝ)^y) < 2*Barrier.K at v
    rw [Real.log_rpow px] at v
    rw [le_div_iff₀ xl,le_div_iff₀ h]
    linarith only [v]
  have p : ((primes X).card:ℝ) ≤ 2 * X / log X :=
    (le_div_iff₀ xl).mpr ((div_lt_iff₀ px).mp s).le
  refine f.trans ?_
  rw [budget,add_mul,one_mul]
  refine add_le_add ?_ le_rfl
  have a := o.trans (mul_le_mul_of_nonneg_right q (exp_pos _).le)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left a c.le) p (Nat.cast_nonneg _)
      (by positivity)).trans_eq ?_
  rw [forecast]
  field_simp

theorem sieve (h : 0 < e) (u : e ≤ 1/8) : ∀ᶠ X : ℕ in atTop,
    (∑ p ∈ primes X, factor (panel e X) (discount X) (p+2)) ≤ budget e * forecast X := by
  obtain ⟨Z,_,g⟩ := any_panel
  have t : Tendsto (cutoff e) atTop atTop := tendsto_power h
  filter_upwards [g,t.eventually (eventually_ge_atTop Z)] with X m a
  exact m e h u a

#print axioms any_panel
#print axioms sieve
end
end GapTwo.Thin

module
public import MarkedError

@[expose] public section


namespace GapTwo.Ford
open Strip Strip.Survivor Filter Finset Real Classical
open MathlibNt.SieveTheory.MertensTheorem
open scoped Topology
noncomputable section

def divisor (j : ℕ) := 100000*((j:ℝ)+1)
def small (j X : ℕ) := Tilt.sample (divisor j) X
def big (X : ℕ) := Tilt.sample 4.001 X
def subsets (j X : ℕ) := (small j X).powersetCard j
def bulk (j X : ℕ) := ∑ S ∈ subsets j X, ((cell (big X) S X).card:ℝ)

theorem dpos (j : ℕ) : 0 < divisor j := by unfold divisor;positivity
theorem good (j X : ℕ) : Tail.Good (small j X) := Thin.panel_good _ _

theorem nest {X : ℕ} {a b : ℝ} (x : 1 ≤ X) (p : 0 < b) (q : b ≤ a) :
    Tilt.sample a X ⊆ Tilt.sample b X := by
  have t := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr x : 1 ≤ (X:ℝ))
    (one_div_le_one_div_of_le p q)
  intro s m
  have u : 0 ≤ Tilt.height a X := by unfold Tilt.height Thin.cutoff; positivity
  have v : 0 ≤ Tilt.height b X := by unfold Tilt.height Thin.cutoff; positivity
  obtain ⟨c,l,r⟩ := (Barrier.head_iff u).mp m
  exact (Barrier.head_iff v).mpr ⟨c,l.trans t,r⟩

theorem short {X S j} (x : 1 ≤ X) (m : S ∈ subsets j X) :
    (modulus S:ℝ) ≤ (X:ℝ)^(0.00002:ℝ) := by
  obtain ⟨h,g⟩ := mem_powersetCard.mp m
  have t : 0 ≤ Tilt.height (divisor j) X := by unfold Tilt.height Thin.cutoff; positivity
  have w : (modulus S:ℝ) ≤ ∏ _ ∈ S, Tilt.height (divisor j) X := by
    rw [modulus,Nat.cast_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun _ l =>
      ((Barrier.head_iff t).mp (h l)).2.1)
  rw [prod_const,g,Tilt.height,Thin.cutoff,←Real.rpow_mul_natCast (by positivity)] at w
  refine w.trans (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr x) ?_)
  rw [div_mul_eq_mul_div,div_le_iff₀ (dpos j)]
  unfold divisor
  linarith [Nat.cast_nonneg (α:=ℝ) j]

theorem mass (j : ℕ) : ∀ᶠ X : ℕ in atTop,
    (j.factorial:ℝ) * (∑ S ∈ subsets j X, cost S) ≤ 1.001 * Drift.scale X ^ j := by
  obtain ⟨B,A,h⟩ := mertens_second_theorem
  have g := (tendsto_const_nhds (x:=A)).div_atTop Ordinary.logX
  have q := (tendsto_const_nhds (x:=B+3)).div_atTop Drift.scale_limit
  have u := ((q.const_add 1).pow j)
  rw [add_zero,one_pow] at u
  filter_upwards [g.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),
    u.eventually (gt_mem_nhds (show (1:ℝ)<1.001 by norm_num)),
    Drift.scale_limit.eventually (eventually_gt_atTop 0),eventually_ge_atTop 2] with X a t l x
  have y : Tilt.height (divisor j) X ≤ X := Real.rpow_le_self_of_one_le
    (Nat.one_le_cast.mpr (by omega)) (by
      rw [div_le_iff₀ (dpos j)];unfold divisor;linarith [Nat.cast_nonneg (α:=ℝ) j])
  have e : ∀ i ∈ small j X, 0 ≤ localWeight i := by
    intro i m
    have p : (3:ℝ) ≤ i := by exact_mod_cast (good j X i m).1
    exact one_div_nonneg.mpr (by linarith)
  have v : (∑ q ∈ small j X, localWeight q) ≤ (1+(B+3)/Drift.scale X)*Drift.scale X := by
    refine (Sharp.panel_sum (by unfold Tilt.height Thin.cutoff; positivity) y).trans ?_
    rw [add_mul,div_mul_cancel₀ _ l.ne']
    have r := (abs_le.mp (h X x)).2
    change A/log X < 1 at a
    unfold Drift.scale
    linarith only [r,a]
  refine (factorial e j).trans ((pow_le_pow_left₀ (sum_nonneg e) v j).trans ?_)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right t.le (pow_nonneg l.le _)

#print axioms mass
end
end GapTwo.Ford

module
public import Strip.SurvivorComparison
public import Strip.SurvivorDepth

@[expose] public section


/-! In the preceding comparison one can use the full range furnished
by Bombieri–Vinogradov, with a logarithmic loss at the lower end of the
uncontrolled moduli. No distribution beyond that range is used. -/
namespace Strip.Survivor.Ordinary
open Finset Real Filter Classical
open MathlibNt.SieveTheory.LiuWeight
noncomputable section

def boundary (X : ℕ) (B : ℝ) := (scale X:ℝ) ^ (1/2:ℝ) / (log (scale X))^B
def edge (X : ℕ) (B : ℝ) := log (boundary X B) / log X

variable {X : ℕ} {B θ α : ℝ}

theorem boundary_pos (x : 1 < X) (B : ℝ) : 0 < boundary X B := by
  have p : 1 < (scale X:ℝ) := by exact_mod_cast (show 1 < scale X by unfold scale; omega)
  have a := Real.log_pos p
  have b : 0 < (scale X:ℝ) := by linarith
  unfold boundary
  positivity

theorem exact_edge (x : 1 < X) (B : ℝ) : (X:ℝ) ^ edge X B = boundary X B := by
  have h : 1 < (X:ℝ) := by exact_mod_cast x
  rw [edge,Real.rpow_def_of_pos (by linarith),mul_div_cancel₀ _ (Real.log_pos h).ne',
    Real.exp_log (boundary_pos x B)]

theorem below_edge (x : 1 < X) (B : ℝ) :
    low X (edge X B) ⊆ Icc 1 (panModulusCutoff (scale X) B) := by
  intro d m
  obtain ⟨h,_,k⟩ := mem_filter.mp m
  rw [exact_edge x] at k
  exact mem_Icc.mpr ⟨(mem_Icc.mp h).1, Nat.le_floor k⟩

theorem above_edge (B : ℝ) (p : 0 ≤ θ) (q : θ < 1/2) :
    ∀ᶠ X : ℕ in atTop, ∀ D : Finset ℕ → ℝ, large X (edge X B) D ⊆ large X θ D := by
  filter_upwards [low_range B p q,eventually_ge_atTop 8] with X r h
  intro D s m
  obtain ⟨m,k⟩ := mem_filter.mp m
  refine mem_filter.mpr ⟨m,?_⟩
  by_contra! f
  have t := (mem_Icc.mp (r (mem_filter.mpr
    ⟨mem_Icc.mpr ⟨pos m,below m h⟩,odd m,f⟩))).2
  have x : 1 < X := by omega
  rw [exact_edge x] at k
  exact k.not_ge ((Nat.le_floor_iff (boundary_pos x B).le).mp t)

theorem uniform :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
      smallError X (edge X B) ≤ ε * forecast X := by
  obtain ⟨B,b,C,c,bv⟩ :=
    AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418.standardBombieriVinogradov
      3 (by norm_num)
  refine ⟨B,b,?_⟩
  intro ε e
  filter_upwards [scale_limit.eventually bv,eventually_gt_atTop 1,
    Strip.absorb e (by positivity : 0 < 2*C)] with X dist x pay
  have sx : 2 ≤ scale X := by unfold scale; omega
  refine (prefix_bound (below_edge x B)).trans
    ((mul_le_mul_of_nonneg_left (dist sx) (by norm_num)).trans ?_)
  apply le_trans (le_of_eq ?_) pay
  ring



#print axioms uniform
end
end Strip.Survivor.Ordinary

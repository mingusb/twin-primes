import Strip.SurvivorComparison
import Strip.SurvivorDepth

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

theorem window :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ X : ℕ in atTop,
      0.000189586 * forecast X + residual X (edge X B) +
        (Triple.target X).card + 5 * (Strip.rows X).card ≤ ((Survivor.rows X).card:ℝ) := by
  obtain ⟨B,b,h⟩ := uniform
  let ε := (coefficient (611/1000)-0.705008707)/2
  have e : 0 < ε := half_pos (sub_pos.mpr at611)
  refine ⟨B,b,?_⟩
  filter_upwards [h ε e,main (α:=611/1000) (by norm_num) (by norm_num) e,Triple.explicit,
    Joint.near_bound,eventually_ge_atTop 8] with X r m d n x
  have t := Strip.Survivor.split x (edge X B) (power X (611/1000))
  have c := positive_c₂
  have k : 0 ≤ forecast X := by unfold forecast; positivity
  change 0.000189586 * forecast X + largeError X (edge X B) (power X (611/1000)) +
    (Triple.target X).card + 5 * (Strip.rows X).card ≤ ((Survivor.rows X).card:ℝ)
  unfold ε at r m
  linarith only [r,m,d,n,t,k]

/-- Exact range and factor restrictions at the chosen power. The
bounds on the least prime are strongest on the positive terms. -/
theorem shape (B : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ s ∈ large X (edge X B) (power X (611/1000)),
      Odd (modulus s) ∧ Squarefree (modulus s) ∧
      boundary X B < (modulus s:ℝ) ∧ (modulus s:ℝ) ≤ (X:ℝ)^(611/1000:ℝ) ∧
      (∀ p ∈ (modulus s).primeFactors, 3 ≤ p ∧ (p:ℝ) ≤ endpoint X) ∧
      4 ≤ s.card ∧ ∃ q ∈ s, (∀ r ∈ s, q ≤ r) ∧
        (q:ℝ) < (X:ℝ)^(112/1000:ℝ) ∧
        (Even s.card → (q:ℝ) < (X:ℝ)^(56/1000:ℝ)) := by
  filter_upwards [above_edge B (θ:=499/1000) (by norm_num) (by norm_num),
    depth (θ:=499/1000) (α:=611/1000) (by norm_num) (by norm_num),
    eventually_ge_atTop (3^9)] with X g h x
  intro s m
  have a := g _ m
  have c := h s a
  have y : 1 < X := by omega
  have z : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  obtain ⟨o,f,l,u,p⟩ := support x (by norm_num) m
  rw [exact_edge y] at l
  have ne := card_pos.mp (by omega : 0 < s.card)
  let q := s.min' ne
  have mq : q ∈ s := min'_mem _ _
  have least : ∀ r ∈ s, q ≤ r := fun r hr => min'_le _ _ hr
  refine ⟨o,f,l,u,p,c,q,mq,least,?_⟩
  obtain ⟨r,t⟩ := terminal (mem_filter.mp m).1 (by omega) mq least
  have b := (mem_filter.mp a).2
  have k : (0:ℝ) < q := Nat.cast_pos.mpr (prime (mem_filter.mp m).1 mq).pos
  constructor
  · push_cast at r
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (X:ℝ)^(499/1000:ℝ))
    rw [←Real.rpow_add z,show (499:ℝ)/1000+112/1000 = 611/1000 by norm_num]
    exact (mul_lt_mul_of_pos_right b k).trans_le r
  · intro ev
    specialize t ev
    push_cast at t
    apply (pow_lt_pow_iff_left₀ k.le (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (X:ℝ)^(499/1000:ℝ))
    rw [←Real.rpow_mul_natCast z.le,←Real.rpow_add z,
      show (499:ℝ)/1000+56/1000*((2:ℕ):ℝ) = 611/1000 by norm_num]
    exact (mul_lt_mul_of_pos_right b (by positivity)).trans_le t

#print axioms uniform
#print axioms window
#print axioms shape
end
end Strip.Survivor.Ordinary

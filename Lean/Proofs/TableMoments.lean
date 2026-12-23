module
public import PublishedScore
public import GapRetainedLoss
public import GapTiltColumns

@[expose] public section


/-! Numerical part of the two 34-site scores. Start at the five
integer sums and the grid of A.4. The inequalities below hold for
the finite certificate, independently of any limit theorem. -/
namespace PrimeWindows.Gap.Recompute
open Split Schur Renewal Knots
noncomputable section
set_option maxHeartbeats 2000000

def cut : Row :=
  ⟨(totalCost Line.v:ℝ)/10^89,(totalCost Line.u:ℝ)/10^89,(totalCost delta:ℝ)/10^89,
   (Omitted.fee Omitted.outer:ℝ)/(104*10^500),
   (Omitted.fee Omitted.inner:ℝ)/(104*10^500)⟩

def panel : Row :=
  ⟨3.179082236814162+0.000000000000000370+0.0001,
   1.116603051823082+0.000000000000000381+0.0001,
   2.676953845395120+0.000000000000000432+0.0001,
   (76.33161720952156+0.00000000000000130+0.0001)/Real.exp 1,
   (5.839238654233363+0.000000000000000370+0.0001)/Real.exp 1⟩

theorem scale {m n : ℕ} (h : m ≤ n * 10^78) : (m:ℝ)/10^89 ≤ (n:ℝ)/10^11 := by
  have t : (m:ℝ) ≤ (n:ℝ) * 10^78 := by exact_mod_cast h
  linarith only [t]

theorem scaleTilt {m n : ℕ} (h : m ≤ n * 104 * 10^489) :
    (m:ℝ)/(104 * 10^500) ≤ (n:ℝ)/10^11 := by
  have t : (m:ℝ) ≤ (n:ℝ) * 104 * 10^489 := by exact_mod_cast h
  rw [div_le_div_iff₀ (by norm_num : (0:ℝ) < 104 * 10^500) (by norm_num : (0:ℝ) < 10^11)]
  apply (mul_le_mul_of_nonneg_right t (by positivity : (0:ℝ) ≤ 10^11)).trans_eq
  rw [mul_assoc ((n:ℝ)*104),← pow_add, mul_assoc]

structure Inside (a b : Row) : Prop where
  v : 0 ≤ a.v ∧ a.v ≤ b.v
  u : 0 ≤ a.u ∧ a.u ≤ b.u
  f : 0 ≤ a.f ∧ a.f ≤ b.f
  p : 0 ≤ a.p ∧ a.p ≤ b.p
  q : 0 ≤ a.q ∧ a.q ≤ b.q

theorem cut_in : Inside cut lowRow := by
  exact ⟨⟨by unfold cut; dsimp; positivity,(scale row_cap.1).trans (by norm_num [lowRow])⟩,
    ⟨by unfold cut; dsimp; positivity,(scale row_cap.2.1).trans (by norm_num [lowRow])⟩,
    ⟨by unfold cut; dsimp; positivity,(scale row_cap.2.2).trans (by norm_num [lowRow])⟩,
    ⟨by unfold cut; dsimp; positivity,(scaleTilt Omitted.outer_cap).trans (by norm_num [lowRow])⟩,
    ⟨by unfold cut; dsimp; positivity,(scaleTilt Omitted.inner_cap).trans (by norm_num [lowRow])⟩⟩

theorem panel_in : Inside panel grid := by
  exact ⟨by norm_num [panel,grid],by norm_num [panel,grid],by norm_num [panel,grid],
    ⟨by unfold panel; dsimp; positivity,Published.grid_terms.1⟩,
    ⟨by unfold panel; dsimp; positivity,Published.grid_terms.2⟩⟩

theorem Inside.lin {a b : Row} (h : Inside a b) : linear a ≤ linear b := by
  have mono {s t u v : ℝ} (i : 0 ≤ s ∧ s ≤ t) (j : 0 ≤ u ∧ u ≤ v) :
      expense s u ≤ expense t v := by
    apply Real.sqrt_le_sqrt
    exact mul_le_mul (mul_le_mul_of_nonneg_left i.2 (by norm_num : (0:ℝ) ≤ 34)) j.2
      j.1 (mul_nonneg (by norm_num) (i.1.trans i.2))
  exact mul_le_mul_of_nonneg_left (add_le_add (mono h.v h.p) (mono h.u h.q)) (by norm_num)

def V := cut.v+panel.v
def U := cut.u+panel.u
def F := cut.f+panel.f

def losses : Losses :=
  ⟨V,U,F,linear cut+linear panel,Projection.loss V U F,
   add_nonneg cut_in.v.1 panel_in.v.1,add_nonneg cut_in.u.1 panel_in.u.1,
   add_nonneg cut_in.f.1 panel_in.f.1,add_le_add cut_in.v.2 panel_in.v.2,
   add_le_add cut_in.u.2 panel_in.u.2,add_le_add cut_in.f.2 panel_in.f.2,
   add_le_add cut_in.lin panel_in.lin,le_rfl⟩

theorem charges : linear cut+linear panel ≤ 128.4417320594 ∧
    Projection.loss V U F ≤ 8.492635000393 ∧ floorP ≤ charged losses :=
  ⟨losses.lc.trans new_linear,quadratic losses,numerator losses⟩

#print axioms charges
end
end PrimeWindows.Gap.Recompute

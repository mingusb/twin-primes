module
public import ForceSum

@[expose] public section


namespace PrimeWindows.Gap.Frequency
open Finset Classical Filter Bare Guard Flanks Progression Extract RootBasis
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

open Localize Erase Form
variable {H R : Finset ℕ} {x p : ℕ} {φ : Test} {L K : ℝ} {F : ℕ → ℕ → Site H}


open Real
variable {β : ℝ}
def residue (x : ℕ) (L : ℝ) := (2*L*20^544)*4*(log x ^ 545/(x:ℝ)^(1/6:ℝ))
def boundOne (x : ℕ) (K L β : ℝ) :=
  (33*K)^2 * (residue x L + costConst*(2*(2*β^2 + (cutoff x:ℝ)⁻¹)))

theorem mesh_short (h : Late x) (l : 0 ≤ L) (hb : β ≤ 1/6) :
    meshCost x L * ((depth β x:ℝ)*4) ≤ residue x L := by
  have t := h.pos
  have k := zero_le_one.trans h.lg
  have e : (depth β x:ℝ) ≤ (x:ℝ)^(1/6:ℝ) :=
    (Nat.floor_le (show 0 ≤ (x:ℝ)^β by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast t) hb)
  have z : (0:ℝ)<x := by positivity
  have v : ceiling x = (x:ℝ)^(1/6:ℝ)*(x:ℝ)^(1/6:ℝ) := by
    rw [← Real.rpow_add z,show (1/6:ℝ)+1/6=1/3 by norm_num];rfl
  have p : 0 ≤ meshCost x L := by unfold meshCost ceiling; positivity
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right e (show (0:ℝ) ≤ 4 by norm_num)) p).trans_eq ?_
  unfold meshCost residue
  rw [v]
  field_simp

theorem one_budget (h : Late x) (l : 0 ≤ L)
    (j : 0 < depth β x) (b : 0 < β) (hb : β ≤ 1/6) :
    ∑ p ∈ tested x β, limitOne x p K L ≤ boundOne x K L β := by
  have r (p : ℕ) : limitOne x p K L =
      (33*K)^2*(meshCost x L*surcharge x p^2+costConst*(surcharge x p ^ 2/p)) := by
    unfold limitOne; ring
  simp only [r,← mul_sum,sum_add_distrib]
  have y := zero_le_one.trans h.lg
  have v : 0 ≤ meshCost x L := by unfold meshCost ceiling; positivity
  exact mul_le_mul_of_nonneg_left (add_le_add
    ((mul_le_mul_of_nonneg_left (sum_mesh h (show β ≤ 1 by linarith)) v).trans
      (mesh_short h l hb))
    (mul_le_mul_of_nonneg_left (sum_fees h j b) (by unfold costConst; positivity))) (sq_nonneg _)

def mainLoss (K β : ℝ) := 34*((33*K)^2*(costConst*(2*(2*β^2))))
theorem bound_limit (K L β : ℝ) :
    Tendsto (fun x => 34*boundOne x K L β) atTop (nhds (mainLoss K β)) := by
  have s : Tendsto (fun x => residue x L) atTop (nhds 0) := by
    have g := (polylog 545 (show (0:ℝ)<1/6 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
    simpa only [residue,Function.comp_def,mul_zero] using g.const_mul ((2*L*20^544)*4)
  have j : Tendsto (fun x => (cutoff x:ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp grows)
  simpa only [boundOne,mainLoss,zero_add,add_zero] using
    (s.add (((j.const_add (2*β^2)).const_mul 2).const_mul costConst)).const_mul ((33*K)^2)
      |>.const_mul 34

theorem choose_beta (K : ℝ) {δ : ℝ} (h : 0 < δ) :
    ∃ β : ℝ, 0 < β ∧ β ≤ 1/2240 ∧ mainLoss K β < δ := by
  have z : Continuous (mainLoss K) := by unfold mainLoss; fun_prop
  have q : mainLoss K 0 < δ := by simpa [mainLoss] using h
  have a : Tendsto (mainLoss K) (nhdsWithin 0 (Set.Ioi 0)) (nhds (mainLoss K 0)) :=
    (z.continuousAt).continuousWithinAt
  obtain ⟨β,hm,hb,b⟩ := ((a.eventually (gt_mem_nhds q)).and
    ((eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds
      (show (0:ℝ)<1/2240 by norm_num))).and self_mem_nhdsWithin)).exists
  exact ⟨β,b,hb,hm⟩
#print axioms one_budget
#print axioms choose_beta

end
end PrimeWindows.Gap.Frequency

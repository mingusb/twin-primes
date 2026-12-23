module
public import Mathlib.Algebra.Order.Monoid.Prod
public import FullInsert

@[expose] public section


namespace PrimeWindows.Gap.Frequency
open Finset Classical Filter Bare Guard Flanks Progression Extract RootBasis
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

open Localize Erase Form Real
namespace FullRoots
variable {H : Finset ℕ} {x p : ℕ} {w z : ℕ → Site H} {i j : ℕ}

/-! Song and Yue, Definitions 3.837--3.840, 3.953--3.955.
The table entries are arbitrary real numbers. The proof needs neither
their decimal rounding nor any prime estimates. -/
abbrev Domain (H : Finset ℕ) := ℝ × (↥H → ℝ)
def cube (H : Finset ℕ) := Set.Icc (0 : Domain H) 1
def Good (f : Domain H → ℝ) := LocallyLipschitzOn (cube H) f

theorem constant (H : Finset ℕ) (a : ℝ) : Good (fun _ : Domain H => a) :=
  ContDiffOn.locallyLipschitzOn (convex_Icc _ _) contDiffOn_const

theorem plus {ι : Type} (s : Finset ι) (f : ι → Domain H → ℝ) (m : ∀ i, Good (f i)) :
    Good (fun a => ∑ i ∈ s, f i a) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact constant _ _
  | @insert i s h ih =>
    simp only [sum_insert h]
    exact LocallyLipschitzOn.add (m i) ih

theorem compact_cube (H : Finset ℕ) : IsCompact (cube H) := isCompact_Icc

theorem Good.mult {f g : Domain H → ℝ} (a : Good f) (b : Good g) :
    Good (fun x => f x * g x) := by
  obtain ⟨_,u⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (compact_cube _) a
  obtain ⟨_,v⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (compact_cube _) b
  have k := u.prodMk v
  have h := (compact_cube H).image_of_continuousOn k.continuousOn
  have c : ContDiff ℝ 1 (fun z : ℝ × ℝ => z.1*z.2) := by fun_prop
  obtain ⟨L,m⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact h
    c.locallyLipschitz.locallyLipschitzOn
  have j := m.comp k (Set.mapsTo_image _ _)
  exact fun x _ => ⟨_,_,self_mem_nhdsWithin,j⟩

theorem times {ι : Type} (s : Finset ι) (f : ι → Domain H → ℝ) (m : ∀ i, Good (f i)) :
    Good (fun a => ∏ i ∈ s, f i a) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact constant _ _
  | @insert i s h ih =>
    simp only [prod_insert h]
    exact Good.mult (m i) ih

def zeta (t : ℝ) := (t-0.01)/(t+0.01)
def factor (c : Fin 4 → ℝ) (t : ℝ) :=
  23.680632001327476 * exp (-12.950966720631120*t/2) *
  (0.982/(1+164*t/hiEdge)+0.018/(1+0.1*t/hiEdge)) *
  (c 0 + c 1*zeta t + c 2*((3*(zeta t)^2-1)/2) + c 3*((5*(zeta t)^3-3*zeta t)/2))

theorem regular_factor (c : Fin 4 → ℝ) (t : ↥H) :
    Good (fun a : Domain H => factor c (a.2 t)) := by
  have d : ContDiff ℝ 1 (fun a : Domain H => a.2 t) :=
    (contDiff_apply ℝ (fun _ : ↥H => ℝ) t).comp contDiff_snd
  have nonneg (a : Domain H) (h : a ∈ cube H) : 0 ≤ a.2 t := h.1.2 t
  apply ContDiffOn.locallyLipschitzOn (convex_Icc _ _)
  have m : ContDiffOn ℝ 1 (fun a : Domain H => zeta (a.2 t)) (cube H) :=
    (d.contDiffOn.sub contDiffOn_const).div (d.contDiffOn.add contDiffOn_const)
      (fun a ha => by change a.2 t+0.01 ≠ 0; linarith only [nonneg a ha])
  unfold factor hiEdge
  fun_prop (disch := intro a ha; have := nonneg a ha; positivity)

def mesh : ℝ := 0.0021581
def knot (j : ℕ) := loEdge + mesh*j
def hat (j : ℕ) (t : ℝ) := max (1-|t-knot j|/mesh) 0

theorem regular_hat (j : ℕ) (H : Finset ℕ) : Good (fun a : Domain H => hat j a.1) := by
  have m : 0 < mesh := by norm_num [mesh]
  have f : LipschitzWith ⟨1/mesh,by positivity⟩
      (fun a : Domain H => 1-|a.1-knot j|/mesh) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    change dist _ _ ≤ (1/mesh)*dist a b
    rw [Real.dist_eq,show 1-|a.1-knot j|/mesh-(1-|b.1-knot j|/mesh) =
      (|b.1-knot j|-|a.1-knot j|)/mesh by ring,abs_div,abs_of_pos m,one_div,inv_mul_eq_div]
    apply div_le_div_of_nonneg_right _ m.le
    refine (abs_abs_sub_abs_le _ _).trans ?_
    rw [sub_sub_sub_cancel_right,← Real.dist_eq,dist_comm,Prod.dist_eq]
    exact le_max_left .. 
  exact (f.max_const 0).locallyLipschitz.locallyLipschitzOn

structure Table where
  coeff : Fin 13 → Fin 4 → ℝ
  value : Fin 13 → Fin 106 → ℝ

def formula (v : Table) (a : Domain H) := ∑ i : Fin 13,
  (∑ j : Fin 106, v.value i j * hat j.val a.1) * (∏ t : ↥H, factor (v.coeff i) (a.2 t))

theorem regular (v : Table) (H : Finset ℕ) : Good (formula (H:=H) v) := by
  unfold formula
  refine plus _ (fun i a => _ ) ?_
  intro i
  apply Good.mult
  · refine plus _ (fun j a => _) ?_
    intro j
    exact Good.mult (constant H _) (regular_hat _ H)
  · exact times _ (fun t a => factor (v.coeff i) (a.2 t)) (regular_factor _)



end FullRoots
end
end PrimeWindows.Gap.Frequency

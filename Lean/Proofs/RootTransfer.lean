module
public import RootCancel

@[expose] public section


namespace PrimeWindows.Gap.TrialBounds
open Finset Localize Progression Erase Form Schur Bare.Price Recompute Filter
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
variable {H : Finset ℕ} {x : ℕ} (d : Data H x) (φ : Test) (c : ℕ → ℕ)

/-- The diagonal quantities are finite sums on the specified tuples. -/
def norm (f : Vec) := pair d f f

structure Control (s : Losses) (e : ℝ) : Prop where
  v : norm d (Erase.cut d.discarded d.V) ≤ s.v/10^6+e
  u : norm d (Erase.cut d.discarded d.U) ≤ s.u/10^6+e
  f : norm d (Erase.cut d.discarded d.V - Erase.cut d.discarded d.U) ≤ s.f/10^6+e
  vv : norm d d.V ≤ 0.999999664309128073+e
  vu : 1.037118629661424094-e ≤ pair d d.V d.U
  uu : norm d d.U ≤ 1.208745707839616191+e

theorem second_eq (n : ℕ) :
    second d n = full d.roots n (Erase.cut d.discarded d.U) := by
  unfold second Data.v₁ Data.v₂
  rw [subtract,sub_sub_cancel]

theorem inner_eq (n : ℕ) : innerAll d n = full d.roots n d.U := by
  unfold innerAll Data.y₁ Data.y₂
  rw [subtract,sub_sub_cancel]

theorem difference (f g : Vec) :
    norm d (f-g) = norm d f - pair d f g - pair d g f + norm d g := by
  simp only [norm,pair,Pi.sub_apply,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

variable {d φ c}
theorem transfer_sq {e : ℝ} (h : Match d φ c e) {f g : Vec}
    (u : f ∈ vectors d) (v : g ∈ vectors d) :
    integr d φ c (f-g) (f-g) ≤ norm d (f-g)+4*e := by
  rw [sub_left,sub_right,sub_right,difference]
  unfold norm
  linarith only [(abs_le.mp (h _ u _ u)).2,(abs_le.mp (h _ u _ v)).1,
    (abs_le.mp (h _ v _ u)).1,(abs_le.mp (h _ v _ v)).2]

theorem recover_moments {s : Losses} (p : Match d φ c (tol/8))
    (a : avg x φ c d.firstBlock ≤ coarse+tol) (m : Control d s (tol/8)) :
    Moments d φ c s := by
  have i : d.V ∈ vectors d := by classical simp [vectors]
  have j : d.U ∈ vectors d := by classical simp [vectors]
  have l : Erase.cut d.discarded d.V ∈ vectors d := by classical simp [vectors]
  have r : Erase.cut d.discarded d.U ∈ vectors d := by classical simp [vectors]
  obtain ⟨a0,a1⟩ := simultaneous p
  have t : 0 < tol := by unfold tol; positivity
  have b := m.v
  have c₁ := m.u
  have e := m.vv
  have f := m.uu
  unfold norm at b c₁ e f
  refine ⟨a,by linarith only [(abs_le.mp a0).2],by linarith only [(abs_le.mp a1).2],?_,?_,?_,?_,?_,?_⟩
  · simp only [sq,pow_two]
    change integr d φ c (Erase.cut d.discarded d.V) (Erase.cut d.discarded d.V) ≤ _
    linarith only [(abs_le.mp (p _ l _ l)).2,t,b]
  · rw [show second d = _ from funext (second_eq d)]
    simp only [sq,pow_two]
    change integr d φ c (Erase.cut d.discarded d.U) (Erase.cut d.discarded d.U) ≤ _
    linarith only [(abs_le.mp (p _ r _ r)).2,t,c₁]
  · simp only [sq,pow_two]
    exact (transfer_sq p l r).trans (by linarith only [m.f,t])
  · simp only [sq,pow_two]
    change integr d φ c d.V d.V ≤ _
    linarith only [(abs_le.mp (p _ i _ i)).2,t,e]
  · rw [show innerAll d = _ from funext (inner_eq d)]
    change _ ≤ integr d φ c d.V d.U
    linarith only [(abs_le.mp (p _ i _ j)).1,t,m.vu]
  · rw [show innerAll d = _ from funext (inner_eq d)]
    simp only [sq,pow_two]
    change integr d φ c d.U d.U ≤ _
    linarith only [(abs_le.mp (p _ j _ j)).2,t,f]
#print axioms recover_moments

end
end PrimeWindows.Gap.TrialBounds

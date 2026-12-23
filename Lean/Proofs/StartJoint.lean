module
public import StartMass
public import StartApprox

@[expose] public section


namespace PrimeWindows.Gap.Frequency
open Finset Classical Filter Bare Guard Flanks Progression Extract RootBasis
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

open Localize Erase Form
variable {H R : Finset ℕ} {x p : ℕ} {φ : Test} {L K : ℝ} {F : ℕ → ℕ → Site H}


variable {A : ℕ} {β : ℝ} {d : Data H x} {f : Vec}

open TrialBounds
variable {D : ∀ t, Data H t}

/-- A finite approximation test entirely on the list of roots.
There is no bound on a prime or square sum over the interval here. -/
def Approx (η : ℝ) (D : ∀ t, Data H t) (K β : ℝ) :=
  ∀ᶠ x in atTop, ∃ f : Vec, Model (D x).roots f K β ∧
    pair (D x) ((D x).V-f) ((D x).V-f) ≤ η/16

def Limited (D : ∀ t, Data H t) :=
  H.card=34 ∧ ∃ M : ℝ, ∀ᶠ x in atTop, ∀ i ∈ (D x).roots.labels, |(D x).V i| ≤ M

theorem limited_of_valid (a : RootBasis.Valid D) : Limited D := by
  obtain ⟨size,M,h⟩ := a
  exact ⟨size,M,h.mono fun _ t i hi => (t.2 i hi).1⟩

theorem supply {η : ℝ} (posη : 0 < η) (adm : Admissible H) (small : ∀ i ∈ H, i ≤ A)
    (w : Narrow φ) (l : Lip φ L) (a : Limited D)
    (e : ∃ᶠ x in atTop, η < (alt φ (D x)).pairMass)
    (s : Approx η D K β) (r : 0 < β) (hb : β ≤ 1/2240)
    (loss : mainLoss K β < η/8) :
    Population H A β (rate η K L β) := by
  obtain ⟨size,M,k⟩ := a
  have pos : 0 < η/16 := by positivity
  intro B
  have step : ∀ᶠ x in atTop, B < x ∧
      (η < (alt φ (D x)).pairMass → ∃ T, Starts H T A (depth β x) x (rate η K L β)) := by
    filter_upwards [k,s,RootBasis.late,eventually_gt_atTop (max B 1),
      eventually_ge_atTop (2*A),grows.eventually (eventually_ge_atTop (max A 34)),
      (depth_high r).eventually (eventually_gt_atTop 0),
      (bound_limit K L β).eventually (gt_mem_nhds loss),
      err_vanish.eventually (ge_mem_nhds zero_lt_one),
      (error_zero L (M+K)).eventually (ge_mem_nhds pos)]
      with x b m h high t g j cost early err
    have z : max A 34 ≤ cutoff x := g
    have y : max B 1 < x := high
    have u : ∀ i ∈ H, i ≤ cutoff x := fun i hi => (small i hi).trans ((le_max_left _ _).trans z)
    obtain ⟨f,model,close⟩ := m
    have eq := approximation h l u size adm model b err close
    exact ⟨(le_max_left _ _).trans_lt y,fun mass => survive h ((le_max_right _ _).trans_lt y) l u
      ((le_max_right _ _).trans z) size adm t small w model r (by linarith only [hb])
      early j cost.le mass eq⟩
  obtain ⟨x,mass,gt,ok⟩ := (e.and_eventually step).exists
  exact ⟨x,gt,ok mass⟩

theorem general {η : ℝ} (posη : 0 < η) (adm : Admissible H) (w : Narrow φ) (a : Limited D)
    (e : ∃ᶠ x in atTop, η < (alt φ (D x)).pairMass)
    (s : ∃ K : ℝ, ∀ β : ℝ, 0 < β → β ≤ 1/2240 → Approx η D K β) :
    Meets Follows H := by
  obtain ⟨K,m⟩ := s
  obtain ⟨β,r,hb,loss⟩ := choose_beta K (show 0 < η/8 by positivity)
  obtain ⟨L,l⟩ := lip φ
  have small : ∀ i ∈ H, i ≤ H.sup id := fun _ hi => Finset.le_sup (f:=id) hi
  exact follows a.1 small r hb (supply posη adm small w l a e (m β r hb) r hb loss)
    (rate_pos posη K β l.1)

theorem joint (adm : Admissible H) (w : Narrow φ) (a : Common φ D)
    (s : ∃ K : ℝ, ∀ β : ℝ, 0 < β → β ≤ 1/2240 → Approx reserve1 D K β) :
    Meets Follows H :=
  general (by norm_num [reserve1] : 0 < reserve1) adm w (limited_of_valid a.1)
    ((earned adm a).mono fun _ t => t.2).frequently s
#print axioms general
#print axioms supply
#print axioms joint

end
end PrimeWindows.Gap.Frequency

module
public import StripRamp

@[expose] public section


namespace PrimeWindows.Gap.Frequency
open Finset Classical Filter Bare Guard Flanks Progression Extract RootBasis
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

open Localize Erase Form
variable {H R : Finset ℕ} {x p : ℕ} {φ : Test} {L K : ℝ} {F : ℕ → ℕ → Site H}


open Real
variable {i j : ℕ} {z u v δ : ℝ} {P : Finset ℕ}

open TrialBounds
variable {d : Data H x} {D : ∀ t, Data H t} {β : ℝ}

theorem span_nonneg (h : Late x) (a : p ∈ allPrimes x) : 0 ≤ spanAt x p :=
  div_nonneg (log_nonneg (by exact_mod_cast (ends_rough a).2.2.one_le)) (zero_le_one.trans h.lg)

theorem ramp_step (g : 0 < δ) (k : 0 < K) (s : 0 ≤ v) {b c : ℝ}
    (hb : |b| ≤ K) (hc : |c| ≤ K)
    (step : loEdge ≤ u → u+v ≤ hiEdge → |b-c| ≤ K*v) :
    |b*ramp δ u-c*ramp δ (u+v)| ≤ slope K δ * v := by
  have l := ramp_lip g (show u ≤ u+v by linarith)
  rw [add_sub_cancel_left] at l
  have pay : K*(v/δ) ≤ slope K δ*v := by
    unfold slope
    linarith only [mul_nonneg k.le s, show K*(v/δ) = K/δ*v by ring]
  by_cases left : loEdge ≤ u
  · by_cases right : u+v ≤ hiEdge
    · simpa using ramp_product g (show u ≤ u+v by linarith) k hc
        (by simpa using step left right : |b-c| ≤ K*(u+v-u))
    rw [off_right g (le_of_not_ge right),sub_zero] at l
    rw [off_right g (le_of_not_ge right),mul_zero,sub_zero,abs_mul]
    exact (mul_le_mul hb l (abs_nonneg _) k.le).trans pay
  have e := off_left g (le_of_not_ge left)
  rw [e,zero_sub,abs_neg] at l
  rw [e,mul_zero,zero_sub,abs_neg,abs_mul]
  exact (mul_le_mul hc l (abs_nonneg _) k.le).trans pay

def smoothed (x : ℕ) (F : ℕ → ℕ → Site H) (f : Vec) (δ : ℝ) : Vec :=
  fun i => f i * ramp δ (axis x (F i))

theorem inserted (a : p ∈ allPrimes x) (k : j ∈ base R F p)
    (f : Vec) (δ : ℝ) (s : ↥H) :
    entry x p R F (smoothed x F f δ) j (some s) =
      entry x p R F f j (some s) * ramp δ (axis x (F j)+spanAt x p) := by
  unfold entry
  rw [sum_mul]
  apply sum_congr rfl
  intro i hi
  obtain ⟨m,b⟩ := mem_filter.mp hi
  have l : F i p ≠ none := by simp [b]
  have h : axis x (F i) = axis x (F j)+spanAt x p := by
    rw [axis,axis,spanAt,height_remove a k m l,add_div,add_comm]
  rw [smoothed,h]

/-- Check conditions on the untapered coefficient table. The local
difference test is made only when neither end cut is crossed. -/
structure Profile (d : Data H x) (K : ℝ) : Prop where
  legal : Legal d.roots
  down : Hereditary x d.roots.labels (RootBasis.assign d.roots)
  pos : 0 < K
  bounded : ∀ i ∈ d.roots.labels, |d.V i| ≤ K
  support : ∀ i ∈ d.roots.labels, d.V i ≠ 0 →
    loEdge ≤ axis x (RootBasis.assign d.roots i) ∧ axis x (RootBasis.assign d.roots i) ≤ hiEdge
  step : ∀ p ∈ tested x (1/2240), ∀ j ∈ base d.roots.labels (RootBasis.assign d.roots) p,
    ∀ s : ↥H, loEdge ≤ axis x (RootBasis.assign d.roots j) →
      axis x (RootBasis.assign d.roots j)+spanAt x p ≤ hiEdge →
      |d.V j - entry x p d.roots.labels (RootBasis.assign d.roots) d.V j (some s)| ≤ K*spanAt x p

#print axioms ramp_step
#print axioms inserted

end
end PrimeWindows.Gap.Frequency

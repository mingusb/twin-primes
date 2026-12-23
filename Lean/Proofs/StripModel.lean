module
public import StripSmooth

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

def truncatedV (d : Data H x) (δ : ℝ) :=
  smoothed x (RootBasis.assign d.roots) d.V δ

theorem comparison (h : Late x) (hb : β ≤ 1/2240) (hf : p ∈ tested x β) :
    p ∈ allPrimes x ∧ p ∈ tested x (1/2240) := by
  have j : (1:ℝ) ≤ x := by exact_mod_cast h.pos
  have cap : depth β x ≤ x := by
    have a : (depth β x:ℝ) ≤ (x:ℝ)^β := Nat.floor_le (by positivity)
    exact Nat.cast_le.mp (a.trans ((rpow_le_rpow_of_exponent_le j
      (show β ≤ 1 by linarith)).trans_eq (Real.rpow_one _)))
  have cap2 : depth β x ≤ depth (1/2240) x :=
    Nat.floor_mono (rpow_le_rpow_of_exponent_le j hb)
  exact ⟨mem_sdiff.mpr ⟨Nat.primesLE_mono cap (mem_sdiff.mp hf).1,(mem_sdiff.mp hf).2⟩,
    mem_sdiff.mpr ⟨Nat.primesLE_mono cap2 (mem_sdiff.mp hf).1,(mem_sdiff.mp hf).2⟩⟩

theorem build_model (h : Late x) (m : Profile d K) (g : 0 < δ) (hb : β ≤ 1/2240) :
    Model d.roots (truncatedV d δ) (slope K δ) β := by
  have pos := m.pos
  have inc : K ≤ slope K δ := le_add_of_nonneg_right (by positivity)
  refine ⟨m.legal,pos.trans_le inc,?_,?_⟩
  · intro i hi
    rw [truncatedV,smoothed,abs_mul,abs_of_nonneg (ramp_bounds _ _).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (ramp_bounds _ _).2).trans
      ((m.bounded i hi).trans inc)
  intro p hp
  obtain ⟨a,b⟩ := comparison h hb hp
  refine ⟨m.down p a,?_⟩
  intro j hj s
  rw [truncatedV,inserted a hj,smoothed]
  exact ramp_step g pos (span_nonneg h a) (m.bounded j (mem_filter.mp hj).1)
    (entry_bound (visible m.legal) m.bounded pos.le j p (some s)) (m.step p b j hj s)

theorem same_mass (m : Profile d K) (i : ℕ) (hi : i ∈ d.roots.labels) :
    rootMass d i = coeff x (RootBasis.assign d.roots i)/Erase.scale x^34 := by
  rw [coeff_form,rootMass,number (routing m.legal) hi]
  ring

theorem price_point (m : Profile d K) (i : ℕ) (hi : i ∈ d.roots.labels)
    (h : Late x) (g : 0 < δ) :
    rootMass d i * ((d.V-truncatedV d δ) i * (d.V-truncatedV d δ) i) ≤
      K^2*(strip x (RootBasis.assign d.roots i) loEdge δ +
        strip x (RootBasis.assign d.roots i) (hiEdge-δ) δ) := by
  let w := RootBasis.assign d.roots i
  have z := (ramp_bounds δ (axis x w))
  let r := ramp δ (axis x w)
  have a : |d.V i-d.V i*r| ≤ K := by
    rw [← mul_one_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr z.2)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (by unfold r;linarith [z.1] : 1-r ≤ 1)).trans (m.bounded i hi)
  have b : 0 ≤ coeff x w/Erase.scale x^34 := div_nonneg (coeff_pos _ _) (by positivity)
  rw [same_mass m i hi,strip_form h,strip_form h,Pi.sub_apply,truncatedV,smoothed]
  change coeff x w / Erase.scale x ^ 34 * ((d.V i - d.V i*r) * (d.V i - d.V i*r)) ≤ _
  by_cases e : d.V i = 0
  · simp only [e,zero_mul,sub_zero,mul_zero]
    exact mul_nonneg (sq_nonneg _) (add_nonneg (ite_nonneg b le_rfl) (ite_nonneg b le_rfl))
  obtain ⟨low,high⟩ := m.support i hi e
  have y : (d.V i-d.V i*r)*(d.V i-d.V i*r) ≤ K^2 := by
    simpa [pow_two] using pow_le_pow_left₀ (abs_nonneg _) a 2
  have p := mul_le_mul_of_nonneg_left y b
  rw [mul_comm _ (K^2)] at p
  by_cases k : inside loEdge δ (axis x w)
  · rw [ite_eq_left k]
    exact p.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (ite_nonneg b le_rfl)) (sq_nonneg _))
  rw [ite_eq_right k,zero_add]
  by_cases v : inside (hiEdge-δ) δ (axis x w)
  · rwa [ite_eq_left v]
  rw [ite_eq_right v,mul_zero]
  have e1 : loEdge+δ ≤ axis x w := le_of_not_ge (fun t => k ⟨low,t⟩)
  have e2 : axis x w ≤ hiEdge-δ := le_of_not_ge (fun t => v ⟨t,by rw [sub_add_cancel];exact high⟩)
  simp [r,ramp_self g e1 e2]
#print axioms price_point

end
end PrimeWindows.Gap.Frequency

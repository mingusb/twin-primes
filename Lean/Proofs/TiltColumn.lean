module
public import TiltConvolution

@[expose] public section


namespace PrimeWindows.Gap.Renewal.Buchstab
open Real Set MeasureTheory Filter
noncomputable section
set_option maxHeartbeats 1150000

open Knots

theorem early (p : Cubic) {y z : ℝ} (hy : 0 < y) (z0 : 0 ≤ z) (zy : z ≤ y) :
    (∫ t in (0:ℝ)..z, projected p y t) = 0 := by
  have h : (∫ t in (0:ℝ)..z, projected p y t) = ∫ _ in (0:ℝ)..z, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le z0]
    intro t ht
    dsimp only [projected,smooth]
    rw [max_eq_left ((div_le_one hy).mpr (ht.2.trans zy)),intervalIntegral.integral_same,
      mul_zero,mul_zero]
  rw [h]
  simp

theorem column {i : ℕ} {ρ v : ℝ → ℝ} {x : ℝ} (a : Line) (hi : i < 107)
    (h : Prefix (threshold i) v) (cap : ∀ u ≥ 0, ρ u ≤ 1)
    (hx : 0 ≤ x) (hx' : x*T*K ≤ tilted (poly a) ρ v (threshold i)) :
    Evidence (poly a) i x := by
  obtain ⟨_,sz,l,u⟩ := cover_band hi
  have bz : ((band i).2:ℝ) ≤ Y := (l.trans u).trans
    (by exact_mod_cast (show (band i).1 ≤ Y by unfold Y;omega))
  have z := (parts (poly a) h.pos)
  have q := intervalIntegral.integral_add_adjacent_intervals
    (z.integrable (0:ℝ) (band i).2 le_rfl (Nat.cast_nonneg _) bz)
    (z.integrable (band i).2 Y (Nat.cast_nonneg _) bz le_rfl)
  rw [early _ h.pos (Nat.cast_nonneg _) l,zero_add] at q
  refine ⟨hx,density,H (threshold i),projected (poly a) (threshold i),
    density_law,z,?_⟩
  have m := together (poly a) h cap
  rw [← q] at m
  exact hx'.trans m

/-- No inferred price for the individual columns is supplied by the caller. -/
def Profiles (m : Line → ℕ → ℝ) : Prop :=
  ∀ i < 107, ∀ a ∈ lines, ∃ ρ v, Prefix (threshold i) v ∧ (∀ u ≥ 0, ρ u ≤ 1) ∧
    0 ≤ m a i ∧ m a i*T*K ≤ tilted (poly a) ρ v (threshold i)

theorem profiles {m : Line → ℕ → ℝ} (h : Profiles m) : ValidInput m := by
  intro i hi a ha
  obtain ⟨_,_,p,c,z,q⟩ := h i hi a ha
  exact column a hi p c z q

#print axioms profiles

end
end PrimeWindows.Gap.Renewal.Buchstab

import SlidePay

namespace GapTwo.Shape
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open Strip.Survivor.Ordinary
open Strip.Triple (Y yp yl y_top)
open Wu2004MeanValue MathlibNt.SieveTheory.LinearSieve
open GapTwo.Screen
open GapTwo.Linear (rad baseSet kept)
open Strip.Triple (atLog)
open GapTwo.Quartic
noncomputable section

variable {a : ℕ → ℝ}

def bill (v : ℝ) := Slide.burden v * fraction v
def limit (v : ℝ) := bill v / Slide.row v

theorem smaller {v : ℝ} (p : 0 < v) (h : v ≤ 1) :
    0 < limit v ∧ limit v < Slide.target v := by
  have y : 0 < Slide.row v := lt_of_lt_of_le (by positivity : 0 < 1.62186*v) (le_max_left _ _)
  have k := (show (0:ℝ)<1/27 by norm_num).trans_le (minimum p h)
  have u : 0 < Slide.burden v := by unfold Slide.burden;positivity
  exact ⟨div_pos (mul_pos u k) y,div_lt_div_of_pos_right
    (mul_lt_of_lt_one_right u (strict p)) y⟩

theorem sheet (m : Slide.Motion a) :
    ∀ᶠ X : ℕ in atTop, 0 < crowd (a X) X ∧
      rate (a X) X - limit (a X) < (Soft.twins X).card / crowd (a X) X ∧
      ((Soft.twins X).card:ℝ) / crowd (a X) X ≤ rate (a X) X := by
  filter_upwards [m.small,shaped_upper m,Slide.table m (by norm_num : (0:ℝ)<0.0000001) 5,
    eventually_ge_atTop 4] with X y z b x
  have r : 0 < Slide.row (a X) := b.1
  have w : Slide.row (a X) * forecast X < crowd (a X) X := b.2
  have k := (mul_pos r (Moving.positive (show 1 < X by omega))).trans w
  have h := (smaller y.1 y.2).1
  have u : limit (a X) * (Slide.row (a X)*forecast X) = bill (a X)*forecast X := by
    rw [←mul_assoc,limit,div_mul_cancel₀ _ r.ne']
  have v := mul_lt_mul_of_pos_left w h
  rw [u] at v
  change ((candidates (a X) X).card:ℝ) < bill (a X)*forecast X at z
  rw [Quartic.rate,decompose y.1 y.2 x]
  refine ⟨k,?_,div_le_div_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _)) k.le⟩
  rw [lt_div_iff₀ k,sub_mul,div_mul_cancel₀ _ k.ne']
  linarith only [v,z]

theorem score (m : Slide.Motion a) :
    ∀ᶠ X : ℕ in atTop, ∀ h : ℝ, 0 ≤ h → h ≤ rate (a X) X →
      (h * Slide.row (a X) - bill (a X))*forecast X < (Soft.twins X).card := by
  filter_upwards [m.small,shaped_upper m,Slide.table m (by norm_num : (0:ℝ)<0.0000001) 5,
    eventually_ge_atTop 4] with X z b t x h y u
  have k := (mul_pos t.1 (Moving.positive (show 1 < X by omega))).trans t.2
  rw [Quartic.rate,le_div_iff₀ k,decompose z.1 z.2 x] at u
  change _ < bill (a X)*forecast X at b
  have r : Slide.row (a X)*forecast X < crowd (a X) X := t.2
  linarith only [u,b,mul_le_mul_of_nonneg_left r.le y]

theorem sufficient (m : Slide.Motion a)
    (g : ∀ N : ℕ, ∃ X ≥ N, limit (a X) ≤ rate (a X) X) : Shared.Goal :=
  Slide.pass ((sheet m).mono fun _ r => ⟨r.1,r.2.1⟩) g

#print axioms smaller
#print axioms sheet
#print axioms score
#print axioms sufficient
end
end GapTwo.Shape

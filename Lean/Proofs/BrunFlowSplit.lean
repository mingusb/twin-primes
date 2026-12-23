module
public import BrunHighTarget

@[expose] public section


namespace PrimeWindows.Brun.Running
open Finset PrimeWindows.checks Real Repair Endpoint
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

/-- The tilted reciprocal price decreases to its minimum at t and
increases afterwards. Keep monotone accounts in both directions. -/
def down (t x : ℕ) := level (min (x:ℝ) t) t
def up (t x : ℕ) := level (max (x:ℝ) t) t - 4*t

theorem falling {x y t : ℝ} (lo : 0 < x) (m : x ≤ y) (h : y ≤ t) :
    level y t ≤ level x t := by
  have b := lo.trans_le m
  have z : x*y ≤ t*t := mul_le_mul (m.trans h) h b.le (b.le.trans h)
  unfold level
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr m) (sub_nonneg.mpr z)]

theorem rising {x y t : ℝ} (lo : 0 < t) (m : t ≤ x) (h : x ≤ y) :
    level x t ≤ level y t := by
  have a := lo.trans_le m
  have b := a.trans_le h
  have z : t*t ≤ x*y := mul_le_mul m (m.trans h) lo.le a.le
  unfold level
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr z)]

theorem split_cost {t x : ℕ} (ht : 0<t) :
    level x t = down t x + up t x := by
  have h : level t t = 4*t := by
    unfold level
    have v : 0 < (t:ℝ) := by positivity
    field_simp;ring
  unfold down up
  rcases le_total (x:ℝ) (t:ℝ) with w|w
  · rw [min_eq_left w,max_eq_right w,h];ring
  · rw [min_eq_right w,max_eq_left w,h];ring

theorem monotone {t a b : ℕ} (ht : 0 < t) (ha : 0 < a) (h : a ≤ b) :
    down t b ≤ down t a ∧ up t a ≤ up t b := by
  have s : 0 < (t:ℝ) := by positivity
  have v := Nat.cast_le (α:=ℝ) |>.mpr h
  exact ⟨falling (lt_min (by positivity) s) (min_le_min v le_rfl) (min_le_right _ _),
         sub_le_sub_right (rising s (le_max_right _ _) (max_le_max v le_rfl)) _⟩

theorem around {t a b x : ℕ} (ht : 0<t) (ha : 0<a) (l : a ≤ x) (h : x ≤ b) :
    down t b + up t a ≤ level x t ∧ level x t ≤ down t a + up t b := by
  have i := monotone ht ha l
  have j := monotone ht (ha.trans_le l) h
  rw [split_cost ht]
  exact ⟨add_le_add j.1 i.2,add_le_add i.1 j.2⟩

theorem le_real {t x : ℕ} (hx : 1 < x) :
    level x t ≤ (t:ℝ)^2 * weight x + 2*x := by
  have e := under (x:=(x:ℝ)) (by exact_mod_cast hx)
    (r:=(x:ℝ)) (by positivity) (t:ℝ)
  rwa [sub_self,mul_zero,add_zero] at e

/-- Both neighboring integers are still in the block. Thus averaging their
two tilted prices pays for the reciprocal of the auxiliary pair exactly. -/
theorem two_sides {a b t x : ℕ} (h : 0<t) (p : 0<a) (l : a < x) (u : x < b) :
    (t:ℝ)^2 * weight x + 2*x ≤ down t a + up t b := by
  have m := (around (x:=x-1) h p (by omega) (show x-1 ≤ b by omega)).2
  have k := (around (x:=x+1) h p (by omega) (show x+1 ≤ b by omega)).2
  have e : level (↑(x-1:ℕ):ℝ) t+level (↑(x+1:ℕ):ℝ) t =
      2*((t:ℝ)^2*weight x+2*x) := by
    have px : 1 < (x:ℝ) := by exact_mod_cast (show 1<x by omega)
    have a : 0 < (x:ℝ)-1 := by linarith
    unfold level weight
    rw [Nat.cast_sub (show 1 ≤ x by omega),Nat.cast_add,Nat.cast_one]
    field_simp
    ring
  linarith only [e,m,k]

#print axioms around
#print axioms two_sides

end
end PrimeWindows.Brun.Running

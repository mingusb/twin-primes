module
public import GapRationalShape

@[expose] public section


/-! Direct comparison of the rounded sample with the decreasing
rational profile at every point to its right. -/
namespace PrimeWindows.Gap.Renewal
open Real MeasureTheory Set
noncomputable section

open Knots

def finiteTest (n d : Fin 6 → ℕ) : Bool :=
  decide (∀ i j : Fin 6, i ≤ j → n j * d i ≤ n i * d j)

theorem from_decision {n d : Fin 6 → ℕ} (ok : finiteTest n d = true) :
    orderedPair n d := by
  unfold finiteTest at ok
  unfold orderedPair
  exact of_decide_eq_true ok

def admissible (p : Cubic) : Bool := finiteTest (numer p) denom

def good (a : Line) :=
  admissible (poly a) && decide (value (poly a) 0 ≤ 900*K) &&
  decide (0 ≤ 2*(a.c0-a.c1+a.c2-a.c3) ∧
    0 ≤ 6*a.c0-2*a.c1-6*a.c2+18*a.c3 ∧ 0 ≤ 6*a.c0+2*a.c1-6*a.c2-18*a.c3 ∧
    0 ≤ 2*(a.c0+a.c1+a.c2+a.c3))

theorem a1 : good row1 = true := by decide +kernel
theorem a2 : good row2 = true := by decide +kernel
theorem a3 : good row3 = true := by decide +kernel
theorem a4 : good row4 = true := by decide +kernel
theorem a5 : good row5 = true := by decide +kernel
theorem a6 : good row6 = true := by decide +kernel
theorem a7 : good row7 = true := by decide +kernel
theorem a8 : good row8 = true := by decide +kernel
theorem a9 : good row9 = true := by decide +kernel
theorem a10 : good row10 = true := by decide +kernel
theorem a11 : good row11 = true := by decide +kernel
theorem a12 : good row12 = true := by decide +kernel
theorem a13 : good row13 = true := by decide +kernel

theorem shape_check : lines.all good = true := by
  simp only [lines,List.all_cons,List.all_nil,a1,a2,a3,a4,a5,a6,a7,
    a8,a9,a10,a11,a12,a13,Bool.and_true]

structure Valid (p : Cubic) : Prop where
  order : orderedPair (numer p) denom
  start : value p 0 ≤ 900*K

theorem valid {a : Line} (h : a ∈ lines) : Valid (poly a) := by
  have r := List.all_eq_true.mp shape_check a h
  unfold good at r
  have s := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp r).1
  refine ⟨?_,of_decide_eq_true s.2⟩
  exact from_decision s.1

theorem casts (p : Cubic) (z : ℕ) :
    (evalN p z:ℝ) = numR p z ∧ (evalD z:ℝ) = denR z := by
  unfold evalN evalD numR denR scaled
  push_cast
  exact ⟨rfl, by ring⟩

theorem up_mul (x y : ℕ) (p : 0 < y) : x ≤ up x y*y := by
  have a := Nat.mod_add_div (x+y-1) y
  have b := Nat.mod_lt (x+y-1) p
  unfold up
  rw [mul_comm]
  omega

theorem up_cast (x y : ℕ) (p : 0 < y) : (x:ℝ) ≤ (up x y:ℝ)*y := by
  exact_mod_cast up_mul x y p

theorem sample (p : Cubic) (z : ℕ) : rational p z * K ≤ (value p z:ℝ) := by
  have b : 0 < (evalD z:ℝ) := (casts p z).2.symm ▸ den_pos (Nat.cast_nonneg z)
  have i : 0 < evalD z := by exact_mod_cast b
  have h := up_cast ((evalN p z)^2*K) _ (pow_pos i 2)
  push_cast at h
  unfold rational
  rw [←(casts p z).1,←(casts p z).2,div_pow,div_mul_eq_mul_div]
  exact (div_le_iff₀ (pow_pos b _)).mpr h

theorem majorant {p : Cubic} (h : Valid p) {z : ℕ} {x : ℝ} (hz : (z:ℝ) ≤ x) :
    rational p x * K ≤ (value p z:ℝ) :=
  (mul_le_mul_of_nonneg_right (falls h.order (Nat.cast_nonneg _) hz)
    (Nat.cast_nonneg _)).trans (sample p z)

theorem ceiling {p : Cubic} (h : Valid p) {x : ℝ} (a : 0 ≤ x) :
    rational p x * K ≤ 900*(K:ℝ) := by
  apply le_trans (majorant h (show ((0:ℕ):ℝ) ≤ x by simpa))
  exact_mod_cast h.start

#print axioms shape_check
#print axioms valid
#print axioms sample
#print axioms majorant

end
end PrimeWindows.Gap.Renewal

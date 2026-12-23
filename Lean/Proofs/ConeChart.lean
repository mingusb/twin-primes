module
public import ConeSupport

@[expose] public section


namespace Calculator.Cone
open MeasureTheory Set
noncomputable section
set_option maxHeartbeats 1200000


variable {n k : ℕ}
def columns (T : Fin (n+1) → V n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i j => T j.succ i - T 0 i)
def delta (T : Fin (n+1) → V n) : V n →L[ℝ] V n :=
  (columns T).toLin'.toContinuousLinearMap
def cell (T : Fin (n+1) → V n) := vector T '' base n 1

theorem determinant (T : Fin (n+1) → V n) :
    (delta T).det = (columns T).det := LinearMap.det_toLin' _

theorem chart (T : Fin (n+1) → V n) :
    vector T = fun v => T 0 + delta T v := by
  funext v i
  simp [vector,mix_eq,linear,delta,Matrix.toLin'_apply,Matrix.mulVec,dotProduct,columns]

theorem inj (T : Fin (n+1) → V n) (h : (columns T).det ≠ 0) : Function.Injective (vector T) := by
  have p : LinearMap.det (columns T).toLin' ≠ 0 := (determinant T).trans_ne h
  rw [chart]
  intro x y e
  exact ((columns T).toLin'.equivOfDetNeZero p).injective (add_left_cancel e)

theorem der (T : Fin (n+1) → V n) (v : V n) (_ : v ∈ base n 1) :
    HasFDerivWithinAt (vector T) (delta T) (base n 1) v := by
  rw [chart]
  exact ((delta T).hasFDerivAt.const_add (T 0)).hasFDerivWithinAt

theorem measurable {T : Fin (n+1) → V n} (h : (columns T).det ≠ 0) :
    MeasurableSet (cell T) :=
  measurable_image_of_fderivWithin (open_base n 1).measurableSet (der T) (inj T h).injOn

theorem transport {T : Fin (n+1) → V n} (h : (columns T).det ≠ 0)
    (g : V n → ℝ) :
    (∫ x in cell T, g x) = |(columns T).det| * ∫ v in base n 1, g (vector T v) := by
  rw [cell,integral_image_eq_integral_abs_det_fderiv_smul volume
    (open_base n 1).measurableSet (der T) (inj T h).injOn g]
  simp only [determinant,smul_eq_mul,integral_const_mul]

theorem floor {T : Fin (n+1) → V n} {g : Fin (n+1) → V k}
    (f : V n → ℝ) (h : (columns T).det ≠ 0)
    (hi : IntegrableOn f (cell T) volume) (p : ∀ i j, 0 < g i j)
    (hf : ∀ v ∈ base n 1, value (vector g v) ≤ f (vector T v)) :
    |(columns T).det| * (value (centre g)/(n.factorial:ℝ)) ≤ ∫ x in cell T, f x := by
  rw [transport h]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply lower_integral p _ hf
  have u := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    (open_base n 1).measurableSet (der T) (inj T h).injOn f).mp hi
  have v := u.const_mul |(columns T).det|⁻¹
  simpa only [IntegrableOn,determinant,smul_eq_mul,inv_mul_cancel_left₀ (abs_ne_zero.mpr h)] using v

#print axioms floor

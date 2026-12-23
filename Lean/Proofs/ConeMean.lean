module
public import OpenCone

@[expose] public section


namespace Calculator.Cone
open MeasureTheory Set
noncomputable section
set_option maxHeartbeats 1200000


def sliceMass (n : ℕ) (c b d h x : ℝ) :=
  ((c+b*x)+(h-x)*d/(n+1:ℝ))*(h-x)^n/n.factorial

def prim (n : ℕ) (c b d h x : ℝ) :=
  (-(c+b*h)*(h-x)^(n+1)/(n+1:ℝ)-(d/(n+1:ℝ)-b)*(h-x)^(n+2)/(n+2:ℝ))/n.factorial

theorem primitive (n : ℕ) (c b d h x : ℝ) :
    HasDerivAt (prim n c b d h) (sliceMass n c b d h x) x := by
  have t := (hasDerivAt_id' x).const_sub h
  have a := ((t.pow (n+1)).const_mul (-(c+b*h))).div_const ((n:ℝ)+1)
  have v := ((t.pow (n+2)).const_mul (d/((n:ℝ)+1)-b)).div_const ((n:ℝ)+2)
  convert (a.fun_sub v).div_const (n.factorial:ℝ) using 1
  · rfl
  simp only [sliceMass,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
    show n+2-1 = n+1 by omega,pow_succ]
  field_simp
  ring

theorem area (n : ℕ) (c b d h : ℝ) (ph : 0 < h) :
    (∫ x in Ioo 0 h, sliceMass n c b d h x) =
       (c+h*(b+d)/((n+1:ℕ)+1:ℝ))*h^(n+1)/((n+1).factorial:ℝ) := by
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le ph.le]
  have der : ∀ x ∈ uIcc 0 h, HasDerivAt (prim n c b d h) (sliceMass n c b d h x) x :=
    fun x _ => primitive _ _ _ _ _ x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der
    (Continuous.intervalIntegrable (by unfold sliceMass; fun_prop) _ _)]
  simp only [prim,sub_self,zero_pow (by omega : n+1≠0),zero_pow (by omega : n+2≠0),
    mul_zero,zero_div,sub_zero,zero_sub,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

theorem mean (n : ℕ) (c : ℝ) (d : V n) (h : ℝ) (ph : 0 < h) :
    (∫ x in base n h, linear c d x) =
      (c+h*(∑ i, d i)/((n:ℝ)+1))*h^n/(n.factorial:ℝ) := by
  induction n generalizing c h with
  | zero =>
    have z : base 0 h = univ := by ext; simp [base,ph]
    rw [z,setIntegral_univ]
    change (∫ x, linear c d x ∂(Measure.pi (fun _ => volume))) = _
    rw [Measure.pi_of_empty _ (0:V 0),integral_dirac]
    simp [linear]
  | succ n ih =>
    rw [integrate _ (linear_ok _ _ _),Fin.sum_univ_succ d,
      ← area n c (d 0) (∑ i : Fin n, d i.succ) h ph]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    let e := fun i : Fin n => d i.succ
    have eq (y : V n) : linear c d (put x y) = linear (c+d 0*x) e y := by
      simp only [linear,Fin.sum_univ_succ,put,Fin.cons_zero,Fin.cons_succ,e,add_assoc]
    simp only [eq]
    exact ih (c+d 0*x) e (h-x) (sub_pos.mpr hx.2)

#print axioms mean

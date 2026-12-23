module
public import Pomerance

@[expose] public section


/-! Transfer to real endpoints with the inclusive convention of the
published counting function. Never assume that rounding preserves
the numerical right hand side. -/
namespace SingleBase.Pom
open Finset Real
noncomputable section

open Filter ShiftTransfer SieveFusion

theorem change {x y : ℝ} (big : Large x) (inc : x ≤ y) :
    Large y ∧ third x ≤ third y ∧
      log x/log (log x) ≤ log y/log (log y) := by
  obtain ⟨px,lx,ux⟩ := triple big
  have lxp : 0 < log x := by linarith
  have step := log_le_log (by linarith : 0 < x) inc
  have lyp := lxp.trans_le step
  have uu := log_le_log lxp step
  have uxp : 0 < log (log x) := by linarith
  have uy := uxp.trans_le uu
  have c : third x ≤ third y := log_le_log uxp uu
  refine ⟨⟨big.1.trans inc,big.2.trans c⟩,c,(div_le_div_iff₀ uxp uy).mpr ?_⟩
  have h := log_le_sub_one_of_pos (div_pos lyp lxp)
  rw [log_div lyp.ne' lxp.ne',le_sub_iff_add_le,le_div_iff₀ lxp] at h
  nlinarith only [h,mul_nonneg (sub_nonneg.mpr step) (sub_nonneg.mpr ux.le)]

theorem saving_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : saving x ≤ saving y :=
  max_le_max (by linarith) (by linarith [log_le_log hx h])

theorem as_exp {x z : ℝ} (px : 0 < x) :
    x ^ (1-z/(2*log (log x))) = x * exp (-(log x/log (log x))*z/2) := by
  rw [rpow_def_of_pos px,show log x * (1-z/(2*log (log x))) =
    log x + (-(log x/log (log x))*z/2) by
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring,exp_add,exp_log px]

theorem enlarge {x : ℝ} (big : Large x) :
    ceiling ⌈x⌉₊ (saving (third ↑⌈x⌉₊)) ≤
      2 * (x * exp (-(log x/log (log x))*saving (third x)/2)) := by
  obtain ⟨px,lx,ux⟩ := triple big
  have xp : 0 < x := by linarith
  have z : 0 < third x := by linarith [big.2]
  obtain ⟨_,inc,rate⟩ := change big (Nat.le_ceil x)
  have n1 := Nat.le_ceil x
  have n2 := Nat.ceil_lt_add_one xp.le
  have ly : 0 < log ↑⌈x⌉₊ := log_pos (px.trans_le n1)
  have uy := log_le_log (by linarith : 0 < log x) (log_le_log xp n1)
  have sp : 0 < saving (third x) := lt_of_lt_of_le (by linarith : 0 < third x+1/2)
    (le_max_left ..)
  have den := mul_le_mul rate (saving_mono z inc) sp.le
    (div_nonneg ly.le (by linarith))
  rw [ceiling,as_exp (xp.trans_le n1),← mul_assoc]
  exact mul_le_mul (by linarith) (exp_le_exp.mpr (by linarith only [den]))
    (exp_pos _).le (by positivity)

/-- Same composite test and real, inclusive cutoff as in the definition
preceding Theorem 2 of Pomerance (1981). -/
def pseudoprimes (x : ℝ) := (Icc 2 ⌊x⌋₊).filter fun n : ℕ =>
  ¬ n.Prime ∧ 2^(n-1) ≡ 1 [MOD n]

theorem fits (x : ℝ) : pseudoprimes x ⊆ errs (fermat 2) ⌈x⌉₊ := by
  intro n hn
  obtain ⟨a,e,p⟩ := mem_filter.mp hn
  have low : 3 < n := by
    have k := (mem_Icc.mp a).1
    have h : n ≠ 2 := by rintro rfl; exact e Nat.prime_two
    have i : n ≠ 3 := by rintro rfl; exact e Nat.prime_three
    omega
  have upper : ⌊x⌋₊ ≤ ⌈x⌉₊ := Nat.floor_le_ceil x
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨low,(mem_Icc.mp a).2.trans upper⟩,
    (same_test ..).mpr (Or.inr p),e⟩

def limitLine (x w : ℝ) := x * exp (-(log x/log (log x))*w/2)

theorem corrected {x : ℝ} (hx : Large x) :
    25*((pseudoprimes x).card:ℝ) < limitLine x (saving (third x)) := by
  have step := (change hx (Nat.le_ceil x)).1
  have n := (fixed_base just_two step).trans_le (enlarge hx)
  have k : ((pseudoprimes x).card:ℝ) ≤ (errs (fermat 2) ⌈x⌉₊).card :=
    Nat.cast_le.mpr (card_le_card (fits x))
  unfold limitLine
  linarith only [k,n]

theorem known {x : ℝ} (hx : Large x) :
    ((pseudoprimes x).card:ℝ) <
      x * exp (-(log x*log (log (log x))) / (2*log (log x))) := by
  obtain ⟨px,lp,up⟩ := triple hx
  have s : third x ≤ saving (third x) :=
    (by linarith : third x ≤ third x+1/2).trans (le_max_left _ _)
  have m : -(log x/log (log x))*saving (third x)/2 ≤
      -(log x*log (log (log x))) / (2*log (log x)) := by
    change _ ≤ -(log x*third x)/(2*log (log x))
    have t : 0 < log (log x) := by linarith
    field_simp
    linarith only [s]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (exp_le_exp.mpr m)
    (show 0 ≤ x by linarith))
  have k := corrected hx
  unfold limitLine at k
  linarith only [k,Nat.cast_nonneg (α:=ℝ) (pseudoprimes x).card]

theorem eventually_large : ∀ᶠ x : ℝ in atTop, Large x := by
  have t : Tendsto third atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_log_atTop)
  filter_upwards [eventually_ge_atTop 3,t.eventually (eventually_ge_atTop 4096)] with x h k
  exact ⟨h,k⟩

/-- C. Pomerance (1981), Theorem 2, with natural logarithms. -/
theorem theorem_two :
    ∀ᶠ x : ℝ in atTop, ((pseudoprimes x).card:ℝ) <
      x * exp (-(log x*log (log (log x)))/(2*log (log x))) :=
  eventually_large.mono fun _ h => known h

#print axioms corrected
#print axioms theorem_two

end
end SingleBase.Pom

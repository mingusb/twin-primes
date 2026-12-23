import TableDigitLift

/-! Error transport for positive sums. These lemmas are uniform in the
number of terms. The depth bound concerns an expanded monomial. -/
namespace PrimeWindows.Gap.A20
open FiniteRows Recompute
noncomputable section
set_option maxHeartbeats 900000

structure Term where
  value : ℝ
  factors : List ℝ
  nonneg : 0 ≤ value
  count : factors.length ≤ 10^8
  small : ∀ d ∈ factors, 1-unitLoss ≤ d

def Term.rounded (t : Term) := t.value * t.factors.prod

theorem trace (xs : List Term) :
    0.9999999555 * (xs.map Term.value).sum ≤ (xs.map Term.rounded).sum := by
  induction xs with
  | nil => simp
  | cons t ts ih =>
    have n : (t.factors.length:ℝ) ≤ 10^8 := by exact_mod_cast t.count
    have d := lower_product t.factors t.small
    unfold unitLoss at d
    have g : 0.9999999555 ≤ t.factors.prod := by linarith only [d,n]
    simp only [List.map_cons,List.sum_cons,Term.rounded,mul_add]
    rw [mul_comm (0.9999999555:ℝ)]
    exact add_le_add (mul_le_mul_of_nonneg_left g t.nonneg) ih

theorem trace_out {xs : List Term} {c : ℝ}
    (recorded : (xs.map Term.rounded).sum ≤ c) :
    (xs.map Term.value).sum ≤ 1.000000045*c := by
  have n : 0 ≤ (xs.map Term.value).sum :=
    List.sum_nonneg fun y h => by
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
      exact t.nonneg
  linarith only [n,trace xs,recorded]

structure Evaluation (a : Printed) where
  center : ℝ
  diff : |center-shown a.center| ≤ unit a.center
  site : List Term
  radial : List Term
  arithmetic : List Term
  first : (site.map Term.rounded).sum ≤ top a.site
  second : (radial.map Term.rounded).sum ≤ top a.radial
  third : (arithmetic.map Term.rounded).sum ≤ top a.arithmetic ∨
      (arithmetic.map Term.rounded).sum ≤ 8*top a.absolute/10^13
  value : ℝ
  eval : value ≤ center + (site.map Term.value).sum + (radial.map Term.value).sum +
    (arithmetic.map Term.value).sum + 1/10^100

theorem eval_bound {a : Printed} (x : Evaluation a) :
    x.value ≤ outwardSum a + 1/10^100 := by
  have k := (abs_le.mp x.diff).2
  have t : (x.arithmetic.map Term.rounded).sum ≤
      max (top a.arithmetic) (8*top a.absolute/10^13) := le_max_iff.mpr x.third
  have c := trace_out x.first
  have d := trace_out x.second
  have e := trace_out t
  have nn (l : List Term) : 0 ≤ (l.map Term.value).sum :=
    List.sum_nonneg fun y h => by
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
      exact t.nonneg
  unfold outwardSum charge
  rw [show top a.center = shown a.center + unit a.center by rfl]
  linarith only [c,d,e,k,x.eval,nn x.site,nn x.radial,nn x.arithmetic]

theorem eval_sum (s : List Printed) (f : ∀ a, a ∈ s → Evaluation a) :
    (s.attach.map fun a => (f a.1 a.2).value).sum ≤
    (s.map outwardSum).sum + s.length / (10^100:ℝ) := by
  have z : (s.attach.map fun a => (f a.1 a.2).value).sum ≤
      (s.attach.map fun a => outwardSum a.1 + 1/(10^100:ℝ)).sum :=
    List.sum_le_sum fun a _ => eval_bound (f a.1 a.2)
  apply z.trans_eq
  have m : (s.attach.map fun a => outwardSum a.1 + 1/(10^100:ℝ)) =
      s.map (fun a => outwardSum a + 1/(10^100:ℝ)) :=
    List.attach_map_val (f := fun a => outwardSum a + 1/(10^100:ℝ))
  rw [m]
  clear m
  clear z f
  induction s with
  | nil => simp
  | cons a s ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [ih]
    ring

theorem from_evaluations (f : ∀ a, a ∈ raw → Evaluation a)
    {j transverse longitudinal : ℝ}
    (x : transverse ≤ (1.53+1.25*(0.001+0.110+0.510))/10^6)
    (y : longitudinal ≤ 1.25*(1.43+0.031+0.000025)/10^6)
    (s : j ≤ (raw.attach.map fun a => (f a.1 a.2).value).sum + transverse + longitudinal) :
    j ≤ ordinary := by
  have b := eval_sum raw f
  rw [match_all.1] at b
  have h := all_rows
  unfold J signed fees tails at h
  rw [totals.2.2.1,totals.2.2.2] at h
  norm_num at h b
  unfold ordinary
  linarith only [x,y,s,h,b]

#print axioms from_evaluations
end
end PrimeWindows.Gap.A20

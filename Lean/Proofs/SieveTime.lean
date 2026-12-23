module
public import SieveCredits

@[expose] public section

namespace Calculator.DoubleSieve
open Finset SieveWindow Real Set MeasureTheory
noncomputable section
set_option maxHeartbeats 800000

def part (a b x y : ℝ) := ∫ t in x..y, 1/(t*(a-b*t))

theorem part_formula {a b x y : ℝ} (pa : 0 < a) (pb : 0 < b)
    (px : 0 < x) (xy : x ≤ y) (py : 0 < a-b*y) :
    part a b x y = log (y*(a-b*x)/(x*(a-b*y)))/a := by
  let f := fun t : ℝ => (log t-log (a-b*t))/a
  have der (t) (ht : t ∈ uIcc x y) : HasDerivAt f (1/(t*(a-b*t))) t := by
    rw [uIcc_of_le xy] at ht
    have p := px.trans_le ht.1
    have q : 0 < a-b*t := by nlinarith [ht.2]
    have h := ((hasDerivAt_id' t).const_mul b).const_sub a
    convert (((hasDerivAt_id' t).log p.ne').sub (h.log q.ne')).div_const a using 1
    have qq : 0 < a - t*b := mul_comm b t ▸ q
    field_simp [q.ne',qq.ne']
    ring
  have ct : ContinuousOn (fun t => 1/(t*(a-b*t))) (uIcc x y) := by
    intro t ht
    rw [uIcc_of_le xy] at ht
    have p := px.trans_le ht.1
    have q : 0 < a-b*t := by nlinarith [ht.2]
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have h := px.trans_le xy
  have q : 0 < a-b*x := by nlinarith
  unfold part
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der ct.intervalIntegrable,
    log_div (by positivity) (by positivity), log_mul h.ne' q.ne',log_mul px.ne' py.ne']
  unfold f
  ring

theorem part_floor {a b x y v : ℚ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x)
    (hxy : x ≤ y) (hy : 0 < a-b*y)
    (h : 1 ≤ y*(a-b*x)/(x*(a-b*y)))
    (num : v*a ≤ l (y*(a-b*x)/(x*(a-b*y)))) :
    (v:ℝ) ≤ part a b x y := by
  have pa : (0:ℝ) < a := by exact_mod_cast ha
  have py : (0:ℝ) < a-b*(y:ℝ) := by exact_mod_cast hy
  have t := ((Rat.cast_le (K:=ℝ)).mpr num).trans (bounds _ h).1
  push_cast at t
  rw [part_formula pa (by exact_mod_cast hb) (by exact_mod_cast hx)
    (by exact_mod_cast hxy) py,le_div_iff₀ pa]
  exact t

def pre := part 0.5 0.5 0.21 0.25 + part 1 2.5 0.25 0.275 +
  part 0.5 0.5 0.21 0.211 + part 0.5 0.5 0.21 0.24589
def post := part 0.5 0.5 0.24589 0.25 + part 1 2.5 0.25 0.264

theorem times : 1.1508353 ≤ pre ∧ 0.1965519 ≤ post := by
  have t0 := part_floor (a:=5/10) (b:=5/10) (x:=21/100) (y:=25/100) (v:=452626250/10^9)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have t1 := part_floor (a:=1) (b:=25/10) (x:=25/100) (y:=275/1000) (v:=277631732/10^9)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have t2 := part_floor (a:=5/10) (b:=5/10) (x:=21/100) (y:=211/1000) (v:=12034454/10^9)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have t3 := part_floor (a:=5/10) (b:=5/10) (x:=21/100) (y:=24589/100000) (v:=408542899/10^9)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have t4 := part_floor (a:=5/10) (b:=5/10) (x:=24589/100000) (y:=25/100) (v:=44083351/10^9)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have t5 := part_floor (a:=1) (b:=25/10) (x:=25/100) (y:=264/1000) (v:=152468593/10^9)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num at t0 t1 t2 t3 t4 t5
  unfold pre post
  constructor <;> linarith only [t0,t1,t2,t3,t4,t5]

#print axioms times
end
end Calculator.DoubleSieve

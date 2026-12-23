module
public import WideMass

@[expose] public section


/-! The original large-prime and order sums require only j ≤ (log N)².
The sharper estimate on the common part of the pseudoprime and the base
permits this size bound throughout. -/
namespace SingleBase.Pom
open Finset Real
noncomputable section
open SieveKit ShiftTransfer SieveFusion

def wideRange (x : ℝ) := exp ((log x/256)^2)

theorem contains_range {x : ℝ} (big : Large x) : bitRange x ≤ wideRange x := by
  have h : 0 < log x := by linarith [(triple big).2.1]
  have h2 : 0 < log (log x) := by linarith [high_second big]
  exact exp_le_exp.mpr (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith [high_second big])) 2)

theorem wide_overlap {A N H : ℕ} {u q : ℝ} (nz : A ≠ 0)
    (size : log A ≤ (exp u/256)^2) (big : 8192 ≤ u)
    (hp : 0 < H) (inv : 1/(H:ℝ) ≤ 2*exp (-(exp u*q))) :
    ((smallPart A N H).card:ℝ) ≤ 2*(N:ℝ)*exp (toll u q) := by
  apply (overlap hp).trans
  have hh : 0 < (H:ℝ) := by exact_mod_cast hp
  have k : 1/√(H:ℝ) ≤ 2*exp (-(exp u*q)/2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow,mul_pow,sq_sqrt hh.le,one_pow,←exp_nat_mul,
      show (↑(2:ℕ):ℝ)*(-(exp u*q)/2) = -(exp u*q) by push_cast; ring]
    linarith only [inv,exp_pos (-(exp u*q))]
  rw [← mul_one_div]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left k (Nat.cast_nonneg N))
    (wide_half_weight nz big size) (by positivity) (by positivity)).trans
  rw [← mul_assoc, mul_comm (N:ℝ) (2:ℝ),mul_assoc (2*(N:ℝ)),← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  unfold toll
  linarith only [mul_nonneg (exp_pos u).le (sq_nonneg q)]

theorem wide_round {N A : ℕ} {u : ℝ} (h : 4096 ≤ u) (eq : (N:ℝ) = exp (exp u))
    (an : (A:ℝ) ≤ wideRange N) :
    ∃ j : ℕ, N ≤ 2^j ∧ A ≤ 2^j ∧ (j:ℝ) ≤ (exp u)^2 := by
  let t := (exp u/256)^2
  have hu : 0 < u := by linarith
  have ty : exp u ≤ t := (width h).trans (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_left (exp_pos u).le (by norm_num) (by linarith)) 2)
  have ht : 1 ≤ t := (one_le_exp_iff.mpr (by linarith)).trans ty
  let j : ℕ := ⌈2*t⌉₊
  have lo : 2*t ≤ j := Nat.le_ceil _
  have hi : (j:ℝ) < 2*t+1 := Nat.ceil_lt_add_one (by linarith)
  have z : exp t ≤ (2:ℝ)^j := by
    rw [← exp_log (by positivity : 0 < (2:ℝ)^j), log_pow]
    exact exp_le_exp.mpr (by nlinarith [log_two_gt_d9])

  have y : (j:ℝ) ≤ (exp u)^2 := by
    rw [show (exp u)^2 = 65536*t by unfold t; ring]
    linarith
  refine ⟨j,?_,?_,y⟩
  · have d : (N:ℝ) ≤ (2:ℝ)^j := by rw [eq]; exact (exp_le_exp.mpr ty).trans z
    exact_mod_cast d
  · rw [wideRange,eq,log_exp] at an
    exact_mod_cast an.trans z

theorem wide_collect {A N : ℕ} (ha : 1 < A) (an : (A:ℝ) ≤ wideRange N) {u q : ℝ}
    (b : Budget u q) (eq : (N:ℝ) = exp (exp u)) :
    ((rejects A N).card:ℝ) ≤ 19 * (exp u)^2 * N * exp (toll u q) := by
  have hy : 1 ≤ exp u := one_le_exp_iff.mpr (by linarith [b.high])
  obtain ⟨j,size,sz,jhi⟩ := wide_round b.high eq an
  have pj : 0 < j := by by_contra! e; rw [Nat.eq_zero_of_le_zero e,pow_zero] at sz; omega
  obtain ⟨H,hp,hN,bd,root,inv⟩ := round_h b eq
  apply (raw ha sz size hp hN).trans
  have high : 8192 ≤ u := by linarith only [b.tiny,add_one_le_exp (1024:ℝ)]
  have f : log A ≤ (exp u/256)^2 := by
    rw [wideRange,eq,log_exp] at an
    exact (log_le_iff_le_exp (by exact_mod_cast (show 0 < A by omega))).mpr an
  have cut := wide_overlap (N:=N) (by omega) f high hp root
  have sq1 := one_le_pow₀ hy (n:=2)
  have z : (2*(j:ℝ)+2) ≤ 7*(exp u)^2 := by linarith only [jhi,sq1]
  have A := mul_le_mul (mul_le_mul_of_nonneg_right z (Nat.cast_nonneg N))
    inv (by positivity) (by positivity)
  have B := mul_le_mul_of_nonneg_left (summed b eq bd ha sz pj jhi) (Nat.cast_nonneg N)
  have C := mul_le_mul_of_nonneg_right sq1
    (show 0 ≤ (N:ℝ)*exp (toll u q) by positivity)
  have D := mul_le_mul_of_nonneg_right (show exp u ≤ (exp u)^2 by nlinarith)
    (show 0 ≤ (N:ℝ)*exp (toll u q) by positivity)
  rw [← mul_one_div]
  linarith only [A,B,C,D,cut]

theorem wide_overhead {u q : ℝ} (b : Budget u q) :
    1000*(exp u)^2 * exp (toll u q) < exp (exp u * (-q/2 + 1/(8*u))) := by
  have h := b.high
  have up : 0 < u := by linarith
  have y : 1000+2*u ≤ exp u/(32*u) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have s := reserve (v:=u) (by linarith)
    have a := pow_le_pow_right₀ (show 1 ≤ u by linarith) (by decide : 2 ≤ 3)
    nlinarith only [s,a,mul_nonneg up.le (sub_nonneg.mpr h),up]
  have d : 2*q^2 ≤ 1/(32*u) := by
    apply (le_div_iff₀ (by positivity)).mpr
    apply le_of_mul_le_mul_left _ up
    linarith only [b.space]
  have e : 1000 < exp 1000 := by linarith only [add_one_le_exp (1000:ℝ)]
  rw [sq (exp u), ← exp_add]
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right e (exp_pos (u+u)))
    (exp_pos (toll u q)))
  rw [← exp_add,←exp_add,exp_le_exp, toll]
  have w := mul_le_mul_of_nonneg_left d (exp_pos u).le
  have r : exp u/(32*u) + exp u/(32*u) + exp u/(16*u) ≤ exp u/(8*u) := by
    field_simp
    linarith only [exp_pos u]
  rw [← mul_div_assoc,mul_one] at w
  rw [mul_add (exp u) (-q/2) (1/(8*u)), mul_one_div]
  linarith only [y,r,w]

theorem wide_savings {A N : ℕ} (ha : 1 < A) (an : (A:ℝ) ≤ wideRange N) {u q : ℝ}
    (b : Budget u q) (eq : (N:ℝ) = exp (exp u)) :
    50*((rejects A N).card:ℝ) < ceiling N (u*q-1/4) := by
  have up : 0 < u := by linarith [b.high]
  have np : 0 < (N:ℝ) := by rw [eq]; exact exp_pos _
  have a := wide_collect ha an b eq
  have high : 50*((rejects A N).card:ℝ) ≤ (N:ℝ)*(1000*(exp u)^2 * exp (toll u q)) := by
    linarith only [a,show 0 ≤ (N:ℝ)*(exp u)^2*exp (toll u q) by positivity]
  apply high.trans_lt
  apply (mul_lt_mul_of_pos_left (wide_overhead b) np).trans_eq
  rw [ceiling,eq, rpow_def_of_pos (exp_pos _),log_exp,log_exp,← exp_add]
  congr 1
  field_simp
  ring

/-- A single choice of z valid on the entire original large-cutoff domain. -/
def strongSaving (v : ℝ) := v + log (v/1024) - 1/4

theorem strong_gain {v : ℝ} (h : 4096 ≤ v) :
    ∃ q, Budget (exp v) q ∧ strongSaving v = exp v*q-1/4 := by
  have p : 0 < v/1024 := by linarith
  have a := log_nonneg (show 1 ≤ v/1024 by linarith)
  refine ⟨(v+log (v/1024))/exp v,?_,by rw [strongSaving,mul_div_cancel₀ _ (exp_pos _).ne']⟩
  apply plan h rfl (by linarith) (by linarith [log_le_sub_one_of_pos p])
  rw [exp_add,exp_log p]
  linarith only [mul_nonneg (exp_pos v).le a]

theorem saving_improved {v : ℝ} (h : 4096 ≤ v) :
    saving v < strongSaving v := by
  have p : 0 < v := by linarith
  have a : 1 < log (v/1024) :=
    (lt_log_iff_exp_lt (by positivity)).mpr (by linarith [exp_one_lt_three])
  have b : log 1024 ≤ 10 := by
    rw [show (1024:ℝ) = 2^(10:ℕ) by norm_num,log_pow]
    push_cast
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [saving,strongSaving,max_lt_iff]
  refine ⟨by linarith,?_⟩
  rw [log_div p.ne' (by norm_num)]
  linarith

theorem wide_uniform_base {A N : ℕ} (ha : 1 < A) (an : (A:ℝ) ≤ wideRange N) (high : Large N) :
    50*((rejects A N).card:ℝ) < ceiling N (strongSaving (third N)) := by
  obtain ⟨a,b,c⟩ := triple high
  obtain ⟨q,k,e⟩ := strong_gain high.2
  rw [e]
  apply wide_savings ha an k
  unfold third
  rw [exp_log (by linarith : 0 < log (log N)),exp_log (by linarith : 0 < log N),
    exp_log (by linarith : 0 < (N:ℝ))]

theorem wide_fixed_base {s : Screen} (test : usesTwo s)
    {N : ℕ} (high : Large N) :
    50*((errs s N).card:ℝ) < ceiling N (strongSaving (third N)) := by
  have enough : (↑(2:ℕ):ℝ) ≤ wideRange N :=
    le_trans (by norm_num : (↑(2:ℕ):ℝ) ≤ 3) (high.1.trans ((le_range high).trans (contains_range high)))
  apply lt_of_le_of_lt _ (wide_uniform_base (by decide : 1 < 2) enough high)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Nat.cast_le.mpr
  apply card_le_card
  apply screens
  intro n big t
  have e := (test n big t).mul_right 2
  simpa only [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n),one_mul] using e

end
end SingleBase.Pom

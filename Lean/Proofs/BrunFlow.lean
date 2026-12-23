module
public import BrunPadGoal

@[expose] public section


namespace PrimeWindows.Brun.Running
open Finset PrimeWindows.checks Real Repair Endpoint
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

/-- f is the true cumulative count minus the table count from the
beginning of the decade. Equality holds even if the block counts differ. -/
def Step (f : ℕ → ℝ) (q : Row) : Prop :=
  f q.start + (centers q.start q.stop).card = f q.stop + q.count

def Tracks (f : ℕ → ℝ) (d : ℝ) (qs : List Row) : Prop :=
  ∀ q ∈ qs, Step f q ∧ |f q.start| ≤ d ∧ |f q.stop| ≤ d

def Margin (a : ℕ) (s : Book) (d : ℝ) : Prop :=
  ∃ f : ℕ → ℝ, f a = 0 ∧ Tracks f d (expand s)

/-- The table may undercount but may not overcount in total across
the entire decade. No such sign is required at internal boundaries. -/
def EndOK (a : ℕ) (s : Book) (d : ℝ) : Prop :=
  ∃ f : ℕ → ℝ, f a = 0 ∧ Tracks f d (expand s) ∧ 0 ≤ f (10*a)

theorem tracks_exact {qs : List Row} (q : Census qs) :
    Tracks (fun _ => 0) 0 qs := by
  intro x h
  simp [Step,q x h]

theorem Tracks.part {f : ℕ → ℝ} {d : ℝ} {s t : List Row} (h : Tracks f d (s++t)) :
    Tracks f d s ∧ Tracks f d t :=
  ⟨fun q m => h q (List.mem_append_left _ m), fun q m => h q (List.mem_append_right _ m)⟩

/-- A center c costs at most twice the residual charge on c-1.
This function decreases even across intervals of different lengths. -/
def residual (p : ℕ) := (1-ramp (log p))/p
def front (a : ℕ) := 2*residual (a-1)
theorem rempos (p : ℕ) : 0 ≤ residual p := by
  refine div_nonneg (sub_nonneg.mpr ?_) (Nat.cast_nonneg _)
  exact (rise (stages _).1 (stages _).2 le_rfl).trans (by norm_num [cubic])

theorem smaller {p q : ℕ} (g : 0 < p) (e : p ≤ q) : residual q ≤ residual p := by
  have a : (0:ℝ) < p := by exact_mod_cast g
  have m := Nat.cast_le (α:=ℝ) |>.mpr e
  have v : ramp (log p) ≤ 1 :=
    (rise (stages _).1 (stages _).2 le_rfl).trans (by norm_num [cubic])
  exact (div_le_div_of_nonneg_right (sub_le_sub_left
    (cutoff_mono (log_le_log a m)) 1) (a.le.trans m)).trans
    (div_le_div_of_nonneg_left (sub_nonneg.mpr v) a m)

theorem front_down {a b : ℕ} (g : 402 ≤ a) (o : a ≤ b) : front b ≤ front a :=
  mul_le_mul_of_nonneg_left (smaller (by omega) (by omega)) (by norm_num)

theorem upper {a b : ℕ} (g : 402 ≤ a) (o : a ≤ b) :
    val b-val a ≤ (centers a b).card * front a := by
  rw [Endpoint.val,Endpoint.val,←add_block o,←step_paid o,show ∀ u v x y : ℝ, u+x-(v+y)-(u-v) = x-y
    by intros;ring,← sum_sub_distrib,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro c m
  have u := interval a b c m
  have z : weight c - paidPair c = residual (c-1) + residual (c+1) := by
    simp only [weight,paidPair,paidAt,residual,sub_div,Nat.cast_sub (by omega : 1 ≤ c),
      Nat.cast_one,Nat.cast_add]
    ring
  rw [z,front,two_mul]
  exact add_le_add (smaller (by omega) (by omega)) (smaller (by omega) (by omega))

theorem raw {a b n : ℕ} (g : 402 ≤ a) (o : a ≤ b) (cap : b ≤ Y) :
    (K:ℝ)*(n*front a)+tightCoupon a b n ≤ (↑(2*10^30*n/(a-1)+1:ℕ):ℝ) := by
  have r := tightCoupon_le g o cap n
  have l : 2*(ramp (log (↑(a-1:ℕ):ℝ))/b) ≤ 2*(ramp (log (↑(a-1:ℕ):ℝ))/(↑(a-1:ℕ):ℝ)) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (cutoff_nonneg _)
      (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (by omega))) (by norm_num)
  have m := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l
    (Nat.cast_nonneg (α:=ℝ) n)) (Nat.cast_nonneg K)
  unfold front residual
  have p := Endpoint.cost (n:=n) g
  unfold ceilingAt at p
  rw [sub_div]
  rw [div_eq_mul_one_div 2] at p
  linarith only [r,m,p]

#print axioms raw
#print axioms upper

end
end PrimeWindows.Brun.Running

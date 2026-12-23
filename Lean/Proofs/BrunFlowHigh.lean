module
public import BrunFlow
public import DirectTarget

@[expose] public section


namespace PrimeWindows.Brun.Running
open Finset PrimeWindows.checks Real Repair Endpoint
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

def Ahead (f : ℕ → ℝ) (d : ℝ) (qs : List Row) : Prop :=
  ∀ q ∈ qs, Step f q ∧ f q.stop ≤ d

def excess (d : ℝ) (f : ℕ → ℝ) (a : ℕ) :=
  (K:ℝ)*(Endpoint.val a + (d-f a) * front a)

variable {d : ℝ} {f : ℕ → ℝ}

theorem bill {a b n : ℕ} (g : 402 ≤ a) (o : a ≤ b) (cap : b ≤ Y)
    (w : Step f ⟨a,b,n⟩) (h : f b ≤ d) :
    excess d f b - excess d f a + tightCoupon a b n ≤ (↑(2*10^30*n/(a-1)+1:ℕ):ℝ) := by
  have k := upper g o
  have r := mul_le_mul_of_nonneg_left (front_down g o) (sub_nonneg.mpr h)
  have t : Endpoint.val b + (d-f b)*front b - (Endpoint.val a + (d-f a)*front a) ≤ n*front a := by
    simp only [Step] at w
    linarith only [k,r,congrArg (fun z : ℝ => z*front a) w]
  unfold excess
  rw [←mul_sub]
  exact (add_le_add_left (mul_le_mul_of_nonneg_left t (Nat.cast_nonneg _)) _).trans (raw g o cap)

theorem line (w a : ℕ) (ns : List ℕ) (big : 402 ≤ a) (cut : a+w*ns.length ≤ Y)
    (k : Ahead f d (runRows w a ns)) :
    excess d f (a+w*ns.length)-excess d f a+(directRows w a ns).2 ≤ (↑(directRows w a ns).1:ℝ) := by
  induction ns generalizing a with
  | nil => simp [directRows]
  | cons n t ih =>
    rw [List.length_cons,Nat.mul_succ,←Nat.add_assoc,add_right_comm] at cut ⊢
    have r := ih (a+w) (by omega) cut (fun q m => k q (List.mem_cons_of_mem _ m))
    have v := k ⟨a,a+w,n⟩ (List.mem_cons_self ..)
    have h := bill big (Nat.le_add_right a w) ((Nat.le_add_right _ _).trans cut) v.1 v.2
    simp only [directRows,Nat.cast_add] at h ⊢
    linarith only [h,r]

theorem invoice {u v a b l h : ℕ} {s : Book} (e : Checked u v s a b l h)
    (cut : b ≤ Y) (k : Ahead f d (expand s)) :
    excess d f b-excess d f a+(direct s).2 ≤ (↑(direct s).1:ℝ) := by
  induction e with
  | run _ big => exact line _ _ _ big cut k
  | join left right ih it =>
    have r := ih ((span right).trans cut) (fun q m => k q (List.mem_append_left _ m))
    have z := it cut (fun q m => k q (List.mem_append_right _ m))
    simp only [direct,Nat.cast_add] at r z ⊢
    linarith only [r,z]

theorem final_offset {u v a b l h : ℕ} {s : Book} (e : Checked u v s a b l h)
    (start : f a ≤ d) (k : Ahead f d (expand s)) : f b ≤ d := by
  induction e with
  | @run a w l h ns _ _ =>
    clear * - start k
    induction ns generalizing a with
    | nil => simpa using start
    | cons n t ih =>
      rw [List.length_cons,Nat.mul_succ,←Nat.add_assoc,add_right_comm]
      exact ih (a:=a+w) (k _ (List.mem_cons_self ..)).2 (fun q m => k q (List.mem_cons_of_mem _ m))
  | join left right ih it =>
    exact it (ih start (fun q m => k q (List.mem_append_left _ m)))
        (fun q m => k q (List.mem_append_right _ m))

theorem upper_balance {u v a b l h : ℕ} {s : Book} (e : Checked u v s a b l h)
    (cut : b ≤ Y) (start : f a = 0) (p : 0 ≤ d) (k : Ahead f d (expand s)) :
    K*(Endpoint.val b-Endpoint.val a)+(direct s).2 ≤
       (↑(direct s).1:ℝ)+ d*((K:ℝ)*ceilingAt a) := by
  have r := invoice e cut k
  have z := final_offset e (start.le.trans p) k
  have last := mul_nonneg (sub_nonneg.mpr z) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (rempos (b-1)))
  have fst : front a ≤ ceilingAt a := by
    unfold front residual ceilingAt
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [cutoff_nonneg (log (↑(a-1:ℕ):ℝ))])
      (Nat.cast_nonneg _)
  change 0 ≤ _ * front b at last
  unfold excess at r
  rw [start] at r
  linarith only [r,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left fst p)
    (Nat.cast_nonneg (α:=ℝ) K),mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) last]
#print axioms upper_balance

end
end PrimeWindows.Brun.Running

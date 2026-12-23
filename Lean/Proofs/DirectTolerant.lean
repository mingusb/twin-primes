module
public import DirectBound

@[expose] public section


namespace PrimeWindows.Brun.Endpoint
open Finset PrimeWindows.checks Real
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

/- All errors are total numbers of missing pairs, before cancellation
with overestimates in other blocks. -/
def missed (q : Row) := (centers q.start q.stop).card - q.count
def missedIn (xs : List Row) := (xs.map missed).sum
def unit : ℕ := 20000000000001

theorem exact {xs : List Row} (h : Census xs) : missedIn xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x t ih =>
    rw [missedIn,List.map_cons,List.sum_cons,missed,h x (List.mem_cons_self ..),Nat.sub_self,zero_add]
    exact ih (fun y m => h y (List.mem_cons_of_mem _ m))

theorem span_cost {a b : ℕ} (big : 10^17 ≤ a) :
    (K:ℝ)*(ceilingAt a - floorAt a b) ≤ unit := by
  have p : 0 ≤ floorAt a b := mul_nonneg (by norm_num)
    (div_nonneg (cutoff_nonneg _) (Nat.cast_nonneg _))
  have h := mul_le_mul_of_nonneg_left (sub_le_self (ceilingAt a) p) (Nat.cast_nonneg (α:=ℝ) K)
  refine h.trans ?_
  have g : (99999999999999999:ℝ) ≤ (↑(a-1:ℕ):ℝ) := by
    exact_mod_cast (show 99999999999999999 ≤ a-1 by omega)
  have d := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (by norm_num) g
  exact (mul_le_mul_of_nonneg_left d (Nat.cast_nonneg K)).trans (by norm_num [K,unit])

theorem robust {a b n : ℕ} (big : 10^17 ≤ a) (ab : a ≤ b) (endp : b ≤ Y) :
    (K:ℝ)*(val b-val a)+tightCoupon a b n ≤ (↑(2*10^30*n/(a-1)+1:ℕ):ℝ) +
       unit*(missed ⟨a,b,n⟩:ℝ) := by
  have lo : 402 ≤ a := by omega
  let w := missed ⟨a,b,n⟩
  have r := cap (n:=n+w) lo ab (by unfold w missed; simp; omega)
  have h := mul_le_mul_of_nonneg_left r (Nat.cast_nonneg K)
  have z := tightCoupon_le lo ab endp n
  have q := mul_le_mul_of_nonneg_right (span_cost (b:=b) big) (Nat.cast_nonneg (α:=ℝ) w)
  rw [Nat.cast_add] at h
  unfold floorAt at h q
  change _ ≤ _ + unit*(w:ℝ)
  linarith only [h,z,cost (n:=n) lo,q]

theorem runs (w a : ℕ) (ns : List ℕ) (big : 10^17 ≤ a) (cut : a+w*ns.length ≤ Y) :
    (K:ℝ)*(val (a+w*ns.length)-val a)+(directRows w a ns).2 ≤
      (↑(directRows w a ns).1:ℝ) + unit*(missedIn (runRows w a ns):ℝ) := by
  induction ns generalizing a with
  | nil => simp [directRows,runRows,missedIn]
  | cons n t ih =>
    rw [List.length_cons,Nat.mul_succ,←Nat.add_assoc,add_right_comm] at cut ⊢
    have r := ih (a+w) (by omega) cut
    have h := robust (n:=n) big (Nat.le_add_right a w) ((Nat.le_add_right _ _).trans cut)
    have q : missedIn (runRows w a (n::t)) = missed ⟨a,a+w,n⟩ + missedIn (runRows w (a+w) t) := rfl
    rw [q,directRows]
    simp only [Nat.cast_add] at h ⊢
    linarith only [h,r]

theorem direct_estimate {u v a b l h : ℕ} {s : Book} (e : Checked u v s a b l h)
    (big : 10^17 ≤ a) (cut : b ≤ Y) :
    (K:ℝ)*(val b-val a)+(direct s).2 ≤
      (↑(direct s).1:ℝ)+unit*(missedIn (expand s):ℝ) := by
  induction e with
  | run _ _ => exact runs _ _ _ big cut
  | @join s t a b c l h x y left right ih it =>
    have r := ih big ((span right).trans cut)
    have k := it (big.trans (span left)) cut
    simp only [direct,expand,missedIn,List.map_append,List.sum_append,Nat.cast_add] at r k ⊢
    linarith only [r,k]

#print axioms direct_estimate

end
end PrimeWindows.Brun.Endpoint

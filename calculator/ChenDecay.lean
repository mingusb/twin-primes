import ChenProducts
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Certify the lower approximation to a drop in the normalized upper
linear sieve function. We use its elementary formula through 3, its
differential equation up to 7/2 and monotonicity beyond. -/
namespace Calculator.ChenBridge.Decay
open Set Products
noncomputable section

structure Law (F : ℝ → ℝ) : Prop where
  decreasing : AntitoneOn F (Ici 1)
  first : ∀ x ∈ Icc (1:ℝ) 3, F x = 2/x
  continuous : ContinuousOn F (Icc (3:ℝ) (7/2))
  next : ∀ x ∈ Ioo (3:ℝ) (7/2),
    HasDerivAt F ((2*Real.log (x-2)/(x-1)-F x)/x) x

variable {F : ℝ → ℝ}

/-- The equation gives the auxiliary bound previously needed by both
slope estimates. -/
theorem low (rule : Law F) {x : ℝ} (hx : x ∈ Icc (3:ℝ) (7/2)) : 2/x ≤ F x := by
  let g (s : ℝ) := s * F s
  have hg : ContinuousOn g (Icc 3 (7/2)) := continuousOn_id.mul rule.continuous
  have diff {s : ℝ} (h : s ∈ Ioo (3:ℝ) (7/2)) :
      HasDerivAt g (2*Real.log (s-2)/(s-1)) s := by
    have p : 0 < s := by linarith [h.1]
    have m := (hasDerivAt_id' s).mul (rule.next s h)
    have a : 1 * F s + s * ((2 * Real.log (s-2)/(s-1)-F s)/s) =
        2*Real.log (s-2)/(s-1) := by rw [mul_div_cancel₀ _ p.ne',one_mul]; ring
    rw [a] at m
    exact m
  have inc : MonotoneOn g (Icc 3 (7/2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hg
    · rw [interior_Icc]
      exact fun s h => (diff h).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s h
      rw [(diff h).deriv]
      exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [h.1])))
        (by linarith [h.1])
  have b := inc (show (3:ℝ) ∈ Icc (3:ℝ) (7/2) by norm_num) hx hx.1
  dsimp [g] at b
  rw [rule.first 3 (by norm_num)] at b
  rw [div_le_iff₀ (by linarith [hx.1] : 0 < x)]
  linarith only [b]

theorem step {p q c : ℝ} (rule : Law F)
    (lo : 3 ≤ p) (hi : q ≤ 7/2) (pq : p ≤ q)
    (bound : ∀ t ∈ Ioo p q, c ≤ (F t - 2*Real.log (t-2)/(t-1))/t) :
    c*(q-p) ≤ F p - F q := by
  rcases eq_or_lt_of_le pq with rfl|lt
  · simp
  have sub : Ioo p q ⊆ Ioo (3:ℝ) (7/2) := Ioo_subset_Ioo lo hi
  have d : DifferentiableOn ℝ F (Ioo p q) := fun t h =>
    (rule.next _ (sub h)).differentiableAt.differentiableWithinAt
  obtain ⟨t,ht,val⟩ := exists_deriv_eq_slope F lt
      (rule.continuous.mono (Icc_subset_Icc lo hi)) d
  rw [(rule.next t (sub ht)).deriv,←neg_sub,neg_div] at val
  have b : c ≤ -((F q-F p)/(q-p)) := by rw [←val,neg_neg]; exact bound t ht
  rw [←neg_div,le_div_iff₀ (sub_pos.mpr lt)] at b
  linarith only [b]

theorem early {p q : ℝ} (rule : Law F) (lo : 1 ≤ p) (hi : q ≤ 3) (pq : p ≤ q) :
    (q-p)/8 ≤ F p-F q := by
  have hp : 0 < p := by linarith
  have hq : 0 < q := by linarith
  rw [rule.first p ⟨lo,pq.trans hi⟩,rule.first q ⟨lo.trans pq,hi⟩]
  have h : p*q ≤ 3*3 := mul_le_mul (pq.trans hi) hi hq.le (by norm_num)
  rw [show 2/p-2/q = (q-p)*(2/(p*q)) by field_simp,div_eq_mul_one_div (q-p)]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr pq)
  apply (le_div_iff₀ (mul_pos hp hq)).mpr
  linarith only [h]

theorem middle {p q : ℝ} (rule : Law F) (lo : 1 ≤ p) (hi : q ≤ 13/4) (pq : p ≤ q) :
    (q-p)/8 ≤ F p - F q := by
  rcases le_total q 3 with m|m
  · exact early rule lo m pq
  let r := max p 3
  have r3 : 3 ≤ r := le_max_right _ _
  have rq : r ≤ q := max_le pq m
  have pr : (r-p)/8 ≤ F p-F r := by
    rcases le_total p 3 with k|k
    · simpa [r,max_eq_right k] using early rule lo (le_refl 3) k
    · simp [r,max_eq_left k]
  have s := step (c:=1/8) rule r3 (by linarith : q ≤ 7/2) rq (by
    intro t ht
    have l := r3.trans_lt ht.1
    have h := ht.2.le.trans hi
    exact first_drop l h (low rule ⟨l.le,by linarith⟩))
  linarith only [pr,s]

theorem late {p q : ℝ} (rule : Law F) (lo : 1 ≤ p) (hi : q ≤ 7/2) (pq : p ≤ q) :
    (q-p)/16 ≤ F p - F q := by
  rcases le_total q (13/4) with m|m
  · linarith only [middle rule lo m pq,pq]
  let r := max p (13/4)
  have r3 : 13/4 ≤ r := le_max_right _ _
  have rq : r ≤ q := max_le pq m
  have pr : (r-p)/16 ≤ F p-F r := by
    rcases le_total p (13/4) with k|k
    · rw [show r=13/4 from max_eq_right k]
      linarith only [middle rule lo (le_refl (13/4)) k,k]
    · simp [r,max_eq_left k]
  have s := step (c:=1/16) rule (by linarith : 3 ≤ r) hi rq (by
    intro t ht
    have l := r3.trans_lt ht.1
    have h := ht.2.le.trans hi
    exact second_drop l h (low rule ⟨by linarith,h⟩))
  linarith only [pr,s]

/-- Clamp a breakpoint to the segment from s to s+h. -/
def stop (s h a : ℝ) := max s (min (s+h) a)

def gain (s h : ℝ) :=
  2 * max (min (s+h) 3 - s) 0 / (min (s+h) 3 * s) +
  max (min (s+h) (13/4) - max s 3) 0 / 8 +
  max (min (s+h) (7/2) - max s (13/4)) 0 / 16

theorem between {s h a b : ℝ} (ab : a ≤ b) :
    stop s h b - stop s h a = max (min (s+h) b - max s a) 0 := by
  unfold stop
  rcases le_total (s+h) a with z|z
  · rw [min_eq_left z,min_eq_left (z.trans ab)]
    rw [sub_self,max_eq_right (by linarith [le_max_right s a] : s+h-max s a ≤ 0)]
  rw [min_eq_right z]
  rcases le_total a s with m|m
  · rw [max_eq_left m]
    rcases le_total (min (s+h) b) s with l|l
    · rw [max_eq_left l,sub_self,max_eq_right (sub_nonpos.mpr l)]
    · rw [max_eq_right l,max_eq_left (sub_nonneg.mpr l)]
  · have j := le_min z ab
    rw [max_eq_right m,max_eq_right (m.trans j),max_eq_left (sub_nonneg.mpr j)]

theorem shiftEarly {x s h : ℝ} (rule : Law F)
    (x1 : 1 ≤ x) (xs : x ≤ s) :
    2 * max (min (s+h) 3 - s) 0 / (min (s+h) 3 * s)
      ≤ F x - F (x + (stop s h 3 - s)) := by
  let r := min (s+h) 3
  change 2 * max (r-s) 0 / (r*s) ≤ F x - F (x+(max s r-s))
  rcases le_total r s with small|large
  · simp [max_eq_left small,max_eq_right (sub_nonpos.mpr small)]
  have rx : r ≤ 3 := min_le_right _ _
  have hx : 1 ≤ x+(r-s) := by linarith
  have px : 0 < x := by linarith
  have pr : 0 < r := by linarith
  have ps : 0 < s := by linarith
  have pe : 0 < x+(r-s) := by linarith
  rw [max_eq_right large,max_eq_left (sub_nonneg.mpr large),
    rule.first _ ⟨x1,by linarith⟩,rule.first _ ⟨hx,by linarith⟩]
  have c : (x+(r-s))*x ≤ r*s := mul_le_mul (by linarith) xs px.le pr.le
  exact (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (sub_nonneg.mpr large))
    (mul_pos pe px) c).trans_eq (by field_simp;ring)

theorem piece {s h a b x : ℝ} (xs : x ≤ s) (x1 : 1 ≤ x)
    (ab : a ≤ b) {r : ℝ}
    (ineq : ∀ u v : ℝ, 1 ≤ u → v ≤ b → u ≤ v → (v-u)/r ≤ F u-F v) :
    max (min (s+h) b - max s a) 0 / r ≤
    F (x + (stop s h a-s)) - F (x + (stop s h b-s)) := by
  rw [← between ab]
  have l : s ≤ stop s h a := le_max_left _ _
  have m : stop s h a ≤ stop s h b :=
    max_le_max le_rfl (min_le_min le_rfl ab)
  rcases le_total s b with k|k
  · have t : stop s h b ≤ b := max_le k (min_le_right _ _)
    rw [show stop s h b - stop s h a = (x+(stop s h b-s))-(x+(stop s h a-s)) by ring]
    apply ineq <;> linarith
  · have z : stop s h b = s := max_eq_left ((min_le_right _ _).trans k)
    have y := l.antisymm (m.trans z.le)
    simp [z,←y]

/-- The rounded starting point may be later than the true starting point,
and the rounded increment may be shorter than the true increment. -/
theorem lower_gain {x s h d : ℝ} (rule : Law F)
    (x1 : 1 ≤ x) (xs : x ≤ s) (h0 : 0 ≤ h) (hd : h ≤ d) :
    gain s h ≤ F x - F (x+d) := by
  have a := shiftEarly (h:=h) rule x1 xs
  have b := piece (h:=h) xs x1 (by norm_num : (3:ℝ) ≤ 13/4)
    (fun _ _ l t p => middle rule l t p)
  have c := piece (h:=h) xs x1 (by norm_num : (13:ℝ)/4 ≤ 7/2)
    (fun _ _ l t p => late rule l t p)
  have l : s ≤ stop s h (7/2) := le_max_left _ _
  have u : stop s h (7/2) ≤ s+h := max_le (by linarith) (min_le_left _ _)
  have m : F (x+d) ≤ F (x+(stop s h (7/2)-s)) :=
    rule.decreasing (by simp only [mem_Ici]; linarith) (by simp only [mem_Ici]; linarith)
      (by linarith)
  unfold gain
  linarith only [a,b,c,m]

#print axioms lower_gain

end
end Calculator.ChenBridge.Decay

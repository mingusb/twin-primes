import RampPrimes

/-! A price per packet accounts for both members of every counted pair, always rounding down the amount subtracted from the finite sum. -/
namespace PrimeWindows.Brun
open Finset

open checks Real
noncomputable section

theorem rounded_credit {s d b : ℕ} (large : 0 < b) (pos : 0 < d)
    (sm : s ≤ d) (n : ℕ) :
    (((2*K*n*s^2*(3*d-2*s)/(b*d^3)):ℕ):ℝ) ≤
     K*((n:ℝ)*(2*(cubic ((s:ℝ)/d)/b))) := by
  have d0 : (0:ℝ) < d := by positivity
  have b0 : (0:ℝ) < b := by positivity
  have pos' : 0 < (b:ℝ)*d^3 := by positivity
  let m := 2*K*n*s^2*(3*d-2*s)
  have k : ((m/(b*d^3) : ℕ):ℝ)*((b:ℝ)*d^3) ≤ (m:ℝ) := by
    exact_mod_cast Nat.div_mul_le_self _ _
  apply le_of_mul_le_mul_right _ pos'
  refine k.trans ?_
  unfold m cubic
  rw [Nat.cast_mul, Nat.cast_sub (by omega)]
  push_cast
  field_simp
  ring_nf
  linarith

theorem coupon_le {a b : ℕ} (_ha : 402 ≤ a) (hab : a ≤ b) (hb : b ≤ Y) (n : ℕ) :
    (coupon a b n : ℝ) ≤ K*((n:ℝ)*(2*(ramp (log (↑(a-1:ℕ):ℝ)) / b))) := by
  unfold coupon
  split
  · have := cutoff_nonneg (log (↑(a-1:ℕ):ℝ))
    rw [Nat.cast_zero]
    positivity
  obtain ⟨d,s,r⟩ := fraction_bound (p:=a-1) (by omega) (by omega)
  apply (rounded_credit (b:=b) (by omega) d s n).trans
  gcongr

theorem range_count {a b c : ℕ} (h : a ≤ b) (h' : b ≤ c) :
    (centers a c).card = (centers a b).card + (centers b c).card := by
  have e : centers a c = centers a b ∪ centers b c := by
    ext i
    simp only [centers,mem_filter,mem_Ico,mem_union]
    constructor
    · rintro ⟨⟨ha,hc⟩,t⟩
      rcases lt_or_ge i b with l|l
      · exact .inl ⟨⟨ha,l⟩,t⟩
      · exact .inr ⟨⟨l,hc⟩,t⟩
    · rintro (⟨⟨ha,hb⟩,t⟩|⟨⟨hb,hc⟩,t⟩)
      · exact ⟨⟨ha,hb.trans_le h'⟩,t⟩
      · exact ⟨⟨h.trans hb,hc⟩,t⟩
  rw [e,card_union_of_disjoint]
  exact disjoint_left.mpr fun x hx hy =>
    (not_lt_of_ge (interval b c x hy).1) (interval a b x hx).2

theorem census_sum (a w : ℕ) (ns : List ℕ) (h : Census (runRows w a ns)) :
    (centers a (a+w*ns.length)).card = ns.sum := by
  induction ns generalizing a with
  | nil => simp [centers]
  | cons n ns ih =>
    have t : n = (centers a (a+w)).card := h ⟨a,a+w,n⟩ (by simp [runRows])
    have e := ih (a+w) (fun q hq => h q (by simp [runRows,hq]))
    rw [List.length_cons,Nat.mul_succ,←Nat.add_assoc,add_right_comm,
      range_count (b:=a+w) (by omega) (by omega),e,←t,List.sum_cons]

#print axioms census_sum
end

end PrimeWindows.Brun

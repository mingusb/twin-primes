module
public import BrunChord

@[expose] public section


/-! Round the chord price up once per block. The lower and upper prices
work from the same proof of the mean constraints. -/
namespace PrimeWindows.Brun
open Finset

noncomputable section
theorem ceiling_nat (x : ℕ) {d : ℕ} (hd : 0 < d) :
    (x:ℝ)/d ≤ (↑((x+(d-1))/d:ℕ):ℝ) := by
  have e := Nat.mod_add_div (x+(d-1)) d
  have m := Nat.mod_lt (x+(d-1)) hd
  have k : x ≤ ((x+(d-1))/d)*d := by rw [mul_comm]; omega
  exact (div_le_iff₀ (by exact_mod_cast hd)).mpr (by exact_mod_cast k)

theorem ceil_price {a b : ℕ} (ha : 1 < a) (hb : a ≤ b) (t n z : ℕ) :
    K*((n:ℝ)*chord a b t + tilt a b t*(n*(far a b z t:ℝ))) ≤
      (overcharge t a b n z:ℝ) := by
  let r := far a b z t
  let d := divisor a b
  have dp : 0 < d := positive_divisor ha hb
  have p : 0 < (d:ℝ) := by exact_mod_cast dp
  have e : (a:ℝ) + b - 1 - r ≤ ↑(a+b-1-r:ℕ) := by
    have h : a+b ≤ a+b-1-r+r+1 := by omega
    have h' : (a:ℝ)+b ≤ ↑(a+b-1-r:ℕ)+r+1 := by exact_mod_cast h
    linarith only [h']
  apply le_trans _ (ceiling_nat (2*K*n*((a+b-1-r)*t^2 + r*d)) dp)
  unfold chord tilt
  rw [←cast_divisor ha hb]
  push_cast
  change (K:ℝ)*((n:ℝ)*(2*(a+b-1)*(t:ℝ)^2/d) + (2-2*(t:ℝ)^2/d)*(n*(r:ℝ))) ≤ _
  apply (le_div_iff₀ p).mpr
  have y := mul_le_mul_of_nonneg_right e
    (by positivity : 0 ≤ 2*(K:ℝ)*n*(t:ℝ)^2)
  field_simp
  linarith only [y]

theorem row_upper {q : Row} (h : Accurate q) (t : ℕ) (ks : List ℕ) :
    (K:ℝ)*((t:ℝ)^2 * (partialSum q.stop-partialSum q.start) + q.moment) ≤
      (q.upper ks t:ℝ) := by
  obtain ⟨lo,hi,k⟩ := h
  have p : 1 < q.start := by omega
  let s := centers q.start q.stop
  have one (x : ℕ) (hx : x ∈ s) :
      (t:ℝ)^2 * weight x + 2*x ≤ chord q.start q.stop t + tilt q.start q.stop t*x := by
    obtain ⟨l,r⟩ := interval _ _ x hx
    exact above (by exact_mod_cast p) (by exact_mod_cast l) (by exact_mod_cast r.le) _
  have tot := sum_le_sum one
  simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at tot
  have up := far_bills (t:=t) p hi (location (b:=q.stop) ks lo)
  rw [Nat.cast_sum] at up
  rw [Row.upper,k,←add_block hi,add_sub_cancel_left,Row.moment,Nat.cast_mul,Nat.cast_ofNat,
    Nat.cast_sum]
  exact (mul_le_mul_of_nonneg_left (tot.trans (add_le_add_right up _))
    (Nat.cast_nonneg K)).trans (ceil_price p hi _ _ _)

#print axioms row_upper
end

end PrimeWindows.Brun

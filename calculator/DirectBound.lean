import DirectKernel
import FineCover

namespace PrimeWindows.Brun.Endpoint
open Finset PrimeWindows.checks Real
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

def val (a : ℕ) : ℝ := partialSum a - paidSum a
def ceilingAt (a : ℕ) := 2 / (↑(a-1:ℕ):ℝ)
def floorAt (a b : ℕ) := 2*(ramp (log (↑(a-1:ℕ):ℝ))/b)

theorem ordered {a b : ℕ} (big : 402 ≤ a) (ab : a ≤ b) :
    floorAt a b ≤ ceilingAt a := by
  have r : ramp (log (↑(a-1:ℕ):ℝ)) ≤ 1 := by
    unfold ramp
    exact (rise (stages _).1 (stages _).2 le_rfl).trans (by norm_num [cubic])
  have p : (0:ℝ) < (↑(a-1:ℕ):ℝ) := by exact_mod_cast (show 0 < a-1 by omega)
  have t : (↑(a-1:ℕ):ℝ) ≤ b := Nat.cast_le.mpr (by omega)
  have j := (div_le_div_of_nonneg_right r (p.le.trans t)).trans
    (div_le_div_of_nonneg_left zero_le_one p t)
  exact (mul_le_mul_of_nonneg_left j (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by
    unfold ceilingAt; ring)

theorem weight_le {a b : ℕ} (big : 402 ≤ a) (ab : a ≤ b) :
    partialSum b - partialSum a ≤ (centers a b).card * ceilingAt a := by
  rw [←add_block ab,add_sub_cancel_left,←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro c h
  have p : (1:ℝ) < a := by exact_mod_cast (show 1 < a by omega)
  have j : (a:ℝ) ≤ c := Nat.cast_le.mpr (mem_Ico.mp (mem_filter.mp h).1).1
  have t := div_le_div_of_nonneg_left zero_le_one (by linarith : 0 < (a:ℝ)-1)
    (sub_le_sub_right j 1)
  have z := div_le_div_of_nonneg_left zero_le_one (by linarith : 0 < (a:ℝ)-1)
    (by linarith : (a:ℝ)-1 ≤ (c:ℝ)+1)
  unfold weight ceilingAt
  rw [Nat.cast_sub (by omega : 1 ≤ a),Nat.cast_one]
  exact (add_le_add t z).trans_eq (by ring)

theorem cap {a b n : ℕ} (big : 402 ≤ a) (ab : a ≤ b)
    (count : (centers a b).card ≤ n) :
    val b - val a ≤ (n:ℝ)*(ceilingAt a - floorAt a b) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count)
    (sub_nonneg.mpr (ordered big ab)))
  rw [mul_sub]
  unfold val floorAt
  linarith only [weight_le big ab,pack big ab]

theorem cost {a n : ℕ} (big : 402 ≤ a) :
    (K:ℝ)*(n*ceilingAt a) ≤ ((↑(2*10^30*n/(a-1)+1:ℕ)):ℝ) := by
  have p : 0 < a-1 := by omega
  have h : 2*10^30*n < (2*10^30*n/(a-1)+1)*(a-1) :=
    (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self _)
  have t := Nat.cast_lt (α:=ℝ) |>.mpr h
  rw [Nat.cast_mul] at t
  simp only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_mul] at t
  unfold ceilingAt K
  rw [←mul_div_assoc,←mul_div_assoc]
  apply (div_le_iff₀ (Nat.cast_pos.mpr p : (0:ℝ) < _)).mpr
  push_cast [show 1 ≤ a by omega] at t ⊢
  linarith only [t]

theorem price_bound {a b n : ℕ} (big : 402 ≤ a) (ab : a ≤ b)
    (endp : b ≤ Y) (count : (centers a b).card ≤ n) :
    (K:ℝ)*(val b-val a) + tightCoupon a b n ≤ (↑(2*10^30*n/(a-1)+1:ℕ):ℝ) := by
  have h := mul_le_mul_of_nonneg_left (cap big ab count) (Nat.cast_nonneg K)
  have z := tightCoupon_le big ab endp n
  unfold floorAt at h
  linarith only [h,z,cost (n:=n) big]
#print axioms price_bound

end
end PrimeWindows.Brun.Endpoint

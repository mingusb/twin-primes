module
public import WheelUnion
public import WheelBill

@[expose] public section


namespace PrimeWindows.Brun.Pole.Gu
open Real Set MeasureTheory Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600

namespace Wheel

open PrimeWindows.Brun.Pole.Product
def P (m : ℕ) := ∏ p ∈ take m, surcharge p
theorem P0 (n : ℕ) : 0 < P n := by
  refine prod_pos fun p h => ?_
  have f := cp (okt _ p h)
  unfold surcharge
  positivity

theorem PS {n : ℕ} (h : good n) : P (n+1) = P n * surcharge n := by
  have w : n ∉ take n := fun a => (lt_irrefl n) (mem_range.mp (mem_filter.mp a).1)
  have e : take (n+1) = insert n (take n) := by
    unfold take
    rw [range_add_one,filter_insert,ite_eq_left (show 7 < n ∧ n.Prime from h)]
  unfold P
  rw [e,prod_insert w,mul_comm]

theorem PS' {n : ℕ} (h : ¬good n) : P (n+1) = P n := by
  have e : take (n+1) = take n := by
    unfold take
    rw [range_add_one,filter_insert,ite_eq_right (show ¬(7 < n ∧ n.Prime) from h)]
  unfold P
  rw [e]

theorem mulUp {p : ℕ} (h : good p) (z : ℕ) :
    (z:ℝ)*surcharge p ≤ (stepUp z p:ℝ) := by
  have low : 7 < p := h.1
  have pass : passes p := (h.2.coprime_factorial_of_lt (show min 1500 (p-1) < p by omega))
  let k := p.sqrt+1
  have pk : 0 < k := Nat.succ_pos _
  have pp : 0 < p := h.2.pos
  have pq : 0 < p-2 := by omega
  have r7 : 7 < (p:ℝ) := by exact_mod_cast low
  have rr : 0 < (p:ℝ)-2 := by linarith
  have k0 : 0 < (k:ℝ) := by positivity
  have sk : 2*(k:ℝ)*(√p+1) ≤ (p:ℝ) + k*k + 2*k := by
    nlinarith [sq_nonneg ((k:ℝ)-√p),Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) p)]
  have rd := Nat.lt_mul_div_succ (z*(p+k*k+2*k))
    (by positivity : 0 < k*p*(p-2))
  have cost := Nat.cast_lt (α:=ℝ) |>.mpr rd
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,
    Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 2 ≤ p),Nat.cast_ofNat,Nat.cast_mul] at cost
  unfold stepUp
  rw [ite_eq_left pass,Nat.cast_add]
  change _ ≤ (z:ℝ) + ((z*(p+k*k+2*k)/(k*p*(p-2))+1:ℕ) : ℝ)
  rw [surcharge,mul_add,mul_one]
  gcongr
  refine le_trans ?_ ((div_le_iff₀' (show 0 < (k:ℝ)*p*(p-2) by positivity)).mpr cost.le)
  unfold c
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left sk (Nat.cast_nonneg (α:=ℝ) z)]

theorem step_cert {p a : ℕ} (j : 8 ≤ p) (u : p < 2250000)
    (b : 10^15*P p ≤ a) :
    10^15*P (p+1) ≤ (stepUp a p:ℝ) := by
  by_cases g : good p
  · rw [PS g,← mul_assoc]
    have h := cp g
    exact (mul_le_mul_of_nonneg_right b (by unfold surcharge; positivity)).trans (mulUp g a)
  have np : ¬passes p := fun v => g ⟨j,Product.prime v j u⟩
  rw [PS' g,stepUp,ite_eq_right np]
  exact b

theorem block_cert {q a t : ℕ} (j : 8 ≤ q) (u : q+t ≤ 2250000)
    (b : 10^15*P q ≤ a) :
    10^15*P (q+t) ≤ (scan q a t:ℝ) := by
  induction t with
  | zero => exact b
  | succ k ih =>
    rw [scan,← Nat.add_assoc]
    exact step_cert (by omega) (by omega) (ih (by omega))

theorem bill_cert (n : ℕ) (b : n ≤ 32) :
    10^15*P (8+5000*n) ≤ (bill n:ℝ) := by
  induction n with
  | zero =>
    have e : take 8 = ∅ := by decide
    norm_num [bill,P,e]
  | succ k ih =>
    rw [bill,Nat.mul_succ,← Nat.add_assoc]
    exact block_cert (by omega) (by omega) (ih (by omega))

theorem first_part : P 160008 ≤ 1.5181 := by
  have b := bill_cert 32 le_rfl
  rw [part32,Nat.cast_ofNat] at b
  change 10^15*P 160008 ≤ 1518094581769543 at b
  linarith


end Wheel

end
end PrimeWindows.Brun.Pole.Gu

import TwinBill

namespace GapTwo.Bill
open Strip Strip.Survivor Strip.Survivor.Ordinary Finset Filter Real Classical Tail
noncomputable section

theorem divisors_bound {X d : ℕ} (p : 2 ≤ X) (h : 0 < d) :
    classSize X d ≤ 3 * X / d.totient := by
  let H := (primes X).filter (fun t => d ∣ t+2)
  have c : H.image (fun t => t+2) ⊆ (Icc 1 (2*X+2)).filter (fun n => d ∣ n) := by
    intro n m
    obtain ⟨t,v,rfl⟩ := mem_image.mp m
    obtain ⟨u,z⟩ := mem_filter.mp v
    have i := (mem_Ioc.mp (mem_filter.mp u).1).2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,z⟩
  rw [Load.multiples h] at c
  have l := (card_le_card c).trans card_image_le
  rw [card_image_of_injective _ (fun _ _ a => Nat.add_right_cancel a),Nat.card_Icc] at l
  have s : H.card * d.totient ≤ 3*X := calc
    _ ≤ (2*X+2)/d * d := Nat.mul_le_mul (by simpa using l) (Nat.totient_le _)
    _ ≤ 2*X+2 := Nat.div_mul_le_self _ _
    _ ≤ 3*X := by omega
  rw [classSize,sum_boole,le_div_iff₀ (show (0:ℝ)<d.totient from Nat.cast_pos.mpr
    (Nat.totient_pos.mpr h))]
  exact_mod_cast s

theorem basic {X d : ℕ} (p : 2 ≤ X) (h : 0 < d) :
    |remainder X d| ≤ 3 * X / d.totient := by
  have b : ((primes X).card:ℝ) ≤ 3*X := by
    have t := card_filter_le (Ioc X (2*X)) Nat.Prime
    rw [Nat.card_Ioc] at t
    exact_mod_cast (show (primes X).card ≤ 3*X by unfold primes;omega)
  have s : mean X d ≤ 3 * X / d.totient := by
    rw [mean,←div_eq_inv_mul]
    exact div_le_div_of_nonneg_right b (by positivity)
  have m : 0 ≤ mean X d := by unfold mean;positivity
  have a : 0 ≤ classSize X d := by rw [classSize,sum_boole];positivity
  rw [remainder,abs_le]
  constructor <;> linarith only [a,s,m,divisors_bound p h]

def cost (X : ℕ) := ∑ d ∈ simple X, (3:ℝ)^d.primeFactors.card * |remainder X d|

theorem point {X d : ℕ} (p : 2 ≤ X) (h : 0 < d) {L : ℝ} (v : 0 < L) :
    (3:ℝ)^d.primeFactors.card * |remainder X d| ≤
      L * |remainder X d| + (3 * X/L) * (((3:ℝ)^d.primeFactors.card)^2/d.totient) := by
  let y := (3:ℝ)^d.primeFactors.card
  have w : y ≤ L + y^2/L := by
    rw [←sub_le_iff_le_add',le_div_iff₀ v]
    nlinarith only [sq_nonneg (y-L),sq_nonneg L,sq_nonneg y]
  have t := mul_le_mul_of_nonneg_right w (abs_nonneg (remainder X d))
  rw [add_mul] at t
  refine t.trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_left (basic p h) (by positivity : 0 ≤ y^2/L)).trans_eq ?_
  unfold y
  ring

theorem split {X : ℕ} (p : 2 ≤ X) :
    cost X ≤ log X ^ 12 * smallError X (1/3) + 3 * X / log X ^ 12 * tax X := by
  have x : 0 < log X := Real.log_pos (by exact_mod_cast (show 1 < X from p))
  have a : (∑ d ∈ simple X, |remainder X d|) ≤ smallError X (1/3) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left a
    (by positivity : 0 ≤ log X ^ 12)) le_rfl)
  rw [cost,tax,Finset.mul_sum,Finset.mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro d m
  exact point p (mem_Icc.mp (mem_filter.mp (mem_filter.mp m).1).1).1 (by positivity)

#print axioms split
end
end GapTwo.Bill

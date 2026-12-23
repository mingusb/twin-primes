import ChenFactorial

namespace GapTwo.Sift
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple
open ArithmeticFunction hiding log
open GapTwo.Chen GapTwo.Lift GapTwo.Moments
open scoped Topology
noncomputable section

/-- True when at least one of the factors lies in the central band. -/
def hit (X p : ℕ) := ∃ q ∈ medium X, q ∣ p+2

def weight (X p : ℕ) : ℝ := if hit X p then 1/2 else 1

def marked (k X : ℕ) := duo k X ∩ group k X

def score (k X : ℕ) := ∑ p ∈ marked k X, weight X p

theorem wt (X p : ℕ) : 1/2 ≤ weight X p ∧ weight X p ≤ 1 := by
  unfold weight
  split <;> norm_num

theorem paid {k X Q p : ℕ} (x : 1 ≤ X) (g : Q ∈ Pool.pool k X)
    (t : (Q:ℝ) ≤ (X:ℝ)^(0.00002:ℝ)) (m : p ∈ rows X Q (base X)) (h : hit X p) :
    1 ≤ (chargeSet X Q p).card := by
  obtain ⟨q,r,d⟩ := h
  obtain ⟨b,l,_⟩ := band_mem.mp r
  have u : (Q:ℝ) < q := by
    have w : (X:ℝ) ≤ Y X := by exact_mod_cast (show X ≤ Y X by unfold Y;omega)
    exact (t.trans ((Real.rpow_le_rpow (by positivity) w (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le (yp X).le (by norm_num : (0.00002:ℝ) ≤ 0.1)))).trans_lt
      ((lt_log b.pos).mp l)
  have f : ¬ q ∣ Q := fun e => u.not_ge (Nat.cast_le.mpr (Nat.le_of_dvd (Pool.good g).1 e))
  have a : q ∣ Q*((p+2)/Q) := by rwa [Nat.mul_div_cancel' (mem_filter.mp m).2.1]
  exact card_pos.mpr ⟨q,mem_filter.mpr ⟨r,(b.dvd_mul.mp a).resolve_left f⟩⟩

def cost (k X p : ℕ) : ℝ :=
  2*(if p ∈ duo k X then weight X p else 0) + (if p ∈ squares X then 1 else 0) +
    (if p ∈ special k X then 1 else 0)

theorem individual {k X Q : ℕ} (x : 1 ≤ X) (i : Q ∈ Pool.pool k X)
    (t : (Q:ℝ) ≤ (X:ℝ)^(0.00002:ℝ)) (l : 2*Q ≤ X) :
    2 * ((rows X Q (base X)).card:ℝ) ≤ (∑ q ∈ medium X, ((hits X Q q).card:ℝ)) +
      ∑ p ∈ rows X Q (base X), cost k X p := by
  rw [double_count,mul_comm,←nsmul_eq_mul,←sum_const,←sum_add_distrib]
  apply sum_le_sum
  intro p m
  have a : 0 ≤ ((chargeSet X Q p).card:ℝ) := Nat.cast_nonneg _
  have h : 1 ≤ (chargeSet X Q p).card → (1:ℝ) ≤ (chargeSet X Q p).card :=
    fun b => by exact_mod_cast b
  have v : 2 ≤ (chargeSet X Q p).card → (2:ℝ) ≤ (chargeSet X Q p).card :=
    fun b => by exact_mod_cast b
  unfold cost
  by_cases u : p ∈ duo k X
  · rw [if_pos u,weight]
    by_cases w : hit X p
    · rw [if_pos w]
      split_ifs <;> linarith only [h (paid x i t m w)]
    rw [if_neg w]
    split_ifs <;> linarith only [a]
  rw [if_neg u]
  obtain ⟨r,b|b|b⟩ := (Chen.cases i l m).resolve_left u
  · rw [if_pos b]
    split <;> linarith only [h r]
  · rw [if_pos b]
    split <;> linarith only [h r]
  split_ifs <;> linarith only [v b]

#print axioms wt
#print axioms paid
#print axioms individual
end
end GapTwo.Sift

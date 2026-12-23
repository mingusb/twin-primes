import ChenMark

namespace GapTwo.Chen
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple
open ArithmeticFunction hiding log
noncomputable section

variable {k X Q : ℕ}

def group (k X : ℕ) := (Pool.pool k X).biUnion fun Q => rows X Q (base X)
def totalHits (k X : ℕ) := ∑ Q ∈ Pool.pool k X, ∑ q ∈ medium X, ((hits X Q q).card:ℝ)

theorem double_count (Q X : ℕ) : (∑ q ∈ medium X, ((hits X Q q).card:ℝ)) =
    ∑ p ∈ rows X Q (base X), ((chargeSet X Q p).card:ℝ) := by
  simp only [hits,chargeSet,←sum_boole]
  rw [sum_comm]

def cost (k X p : ℕ) : ℝ :=
  2*(if p ∈ duo k X then 1 else 0) + (if p ∈ squares X then 1 else 0) +
    (if p ∈ special k X then 1 else 0)

theorem individual (i : Q ∈ Pool.pool k X) (l : 2*Q ≤ X) :
    2 * ((rows X Q (base X)).card:ℝ) ≤ (∑ q ∈ medium X, ((hits X Q q).card:ℝ)) +
      ∑ p ∈ rows X Q (base X), cost k X p := by
  rw [double_count,mul_comm,←nsmul_eq_mul,←sum_const,←sum_add_distrib]
  apply sum_le_sum
  intro p m
  have g := cases i l m
  have a : 0 ≤ ((chargeSet X Q p).card:ℝ) := Nat.cast_nonneg _
  have h : 1 ≤ (chargeSet X Q p).card → (1:ℝ) ≤ (chargeSet X Q p).card :=
    fun b => by exact_mod_cast b
  have v : 2 ≤ (chargeSet X Q p).card → (2:ℝ) ≤ (chargeSet X Q p).card :=
    fun b => by exact_mod_cast b
  rw [cost]
  split_ifs <;> first | linarith only [a] | (rcases g with r|⟨t,z|z|z⟩ <;> first
    | contradiction | linarith only [h t] | linarith only [v z])

theorem total_cost (k X : ℕ) :
    (∑ p ∈ group k X, cost k X p) ≤ 2*((duo k X).card:ℝ) +
       (squares X).card + (special k X).card := by
  simp only [cost,sum_add_distrib,←Finset.mul_sum,sum_boole]
  have g (T : Finset ℕ) : (({p ∈ group k X | p ∈ T}).card:ℝ) ≤ T.card :=
    Nat.cast_le.mpr (card_le_card (fun _ i => (mem_filter.mp i).2))
  linarith only [g (duo k X),g (squares X),g (special k X)]

theorem chen_inequality (k : ℕ) : ∀ᶠ X : ℕ in atTop,
    2 * ((group k X).card:ℝ) ≤ totalHits k X + (2*((duo k X).card:ℝ) +
      (squares X).card + (special k X).card) := by
  filter_upwards [separate k,Pool.short k] with X d s
  refine le_trans ?_ (add_le_add le_rfl (total_cost k X))
  rw [group,card_biUnion d,Nat.cast_sum,Finset.mul_sum,totalHits,sum_biUnion d,←sum_add_distrib]
  exact sum_le_sum fun _ i => individual i (s _ i).2

#print axioms double_count
#print axioms individual
#print axioms chen_inequality
end
end GapTwo.Chen

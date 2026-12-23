import ChenObservations

namespace GapTwo.Chen
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple
open ArithmeticFunction hiding log
open GapTwo.Lift GapTwo.Moments
noncomputable section

variable {B : ℕ → ℕ → ℕ} {X : ℕ} {r R P : ℝ}

def cancelled (B : ℕ → ℕ → ℕ) (m : ℕ) := cumulative (offset 1 B) m

theorem low_columns (v : information X B) (m : ℕ) :
    cancelled B m ≤ ∑ j ∈ range m, countAt X (1+j) := by
  rw [cancelled,←prefix_eq]
  exact prefixes (shifted v 1 m) _ le_rfl

theorem survivors (v : information X B) (m : ℕ) :
    (Soft.twins X).card + cancelled B m + ((primes X).filter (fun p => m < degree p)).card ≤
      (primes X).card := by
  let A := (primes X).filter (fun p => ¬m < degree p)
  have e : (∑ j ∈ range (m+1), countAt X j) = A.card := by
    have t : ∀ p ∈ A, degree p ∈ range (m+1) := fun _ h =>
      mem_range.mpr (by have := (mem_filter.mp h).2;omega)
    have q := sum_fiberwise_of_maps_to' t (fun _ => (1:ℕ))
    simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] at q
    rw [←q]
    apply sum_congr rfl
    intro j h
    have s : A.filter (fun p => degree p = j) = (primes X).filter (fun p => degree p = j) := by
      ext p
      simp only [A,mem_filter]
      exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,by rw [a.2];have := mem_range.mp h;omega⟩,a.2⟩⟩
    rw [s];rfl
  rw [Nat.add_comm m 1,sum_range_add,sum_range_one,bin_zero] at e
  have b := card_filter_add_card_filter_not (s:=primes X) (fun p => m < degree p)
  have h := low_columns v m
  change _ + A.card = _ at b
  omega

theorem refined_cap (v : information X B) (a : 0 ≤ r) (b : r ≤ R) (c : R ≤ 1/2)
    (p : ((primes X).card:ℝ) ≤ P) (m : ℕ) :
    debt m r X / gain m ≤
      miss m R * (P - cancelled B m - (Soft.twins X).card) := by
  let A := (primes X).filter (fun p => m < degree p)
  have k : ((Soft.twins X).card:ℝ) + cancelled B m + A.card ≤ P :=
    le_trans (by exact_mod_cast survivors v m : _ ≤ ((primes X).card:ℝ)) p
  have u : 0 ≤ R := a.trans b
  have g : 0 < gain m := zero_lt_one.trans_le (gain_ge _)
  refine le_trans (b:=miss m R * A.card) ?_ (mul_le_mul_of_nonneg_left
    (by linarith only [k]) (by unfold miss;positivity))
  rw [debt,sum_div,mul_comm,←nsmul_eq_mul,←sum_const,show A = _ from rfl,sum_filter]
  apply sum_le_sum
  intro y _
  by_cases h : (y+2).Prime
  · simp [h,degree,cardFactors_apply_prime h]
  simp only [if_neg h]
  by_cases z : m < degree y
  · rw [if_pos z]
    have e := one_price (m:=m) (index h) a (b.trans c)
    apply le_trans _ (show miss m r ≤ miss m R from
      div_le_div_of_nonneg_right (pow_le_pow_left₀ a b _) (by positivity))
    rw [miss,div_le_div_iff₀ g (by positivity),mul_comm, mul_comm (r^_)]
    exact e
  rw [if_neg z,zero_after (index h) (le_of_not_gt z),zero_mul,zero_div]

#print axioms survivors
#print axioms refined_cap
end
end GapTwo.Chen

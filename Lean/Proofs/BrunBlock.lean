module
public import BrunTangent

@[expose] public section


/-! An integer certificate for the contribution of a block. All divisions
in the computable score round down. The known first moment is subtracted
only after these scores have been added over a whole decade. -/
namespace PrimeWindows.Brun
open Finset

structure Row where
  start : ℕ
  stop : ℕ
  count : ℕ
deriving DecidableEq, Repr

def Accurate (r : Row) : Prop :=
  402 ≤ r.start ∧ r.start ≤ r.stop ∧ r.count = (centers r.start r.stop).card

def Row.moment (r : Row) := 2*∑ x ∈ centers r.start r.stop, x

def K : ℕ := 10^30

def charge (t a b n z : ℕ) : ℕ :=
  let r := anchor a b z t
  2*K*n*(r^2+t^2)/r

def Row.score (ks : List ℕ) (t : ℕ) (r : Row) :=
  charge t r.start r.stop r.count (radial ks r.count)

noncomputable section

theorem priced {s : Finset ℕ} {a b z t : ℕ}
    (p : ∀ x ∈ s, 1 < x) (ha : 0 < a) (ht : 0 < t)
    (e : Enclosed s a b z) :
    (s.card:ℝ) * level (anchor a b z t) t ≤
      (t:ℝ)^2 * (∑ x ∈ s, weight x) + 2 * ((∑ x ∈ s, x : ℕ):ℝ) := by
  have c := correction ha ht e
  let r : ℝ := anchor a b z t
  have hp : 0 < r := by unfold r; exact_mod_cast anchor_pos ha b z t
  have one (x : ℕ) (h : x ∈ s) :
      level r t + slope r t * ((x:ℝ)-r) ≤ (t:ℝ)^2 * weight x + 2*x :=
    under (by exact_mod_cast p _ h) hp _
  have tot := sum_le_sum one
  simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,sum_sub_distrib] at tot
  rw [Nat.cast_sum]
  rw [Nat.cast_sum] at c
  change 0 ≤ slope r t * ((∑ x ∈ s, (x:ℝ)) - s.card*r) at c
  exact (le_add_of_nonneg_right c).trans tot

theorem floor_price {a t : ℕ} (ha : 0 < a) (b n z : ℕ) :
    (charge t a b n z:ℝ) ≤ K*((n:ℝ)*level (anchor a b z t) t) := by
  let r := anchor a b z t
  have hi : 0 < (r:ℝ) := by unfold r; exact_mod_cast anchor_pos ha _ _ _
  change (↑(2*K*n*(r^2+t^2)/r : ℕ):ℝ) ≤ K*((n:ℝ)*level r t)
  apply (Nat.cast_div_le ..).trans
  push_cast
  unfold level
  exact le_of_eq (by ring)

theorem row_lower {q : Row} (h : Accurate q) {t : ℕ} (ht : 0 < t) (ks : List ℕ) :
    (q.score ks t:ℝ) ≤ (K:ℝ)*((t:ℝ)^2 *
      (partialSum q.stop-partialSum q.start) + q.moment) := by
  obtain ⟨lo,hi,k⟩ := h
  have p : 0 < q.start := by omega
  have w := priced (s:=centers q.start q.stop)
    (fun x hx => lt_of_lt_of_le (by decide) (positive (mem_filter.mp hx).2)) p ht
    (location ks lo)
  have price := (floor_price (t:=t) p q.stop (centers q.start q.stop).card
    (radial ks (centers q.start q.stop).card)).trans
    (mul_le_mul_of_nonneg_left w (Nat.cast_nonneg K))
  rw [Row.score,k,←add_block hi,add_sub_cancel_left,Row.moment,Nat.cast_mul,Nat.cast_ofNat]
  exact price

#print axioms row_lower
end

end PrimeWindows.Brun

import MovingError

/-! The same p can occur in several rows. Count its incidences by
choosing k prime divisors of p+2, allowing both order and repetition. -/
namespace GapTwo.Moving
open Strip Strip.Triple Finset Filter Real Classical
open ArithmeticFunction hiding log
noncomputable section

theorem capture {k : ℕ} (hk : 0 < k) :
    ∀ᶠ X : ℕ in atTop, ∀ v ∈ choices k X,
    Cof.rows (joint v) X ⊆ Miss.band X (k-1) := by
  filter_upwards [Quad.big_min,short k] with X b t
  intro v m p h
  obtain ⟨a,_,e⟩ := product (good k X) m
  obtain ⟨i,d,z⟩ := mem_filter.mp h
  obtain ⟨l,u⟩ := mem_Ioc.mp (mem_filter.mp i).1
  have r := Cof.long a (t v m).2 l
  have w : (p+2) / joint v ≤ Y X := (Nat.div_le_self _ _).trans (by unfold Y;omega)
  obtain ⟨g,j⟩ := Miss.quotient r w (b _ z)
  apply mem_filter.mpr
  refine ⟨i,?_⟩
  have o := cardFactors_mul a.ne' (show (p+2)/joint v ≠ 0 by omega)
  rw [Nat.mul_div_cancel' d,e] at o
  omega

def marked (v : Fin k → ℕ) (X : ℕ) :=
  (Miss.band X (k-1)).filter fun p => joint v ∣ p+2

theorem count {k : ℕ} (hk : 0 < k) : ∀ᶠ X : ℕ in atTop,
    (∑ v ∈ choices k X, ((Cof.rows (joint v) X).card:ℝ)) ≤
      ((k:ℝ)+4)^k * (Miss.band X (k-1)).card := by
  filter_upwards [capture hk] with X a
  have b : ∀ v ∈ choices k X, Cof.rows (joint v) X ⊆ marked v X :=
    fun v h _ t => mem_filter.mpr ⟨a v h t, (mem_filter.mp t).2.1⟩
  refine (sum_le_sum (s:=choices k X) (fun v h =>
    Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (b v h)))).trans ?_
  simp only [marked,←sum_boole]
  rw [sum_comm]
  conv_rhs => rw [mul_comm, ←nsmul_eq_mul, ←sum_const]
  apply sum_le_sum
  intro p m
  have q := (mem_filter.mp m).2.2
  rw [sum_boole]
  have u := (multiplicity (good k X) k (show p+2 ≠ 0 by omega)).trans
    (Nat.pow_le_pow_left ((forgotten (p+2)).trans (by omega : cardFactors (p+2) ≤ k+4)) k)
  exact_mod_cast u

theorem raw (k : ℕ) : ∀ᶠ X : ℕ in atTop,
    (weight k X)^k * forecast X ≤
      (∑ v ∈ choices k X, ((Cof.rows (joint v) X).card:ℝ)) + forecast X := by
  filter_upwards [pay k,Cof.main,short k] with X r b a
  refine le_trans ?_ (add_le_add le_rfl r)
  rw [weight,←mass,sum_mul,←sum_add_distrib]
  apply sum_le_sum
  intro v hv
  have h := (product (good k X) hv).1
  have u : 0 < ((joint v).totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr h)
  have c := positive_c₂
  have f : 0 ≤ forecast X := by unfold forecast; positivity
  have l := (div_le_div_of_nonneg_left f u (Nat.cast_le.mpr (Nat.totient_le _))).trans_lt
    (div_lt_div_of_pos_right (b (joint v)) u)
  rw [one_div,inv_mul_eq_div]
  linarith only [l,Cof.normalized h (a v hv).2,neg_le_abs (Cof.noise (joint v) X)]

theorem growth {k : ℕ} (hk : 0 < k) : ∀ᶠ X : ℕ in atTop,
    ((Drift.scale X / 2)^k - 1) * forecast X ≤
      ((k:ℝ)+4)^k * (Miss.band X (k-1)).card := by
  filter_upwards [raw k,count hk,large k,Drift.scale_limit.eventually (eventually_ge_atTop 0)]
    with X r b w x
  have c := positive_c₂
  have f : 0 ≤ forecast X := by unfold forecast;positivity
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) w k) f
  linarith only [h,r,b]

#print axioms capture
#print axioms count
#print axioms raw
#print axioms growth
end
end GapTwo.Moving

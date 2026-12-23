module
public import MovingError

@[expose] public section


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





#print axioms capture
end
end GapTwo.Moving

module
public import FactSeparation

@[expose] public section


/-! Covering a finite field by signed quotients of short intervals.
The proof never enumerates the elements of the field. -/
namespace ShiftTest.Facts
open Finset

private theorem diff_power {r b e : ℕ} (hb : 0 < b) (he : Even e)
    (allSmall : ∀ a : ℕ, 1 ≤ a → a ≤ b → (a : ZMod r)^e = 1)
    {x y : ℕ} (hx : x/b = y/b) (h : x ≠ y) :
    ((x:ZMod r) - y)^e = 1 := by
  have dist : ∀ u v : ℕ, u/b = v/b → v < u → ((u:ZMod r)-v)^e = 1 := by
    intro u v hq hv
    have s := Nat.div_add_mod u b
    have t := Nat.div_add_mod v b
    rw [hq] at s
    have m := Nat.mod_lt u hb
    rw [← Nat.cast_sub hv.le]
    exact allSmall _ (by omega) (by omega)
  rcases lt_or_gt_of_ne h with hxy|hyx
  · rw [← neg_sub (y:ZMod r) (x:ZMod r), he.neg_pow]
    exact dist y x hx.symm hxy
  exact dist x y hx hyx

theorem span_field {r b e : ℕ} (hr : r.Prime) (cap : r ≤ b^2) (he : Even e)
    (allSmall : ∀ a : ℕ, 1 ≤ a → a ≤ b → (a : ZMod r)^e = 1)
    (x : ZMod r) (hx : x ≠ 0) : x^e = 1 := by
  let : Fact r.Prime := ⟨hr⟩
  have hb : 0 < b := Nat.pos_of_ne_zero (by
    rintro rfl
    simp at cap
    exact hr.ne_zero cap)
  let z := fun i : Fin (b+1) => x * (i.val : ZMod r)
  let bin : Fin (b+1) → Fin b := fun i =>
    ⟨(z i).val / b, (Nat.div_lt_iff_lt_mul hb).mpr
      ((ZMod.val_lt _).trans_le (by simpa [sq] using cap))⟩
  obtain ⟨i,j,hij,hit⟩ := Fintype.exists_ne_map_eq_of_card_lt bin (by simp)
  have di : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have delta : ((i.val:ZMod r)-j.val)^e = 1 := by
    have u : ∀ a c : Fin (b+1), c.val < a.val →
        ((a.val:ZMod r)-c.val)^e = 1 := by
      intro a c hac
      rw [← Nat.cast_sub hac.le]
      exact allSmall _ (by omega) (by omega)
    rcases lt_or_gt_of_ne di with lt|gt
    · rw [← neg_sub,he.neg_pow]
      exact u j i lt
    exact u i j gt
  by_cases zero : (i.val:ZMod r)-j.val = 0
  · rw [zero] at delta
    by_cases e0 : e = 0
    · simp [e0]
    simp [zero_pow e0] at delta
  have ne : (z i).val ≠ (z j).val := by
    intro h
    have t := congrArg (fun n : ℕ => (n:ZMod r)) h
    simp only [ZMod.natCast_zmod_val,z] at t
    exact zero (sub_eq_zero.mpr (mul_left_cancel₀ hx t))
  have eq : (z i).val / b = (z j).val / b := congrArg Fin.val hit
  have u := diff_power hb he allSmall eq ne
  simp only [ZMod.natCast_zmod_val,z,← mul_sub,mul_pow,delta,mul_one] at u
  exact u

theorem lower_exponent {r b e : ℕ} (hr : r.Prime) (cap : r ≤ b^2) (he : Even e)
    (allSmall : ∀ a : ℕ, 1 ≤ a → a ≤ b → (a : ZMod r)^e = 1) :
    r - 1 ∣ e := by
  let : Fact r.Prime := ⟨hr⟩
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=(ZMod r)ˣ)
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at hg
  rw [← hg]
  apply orderOf_dvd_of_pow_eq_one
  apply Units.ext
  rw [Units.val_pow_eq_pow_val,Units.val_one]
  exact span_field hr cap he allSmall g g.ne_zero

#print axioms span_field
#print axioms lower_exponent
end ShiftTest.Facts

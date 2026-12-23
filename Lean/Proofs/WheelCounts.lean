module
public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section


/-! Every branch counts one congruence class on a half-open interval.
The two rejected classes are disjoint. The free choice of the interval
origin is important for the estimates of positions near either edge. -/
namespace PrimeWindows.Brun
open Finset

def rows (ps : List ℕ) (d r a b : ℕ) :=
  (Ico a b).filter fun x => x ≡ r [MOD d] ∧
    ∀ p ∈ ps, ¬ x ≡ 1 [MOD p] ∧ ¬ x ≡ p-1 [MOD p]

theorem start {a b d : ℕ} (h : a ≤ b) (hd : 0 < d) (r : ℕ) :
    (rows [] d r a b).card * d ≤ b-a + d ∧
    b-a ≤ ((rows [] d r a b).card + 1) * d := by
  let y (t : ℕ) := ((t:ℚ)-r)/d
  have dp : 0 < (d:ℚ) := by exact_mod_cast hd
  have inc : y a ≤ y b :=
    div_le_div_of_nonneg_right (sub_le_sub (by exact_mod_cast h) le_rfl) dp.le
  have eq : ((rows [] d r a b).card:ℤ) = ⌈y b⌉-⌈y a⌉ := by
    simp only [rows,List.not_mem_nil,false_implies,implies_true,and_true]
    exact (Nat.Ico_filter_modEq_card a b hd r).trans
      (max_eq_left (sub_nonneg.mpr (Int.ceil_mono inc)))
  have cast : ((rows [] d r a b).card:ℚ) = (⌈y b⌉:ℚ)-⌈y a⌉ := by
    exact_mod_cast eq
  have width : y b-y a = ((b-a:ℕ):ℚ)/d := by
    unfold y
    rw [Nat.cast_sub h]
    ring
  constructor
  · have w : ((rows [] d r a b).card:ℚ)-1 ≤ ((b-a:ℕ):ℚ)/d :=
      by linarith only [cast,width,Int.ceil_lt_add_one (y b),Int.le_ceil (y a)]
    have z := (le_div_iff₀ dp).mp w
    rw [sub_mul,one_mul,sub_le_iff_le_add] at z
    exact_mod_cast z
  · have w : ((b-a:ℕ):ℚ)/d ≤ ((rows [] d r a b).card:ℚ)+1 :=
      by linarith only [cast,width,Int.ceil_lt_add_one (y a),Int.le_ceil (y b)]
    exact_mod_cast (div_le_iff₀ dp).mp w

theorem branch {p d : ℕ} (cop : d.Coprime p) (ps : List ℕ) (r a b t : ℕ) :
    ((rows ps d r a b).filter (fun x => x ≡ t [MOD p])) =
      rows ps (d*p) (Nat.chineseRemainder cop r t) a b := by
  ext x
  simp only [rows,mem_filter]
  constructor
  · rintro ⟨⟨l,h,g⟩,k⟩
    exact ⟨l,Nat.chineseRemainder_modEq_unique cop h k,g⟩
  · rintro ⟨l,h,g⟩
    obtain ⟨u,v⟩ := (Nat.modEq_and_modEq_iff_modEq_mul cop).mpr h
    have e := (Nat.chineseRemainder cop r t).property
    exact ⟨⟨l,u.trans e.1,g⟩,v.trans e.2⟩

theorem split_rows {p d : ℕ} (hp : 2 < p) (cop : d.Coprime p) (ps : List ℕ)
    (r a b : ℕ) :
    (rows ps d r a b).card =
      (rows (p::ps) d r a b).card +
      (rows ps (d*p) (Nat.chineseRemainder cop r 1) a b).card +
      (rows ps (d*p) (Nat.chineseRemainder cop r (p-1)) a b).card := by
  rw [←branch,←branch]
  let s := rows ps d r a b
  let l := fun x => x ≡ 1 [MOD p]
  let u := fun x => x ≡ p-1 [MOD p]
  have sep : ∀ x, l x → ¬ u x := by
    intro x h k
    have t : 1 ≡ p-1 [MOD p] := Nat.ModEq.trans (Nat.ModEq.symm h) k
    have := t.eq_of_lt_of_lt (by omega) (by omega)
    omega
  have ga : ((s.filter fun x => ¬ l x).filter fun x => ¬u x) =
      rows (p::ps) d r a b := by
    ext x
    simp only [s,rows,mem_filter,List.forall_mem_cons,l,u]
    exact ⟨fun h => ⟨h.1.1.1,h.1.1.2.1,⟨h.1.2,h.2⟩,h.1.1.2.2⟩,
      fun h => ⟨⟨⟨h.1,h.2.1,h.2.2.2⟩,h.2.2.1.1⟩,h.2.2.1.2⟩⟩
  have gb : ((s.filter fun x => ¬l x).filter u) = s.filter u := by
    ext x
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun k => sep _ k h.2⟩,h.2⟩⟩
  have e := card_filter_add_card_filter_not (s:=s) l
  have f := card_filter_add_card_filter_not (s:=s.filter fun x => ¬l x) u
  rw [ga,gb] at f
  change s.card = _ + (s.filter l).card + (s.filter u).card
  omega

#print axioms start
#print axioms split_rows

end PrimeWindows.Brun

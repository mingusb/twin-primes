module
public import LockPeak

@[expose] public section


namespace PrimeWindows.Gap.Extract.Modular
open Finset Progression Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 2800

namespace Last

variable {A B C D : Finset ℕ} {j : Z} {N U T h k : ℕ}

theorem ceiling (b : B.card=78) (a : ∀ i, mass D i ≤ 1320)
    (v : ∀ r, r ≠ 0 → 71428 ≤ ways B D r) (t : D.card = 5596)
    (peak : 69 ≤ mass B j) (i : Z) : mass D i ≤ 1038 := by
  have d := deposit b (reverse_fee b a v peak (k:=864) (by decide))
  have g := budget b v
  rw [t] at g
  by_contra! big
  have r := Nat.mul_le_mul_left (mass B j) (show 1039 ≤ mass D i by omega)
  by_cases eq : i = -j
  · rw [eq] at r
    omega
  have z := g.2 (i+j) (by intro w;exact eq (eq_neg_of_add_eq_zero_left w))
  have u := onepart B D j (i+j)
  rw [add_sub_cancel_right] at u
  omega

theorem reserve (b : B.card=78) (v : ∀ r, r ≠ 0 → 71428 ≤ ways B D r)
    (t : D.card = 5596) (d : ∀ i, i ≠ -j → k ≤ mass D i)
    (w : (78-mass B j)*k + mass B j*(3*k-2641) > 7920) : mass D (-j)+2641 < 3*k := by
  by_contra! bad
  have u := Nat.mul_le_mul_left (mass B j) (show 3*k-2641 ≤ mass D (-j) by omega)
  have m := deposit b d
  have g := (budget b v).1
  omega

theorem floors (b : B.card=78) (a : ∀ i, mass D i ≤ 1320)
    (v : ∀ r, r ≠ 0 → 71428 ≤ ways B D r) (t : D.card = 5596)
    (m : ∀ i, mass B i ≤ mass B j) :
    ∃ k : ℕ, 900 ≤ k ∧ k ≤ 916 ∧ mass D (-j)+2641 < 3*k ∧
      ∀ i, i ≠ -j → k ≤ mass D i := by
  have p := peak69 b a v t m
  have c := ceiling b a v t p
  have z := reverse_fee b c v p (k:=900) (by decide)
  have u := deposit b z
  have g := (budget b v).1
  have ub : mass B j ≤ 78 := (card_filter_le ..).trans_eq b
  by_cases r : mass B j ≤ 74
  · exact ⟨900,le_rfl,by decide,reserve b v t z (by omega),z⟩
  by_cases w : mass B j ≤ 76
  · have e := reverse_fee b c v (h:=75) (j:=j) (by omega) (k:=911) (by decide)
    exact ⟨911,by decide,by decide,reserve b v t e (by omega),e⟩
  have e := reverse_fee b c v (h:=77) (j:=j) (by omega) (k:=915) (by decide)
  exact ⟨915,by decide,by decide,reserve b v t e (by omega),e⟩

#print axioms floors

end Last

end
end PrimeWindows.Gap.Extract.Modular

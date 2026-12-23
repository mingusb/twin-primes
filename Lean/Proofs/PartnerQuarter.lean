module
public import CubicCover

@[expose] public section


/-! Same hypotheses as PartnerFive. Price all large factors at once.
The error term drops to one quarter of the preceding bound. -/
namespace PrimeWindows.Benchmark.Rectangle
open Finset ShiftTest.Facts ShiftTest.Facts.Fixed Classical
noncomputable section
open FactorRange

theorem three_parts {x j : ℕ} (hj : 15 ≤ j) {bs : List ℕ}
    (listed : tests pair bs) (cap : x+2 ≤ (2^j)^21) :
    (mistakes34 x bs).card ≤ ((2^j)^6)^2 +
      (box pair (6*j) ((2^j)^9) (2^(4*j-5))).card +
      (wedge (11*j) ((2^j)^21) ((2^j)^4) ((2^j)^21)).card := by
  let D := 2^j
  let a := Icc 1 ((D^6)^2)
  have cover : (mistakes34 x bs).image (fun p => p+2) ⊆
      a ∪ box pair (6*j) (D^9) (2^(4*j-5)) ∪
      wedge (11*j) (D^21) (D^4) (D^21) := by
    intro n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    obtain ⟨r,q,hr,hq,lt,e,size,small,dv⟩ := period_of_error listed hp
    have bound : r ≤ D^9 := by
      apply (Nat.pow_le_pow_iff_left (by decide : 7 ≠ 0)).mp
      apply (small.trans (Nat.pow_le_pow_left cap 3)).trans_eq
      change (D^21)^3 = (D^9)^7
      rw [← pow_mul D 21 3, ← pow_mul D 9 7]
    rcases lt_or_ge q (2^(6*j)) with lo|hi
    · apply mem_union_left
      apply mem_union_left
      apply mem_Icc.mpr
      rw [mul_comm 6 j,pow_mul] at lo
      rw [← e,sq]
      exact ⟨Nat.mul_pos hr.pos hq.pos,Nat.mul_le_mul (lt.trans lo).le lo.le⟩
    rcases lt_or_ge q (2^(11*j)) with lo|high
    · apply mem_union_left
      apply mem_union_right
      have mid : q ≤ (2^(4*j-5))^(2+1) := by
        rw [← pow_mul]
        exact lo.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
      rw [← e]
      exact box_mem pair hq hi mid hr.one_lt bound dv
    apply mem_union_right
    rw [←e]
    exact wedge_mem hq high hr.one_lt (e.le.trans (size.trans cap))
      ((Nat.mul_le_mul_right _ bound).trans_eq (by ring)) dv
  have injective : Function.Injective (fun p : ℕ => p+2) := fun _ _ h => Nat.add_right_cancel h
  have h := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  rwa [card_image_of_injective _ injective,show a.card = (D^6)^2 by
    unfold a; rw [Nat.card_Icc,Nat.add_sub_cancel]] at h

theorem quarter_price {j x : ℕ} (hj : 15 ≤ j) {bs : List ℕ}
    (two : 2 ∈ bs) (three : 3 ∈ bs) (cap : x+2 ≤ (2^j)^21) :
    16*j*(mistakes34 x bs).card ≤ 5*(2^j)^13 := by
  have listed : tests pair bs := by
    intro i
    change (if i = 0 then 2 else 3) ∈ bs
    split <;> assumption
  let D := 2^j
  have tiny : 2048*j ≤ 2^j := by
    clear cap
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j h ih => rw [pow_succ];omega
  have initial : 2048*j * ((D^6)^2) ≤ D^13 :=
    (Nat.mul_le_mul_right _ tiny).trans_eq (by change D*(D^6)^2 = D^13;ring)

  have first : 32*(5*(6*j*(box pair (6*j) (D^9) (2^(4*j-5))).card)) ≤ 11*D^13 := by
    have l : 3 < 2^(6*j) := lt_of_lt_of_le (by decide : 3 < 2^2)
      (Nat.pow_le_pow_right (by decide) (by omega))
    apply (Nat.mul_le_mul_left _ (better_box l (Nat.two_pow_pos (4*j-5)) (D^9))).trans_eq
    have eq : 32*2^(4*j-5) = D^4 := by
      change 2^5 * 2^(4*j-5) = (2^j)^4
      rw [← pow_add,← pow_mul,show 5+(4*j-5)=j*4 by omega]
    calc
      _ = 11 * (32*2^(4*j-5))*D^9 := by ring
      _ = _ := by rw [eq];ring
  have positive : 0 < D := Nat.two_pow_pos _
  have big : 2048 ≤ D^4 :=
    (show 2048 ≤ D by unfold D; omega).trans (Nat.le_self_pow (by decide) _)
  have l : 3 < 2^(11*j) := lt_of_lt_of_le (by decide : 3 < 2^2)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have main : 2048*(10*j*(wedge (11*j) (D^21) (D^4) (D^21)).card) ≤
      (3*2048+2)*D^13 := by
    have h := wedge_price (D:=D^4) l (by positivity) (D^21) (D^21)
      (Nat.pow_le_pow_right positive (by decide))
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 11*D^12 by positivity)
    nlinarith only [Nat.mul_le_mul_left 2048 h, Nat.mul_le_mul_left (22*D^21) big]
  have cover := Nat.mul_le_mul_left (16*j) (three_parts hj listed cap)
  change 16*j*(mistakes34 x bs).card ≤ 5*D^13
  apply cover.trans
  change 16*j*((D^6)^2+(box pair (6*j) (D^9) (2^(4*j-5))).card+
    (wedge (11*j) (D^21) (D^4) (D^21)).card) ≤ _
  linarith only [initial,first,main,Nat.zero_le (D^13)]

theorem quarter_bound {j x : ℕ} (hj : 15 ≤ j) {bs : List ℕ}
    (two : 2 ∈ bs) (three : 3 ∈ bs) (cap : x+2 ≤ (2^j)^21) :
    ((mistakes34 x bs).card:ℝ) ≤ 5*(2^j:ℝ)^13/(16*j) := by
  have pos : 0 < j := by omega
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact_mod_cast quarter_price hj two three cap

#print axioms quarter_price
#print axioms quarter_bound

end
end PrimeWindows.Benchmark.Rectangle

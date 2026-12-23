module
public import PartnerTransfer

@[expose] public section


/-! A smaller auxiliary box for intermediate larger factors permits
a higher lower cutoff in the main box. The factor-ratio condition,
the two bases and the input cap are unchanged. -/
namespace PrimeWindows.Benchmark
open Finset FactorRange ShiftTest.Facts ShiftTest.Facts.Fixed Classical
noncomputable section

private theorem split_boxes {x j : ℕ} (hj : 15 ≤ j) {bs : List ℕ}
    (listed : tests pair bs) (cap : x+2 ≤ (2^j)^21) :
    (mistakes34 x bs).card ≤ ((2^j)^6)^2 +
      (box pair (6*j) ((2^j)^9) (2^(4*j-5))).card +
      (box pair (11*j) ((2^j)^9) (2*(2^j)^4)).card +
      (far pair (11*j) (x+2) (2*(2^j)^4)).card := by
  let D := 2^j
  let a := Icc 1 ((D^6)^2)
  have cover : (mistakes34 x bs).image (fun p => p+2) ⊆
      a ∪ box pair (6*j) (D^9) (2^(4*j-5)) ∪ box pair (11*j) (D^9) (2*D^4) ∪
      far pair (11*j) (x+2) (2*D^4) := by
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
      apply mem_union_left
      apply mem_Icc.mpr
      rw [mul_comm 6 j,pow_mul] at lo
      rw [← e,sq]
      exact ⟨Nat.mul_pos hr.pos hq.pos,Nat.mul_le_mul (lt.trans lo).le lo.le⟩
    rcases lt_or_ge q (2^(11*j)) with lo|high
    · apply mem_union_left
      apply mem_union_left
      apply mem_union_right
      have mid : q ≤ (2^(4*j-5))^(2+1) := by
        rw [← pow_mul]
        exact lo.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
      rw [← e]
      exact box_mem pair hq hi mid hr.one_lt bound dv
    rcases le_or_gt q ((2*D^4)^(2+1)) with mid|late
    · apply mem_union_left
      apply mem_union_right
      rw [← e]
      exact box_mem pair hq high mid hr.one_lt bound dv
    exact mem_union_right _ (mem_filter.mpr
      ⟨mem_Icc.mpr ⟨by omega,size⟩,r,q,hr.one_lt,late,high,hq,e,dv⟩)
  have injective : Function.Injective (fun p : ℕ => p+2) := fun _ _ h => Nat.add_right_cancel h
  have h := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _)) _))
  rwa [card_image_of_injective _ injective,show a.card = (D^6)^2 by
    unfold a; rw [Nat.card_Icc,Nat.add_sub_cancel]] at h

theorem five_price {j x : ℕ} (hj : 15 ≤ j) {bs : List ℕ}
    (two : 2 ∈ bs) (three : 3 ∈ bs) (cap : x+2 ≤ (2^j)^21) :
    4*j*(mistakes34 x bs).card ≤ 5*(2^j)^13 := by
  have listed : tests pair bs := by
    intro i
    change (if i = 0 then 2 else 3) ∈ bs
    split <;> assumption
  let D := 2^j
  have tiny : 256*j ≤ 2^j := by
    clear cap
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j h ih => rw [pow_succ];omega
  have initial : 256*j * ((D^6)^2) ≤ D^13 :=
    (Nat.mul_le_mul_right _ tiny).trans_eq (by change D*(D^6)^2 = D^13;ring)
  have first : 32*(6*j*(box pair (6*j) (D^9) (2^(4*j-5))).card) ≤ 5*D^13 := by
    apply (Nat.mul_le_mul_left _ (box_card pair (6*j) (D^9) (2^(4*j-5)))).trans_eq
    have eq : 32*2^(4*j-5) = D^4 := by
      change 2^5 * 2^(4*j-5) = (2^j)^4
      rw [← pow_add,← pow_mul,show 5+(4*j-5)=j*4 by omega]
    rw [show boxCost pair = 5 by rfl]
    calc
      _ = 5 * (32*2^(4*j-5))*D^9 := by ring
      _ = _ := by rw [eq];ring
  have main : 11*j * (box pair (11*j) (D^9) (2*D^4)).card ≤ 10*D^13 := by
    apply (box_card pair (11*j) (D^9) (2*D^4)).trans_eq
    rw [show boxCost pair = 5 by rfl]
    ring
  have last : 3*(11*j*(far pair (11*j) (x+2) (2*D^4)).card) ≤ 10*D^13 := by
    have pos : 0 < D := Nat.two_pow_pos _
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (2*D^4)^2 by positivity)
    apply (tail pair (s:=2) (t:=3) (by decide) (11*j) (x+2) (by positivity)).trans
    apply (Nat.mul_le_mul_left _ cap).trans_eq
    change (2*3+2)*boxCost pair*D^21 = _
    rw [show boxCost pair = 5 by rfl]
    ring
  have cover := Nat.mul_le_mul_left (4*j) (split_boxes hj listed cap)
  change 4*j*(mistakes34 x bs).card ≤ 5*D^13
  apply cover.trans
  change 4*j*(((D^6)^2 + (box pair (6*j) (D^9) (2^(4*j-5))).card) +
    (box pair (11*j) (D^9) (2*D^4)).card + (far pair (11*j) (x+2) (2*D^4)).card) ≤ _
  linarith only [initial,first,main,last,Nat.zero_le (D^13)]

theorem five_bound {j x : ℕ} (hj : 15 ≤ j) {bs : List ℕ}
    (two : 2 ∈ bs) (three : 3 ∈ bs) (cap : x+2 ≤ (2^j)^21) :
    ((mistakes34 x bs).card:ℝ) ≤ 5*(2^j:ℝ)^13/(4*j) := by
  have pos : 0 < j := by omega
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact_mod_cast five_price hj two three cap

#print axioms five_price
#print axioms five_bound
end
end PrimeWindows.Benchmark

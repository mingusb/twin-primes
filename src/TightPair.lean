import FixedThreshold

/-! The sixth root is rounded once, at the actual input size.
A lower cutoff on the larger factor is independent of that rounding. -/
namespace ShiftTest.Facts.Fixed
open Finset Filter Classical
noncomputable section

def slice (L N : ℕ) := (Icc 1 N).filter fun n =>
  ∃ q r : ℕ, 1 < q ∧ q < r ∧ 2^L ≤ r ∧ r.Prime ∧ q*r = n ∧ period pair r ∣ q-1

theorem sixth (N : ℕ) : ∃ D : ℕ, D^6 ≤ N ∧ N < (D+1)^6 := by
  have ex : ∃ d : ℕ, N < (d+1)^6 :=
    ⟨N,(Nat.lt_succ_self _).trans_le (Nat.le_self_pow (by decide) _)⟩
  refine ⟨Nat.find ex,?_,Nat.find_spec ex⟩
  cases h : Nat.find ex with
  | zero => simp
  | succ d => exact le_of_not_gt (Nat.find_min ex (m:=d) (by omega))

private theorem round_up {D : ℕ} (hd : 128 ≤ D) :
    20*(D+1)^6 ≤ 21*D^6 := by
  have h := Nat.pow_le_pow_left (by omega : 128*(D+1) ≤ 129*D) 6
  rw [mul_pow,mul_pow] at h
  linarith only [h,Nat.zero_le (D^6)]

/-- For r ≤ (2D)^3 pay for q up to the square root of N. Above
that cutoff, continue with the geometric bound for all larger r. -/
theorem sliced {D N : ℕ} (hd : 128 ≤ D) (top : N < (D+1)^6) (L : ℕ) :
    L*(slice L N).card ≤ 14*D^4 := by
  let F := far pair L N (D*2)
  let C := box pair L ((D+1)^3) (D*2)
  have sub : slice L N ⊆ C ∪ F := by
    intro n hn
    obtain ⟨w,q,r,hq,lt,hr,p,eq,dv⟩ := mem_filter.mp hn
    rcases le_or_gt r ((D*2)^3) with a|a
    · have qq : q ≤ (D+1)^3 := by
        apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
        rw [← pow_mul, sq q]
        exact (Nat.mul_le_mul_left q lt.le).trans
          (eq.le.trans ((mem_Icc.mp w).2.trans top.le))
      rw [← eq]
      exact mem_union_left _ (box_mem pair p hr a hq qq dv)
    exact mem_union_right _ (mem_filter.mpr ⟨w,q,r,hq,a,hr,p,eq,dv⟩)
  have cnt := (card_le_card sub).trans (card_union_le _ _)
  have left : L*C.card ≤ 5*(D*2)*(D+1)^3 := box_card pair _ _ _
  have right : (D*2)^2*(3*(L*F.card)) ≤ 40*N :=
    tail pair (t:=3) (s:=2) (by decide) L N (by omega)
  have a : D^2*(3*(L*C.card)) ≤ 30*(D+1)^6 := by
    apply (Nat.mul_le_mul_left (D^2) (Nat.mul_le_mul_left 3 left)).trans
    calc
      _ = 30*(D^3*(D+1)^3) := by ring
      _ ≤ 30*((D+1)^3*(D+1)^3) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ D) _))
      _ = _ := by ring
  have b : D^2*(3*(L*F.card)) ≤ 10*(D+1)^6 := by
    linarith only [right,top]
  apply (Nat.mul_le_mul_left L cnt).trans
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 3) (pow_pos (by omega : 0 < D) 2))
  linarith only [a,b,round_up hd]

theorem sliced_cube {N : ℕ} (big : 128^6 ≤ N) (L : ℕ) :
    (L*(slice L N).card)^3 ≤ 14^3*N^2 := by
  obtain ⟨D,lo,hi⟩ := sixth N
  have hd := (Nat.pow_lt_pow_iff_left (by decide : 6 ≠ 0)).mp (big.trans_lt hi)
  apply (Nat.pow_le_pow_left (sliced (by omega : 128 ≤ D) hi L) _).trans
  rw [mul_pow,← pow_mul, show 4*3 = 6*2 by rfl,pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lo _)

theorem unsliced (L N : ℕ) :
    (possible pair N).card ≤ (2^L)^2 + (slice L N).card := by
  have sub : possible pair N ⊆ Icc 1 ((2^L)^2) ∪ slice L N := by
    intro n hn
    obtain ⟨w,q,r,hq,lt,hr,eq,dv⟩ := mem_filter.mp hn
    rcases lt_or_ge r (2^L) with h|h
    · exact mem_union_left _ (mem_Icc.mpr ⟨(mem_Icc.mp w).1,eq.symm.le.trans
        (by rw [sq]; exact Nat.mul_le_mul (lt.trans h).le h.le)⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨w,q,r,hq,lt,h,hr,eq,dv⟩)
  simpa [Nat.card_Icc] using (card_le_card sub).trans (card_union_le _ _)

/-- A growing allowance for all smaller factors. -/
theorem refined {X c : ℕ} (hx : 2^(6*(14+c)) ≤ 2*X+2) :
    ((25+c)*(exceptions23 X).card)^3 ≤ 15^3*(2*X+2)^2 := by
  obtain ⟨D,lo,hi⟩ := sixth (2*X+2)
  rw [mul_comm 6,pow_mul] at hx
  have hd : 2^(14+c) ≤ D :=
    Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_left (by decide : 6 ≠ 0)).mp (hx.trans_lt hi))
  have base : 128 ≤ D :=
    le_trans (by decide : 128 ≤ (2:ℕ)^14)
      ((Nat.pow_le_pow_right (by decide) (by omega : 14 ≤ 14+c)).trans hd)
  have span : 25+c ≤ 2^(6+2*c) := by
    have t : c+1 ≤ 2^(2*c) := Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_right (by decide) (by omega : c ≤ 2*c))
    rw [pow_add]
    omega
  have small : (25+c)*(2^(25+c))^2 ≤ D^4 := by
    apply (Nat.mul_le_mul_right _ span).trans
    apply le_trans _ (Nat.pow_le_pow_left hd 4)
    rw [← pow_mul,← pow_add,← pow_mul,show 6+2*c+(25+c)*2 = (14+c)*4 by omega]
  have cnt := Nat.mul_le_mul_left (25+c)
    ((card_le_card (exceptions_subset X)).trans (unsliced (25+c) _))
  rw [mul_add] at cnt
  have p : (25+c)*(exceptions23 X).card ≤ 15*D^4 := by
    have := sliced base hi (25+c)
    omega
  apply (Nat.pow_le_pow_left p 3).trans
  rw [mul_pow,← pow_mul,show 4*3 = 6*2 by rfl,pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lo _)

theorem earlier {X : ℕ} (hx : 2^83 ≤ X) : (exceptions23 X).card^3 < X^2 := by
  have v := refined (X:=X) (c:=0) (by omega)
  rw [mul_pow] at v
  apply Nat.lt_of_mul_lt_mul_left (a:=(25+0)^3)
  apply v.trans_lt
  have u := Nat.pow_le_pow_left (by omega : 10*(2*X+2) ≤ 21*X) 2
  rw [mul_pow,mul_pow] at u
  have p : 0 < X^2 := pow_pos (by omega) _
  linarith only [u,p]

#print axioms earlier
#print axioms sliced_cube
end
end ShiftTest.Facts.Fixed

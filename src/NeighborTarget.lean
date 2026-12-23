import NeighborMass

/-! A relative target. The right-hand comparison uses all even shifts
from 4 through 8j. There is no test for primality in the hypothesis of
from_relative. Achieving it on unbounded scales is the open input. -/
namespace Near
open Finset SieveKit ShiftTransfer ShiftTest.Facts

def nearby (j : ℕ) (S : Finset ℕ) :=
  ∑ i ∈ (shifts j).erase 1, (hits S i).card

def compare (j c d : ℕ) (s : Screen) : Prop :=
  nearby j (sample j s) ≤ (4*j-1)*c*j^d*(hits (sample j s) 1).card

theorem split {j : ℕ} (hj : 0 < j) (S : Finset ℕ) :
    mass j S = nearby j S + (hits S 1).card := by
  exact (sum_erase_add (shifts j) (fun i => (hits S i).card)
    (show 1 ∈ shifts j from mem_Icc.mpr (by omega))).symm

theorem lower {j c d : ℕ} {s : Screen} (hj : 16 ≤ j) (h : compare j c d s) :
    2^j ≤ j^(d+2) * (hits (sample j s) 1).card * (32*(c+1)) := by
  let M := (hits (sample j s) 1).card
  have hj' : 0 < j := by omega
  have u : (4*j-1)*c*j^d + 1 ≤ 4*j*(c+1)*j^d := by
    have v := Nat.mul_le_mul_right (j^d)
      (Nat.mul_le_mul_right c (Nat.sub_le (4*j) 1))
    have w : 1 ≤ 4*j*j^d := Nat.mul_pos (by omega) (by positivity)
    nlinarith
  have top : mass j (sample j s) ≤ 4*j*(c+1)*j^d*M := by
    rw [split hj']
    apply (Nat.add_le_add_right h M).trans
    simpa only [add_mul,one_mul] using Nat.mul_le_mul_right M u
  apply (total_mass hj s).trans
  apply (Nat.mul_le_mul_left _ top).trans
  change _ ≤ j^(d+2)*M*_
  rw [pow_add]
  exact le_of_eq (by ring)

theorem locate {j : ℕ} {s : Screen} (hj : 16 ≤ j)
    (small : 2*(errs s (2^j)).card < (hits (sample j s) 1).card) :
    ∃ p, start j < p ∧ p+2 ≤ 2^j ∧ p.Prime ∧ (p+2).Prime := by
  have lo := cut hj
  by_contra! absent
  let E := errs s (2^j)
  have sub : hits (sample j s) 1 ⊆ E ∪ E.image (fun n => n-2) := by
    intro p hp
    obtain ⟨a,b⟩ := mem_filter.mp hp
    obtain ⟨w,_,u⟩ := mem_filter.mp a
    obtain ⟨v,_,u'⟩ := mem_filter.mp b
    obtain ⟨l,r⟩ := mem_Ioc.mp w
    obtain ⟨l',r'⟩ := mem_Ioc.mp v
    by_cases pr : p.Prime
    · have bad := absent p l r' pr
      exact mem_union_right _ (mem_image.mpr ⟨p+2,mem_filter.mpr
        ⟨mem_Ioc.mpr (by omega),u',bad⟩,Nat.add_sub_cancel ..⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr (by omega),u,pr⟩)
  have h : (hits (sample j s) 1).card ≤ E.card+E.card :=
    (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  rw [← two_mul] at h
  exact small.not_ge h

theorem finish (c d : ℕ)
    (h : ∀ B : ℕ, ∃ j ≥ B, ∃ s : Screen, compare j c d s ∧
      j^(d+2)*(2*(errs s (2^j)).card)*(32*(c+1)) < 2^j) :
    PaperLib.Nat.TwinPrimeConjecture := by
  apply PaperLib.Nat.twinPrimeConjecture_iff_forall.mpr
  intro B
  obtain ⟨j,large,s,rate,err⟩ := h (4*B+16)
  have hj : 16 ≤ j := by omega
  have strict := err.trans_le (lower hj rate)
  have gap := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_right strict)
  obtain ⟨p,lo,_,hp,ht⟩ := locate hj gap
  have := cut hj
  exact ⟨p,by omega,hp,ht⟩

theorem from_relative (c d : ℕ)
    (h : ∀ B : ℕ, ∃ j ≥ B, ∃ b : ℕ, 2^j < (b+1)^3 ∧
      compare j c d (cheap b [2,3])) :
    PaperLib.Nat.TwinPrimeConjecture := by
  apply finish c d
  intro B
  obtain ⟨j,hj,b,hi,ok⟩ := h (max B (onset (32*(c+1)) (d+2)))
  obtain ⟨ge,top⟩ := max_le_iff.mp hj
  refine ⟨j,ge,cheap b [2,3],ok,?_⟩
  have e := card_le_card (exceptions_up_to (X:=2^j) (by omega) hi)
  have s := scaled_loss (top.trans Nat.lt_two_pow_self.le) (Nat.mul_le_mul_left 2 e)
  rw [Nat.log_pow (by decide : 1 < 2)] at s
  exact s

#print axioms lower
#print axioms locate
#print axioms finish
#print axioms from_relative
end Near

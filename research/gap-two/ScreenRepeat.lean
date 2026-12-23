import ScreenTicketFloor

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

open Strip.Triple (Y)

def dup (X : ℕ) := (sift X).filter fun p => ¬Squarefree (p+2)

theorem telescopes {N d : ℕ} (k : 1 ≤ d) :
    (∑ i ∈ Ico d N, (N:ℝ)/(((i+1:ℕ):ℝ)*((i+1:ℕ):ℝ))) ≤ (N:ℝ)/d := by
  by_cases le : d ≤ N
  · have t := Finset.sum_Ico_sub (fun i : ℕ => -((N:ℝ)/i)) le
    refine le_trans (sum_le_sum (s:=Ico d N) (f:=fun i : ℕ =>
      (N:ℝ)/(((i+1:ℕ):ℝ)*((i+1:ℕ):ℝ))) (g:=fun i : ℕ => -((N:ℝ)/(i+1:ℕ)) + (N:ℝ)/i)
      (fun i m => ?_)) ?_
    · have a : 0 < (i:ℝ) := Nat.cast_pos.mpr (k.trans (mem_Ico.mp m).1)
      push_cast
      field_simp
      linarith only [Nat.cast_nonneg (α:=ℝ) N]
    · simp only [sub_neg_eq_add] at t
      rw [t]
      exact add_le_of_nonpos_left (neg_nonpos.mpr (by positivity))
  · rw [Ico_eq_empty_of_le (le_of_not_ge le),sum_empty]
    positivity

theorem dup_bound {X : ℕ} (x : 2 ≤ X) :
    ((dup X).card:ℝ) ≤ (Y X:ℝ)/⌊root X⌋₊ := by
  let A (i : ℕ) := (Icc 1 (Y X)).filter (fun n => (i+1)*(i+1) ∣ n)
  have f : Set.MapsTo (fun p => p+2) ↑(dup X) ↑((Ico ⌊root X⌋₊ (Y X)).biUnion A) := by
    intro p m
    obtain ⟨i,a⟩ := mem_filter.mp m
    rw [Nat.squarefree_iff_prime_squarefree] at a
    push Not at a
    obtain ⟨q,b,d⟩ := a
    have u : q ∣ p+2 := dvd_trans (dvd_mul_right _ _) d
    have l := above (k:=span X) x i q ((Nat.mem_primeFactorsList (by omega)).mpr ⟨b,u⟩)
    have h := (neighbor (k:=span X) x i).1
    have z := (Nat.le_of_dvd (by omega) u).trans h
    have w := (Nat.floor_lt (zero_le_one.trans (root_one X))).mpr l
    have r := b.pos
    change p+2 ∈ (Ico ⌊root X⌋₊ (Y X)).biUnion A
    refine mem_biUnion.mpr ⟨q-1,mem_Ico.mpr ⟨by omega,by omega⟩,mem_filter.mpr
      ⟨mem_Icc.mpr ⟨by omega,h⟩,?_⟩⟩
    rwa [Nat.sub_add_cancel r]
  have t := (card_le_card_of_injOn _ f (fun _ _ _ _ e => Nat.add_right_cancel e)).trans
    card_biUnion_le
  refine (Nat.cast_le.mpr t).trans (le_trans ?_ (telescopes ((Nat.one_le_floor_iff _).mpr (root_one X))))
  rw [Nat.cast_sum]
  refine sum_le_sum fun i _ => ?_
  have v : 0 < (i+1)*(i+1) := by positivity
  unfold A
  rw [Load.multiples v,card_image_of_injective _
    (fun _ _ e => Nat.eq_of_mul_eq_mul_left v e),Nat.card_Icc,Nat.add_sub_cancel,←Nat.cast_mul]
  exact Nat.cast_div_le

#print axioms telescopes
#print axioms dup_bound
end
end GapTwo.Screen

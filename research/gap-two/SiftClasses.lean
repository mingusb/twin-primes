import SiftRough

namespace GapTwo.Sift
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple
open ArithmeticFunction hiding log
open GapTwo.Chen GapTwo.Lift GapTwo.Moments
open scoped Topology
noncomputable section

def semis (X : ℕ) := (primes X).filter fun p => cardFactors (p+2) = 2
def live (X : ℕ) := (semis X).filter (rough X)
def half (X : ℕ) := (live X).filter (hit X)
def full (X : ℕ) := (live X).filter fun p => ¬hit X p
def out (X : ℕ) := (semis X).filter fun p => ¬rough X p

def tax (X : ℕ) := ((full X).card:ℝ) + (half X).card / 2
def gain (X : ℕ) := ((out X).card:ℝ) + (half X).card / 2

theorem semis_size (X : ℕ) : (semis X).card = countAt X 1 := by
  apply congrArg card
  ext p
  have n := cardFactors_pos_iff_one_lt.mpr (by omega : 1<p+2)
  rw [semis,mem_filter,mem_filter,degree]
  exact and_congr_right fun _ => by omega

theorem partition (X : ℕ) : tax X + gain X = countAt X 1 := by
  have e : (half X).card + (full X).card = (live X).card :=
    card_filter_add_card_filter_not _
  have h : (live X).card + (out X).card = (semis X).card :=
    card_filter_add_card_filter_not _
  have w : (half X).card + (full X).card + (out X).card = countAt X 1 := by
    rw [e,h,semis_size]
  have l := congrArg Nat.cast (α:=ℕ) (β:=ℝ) w
  push_cast at l
  unfold tax gain
  linarith only [l]

theorem active_set (X : ℕ) : marked 0 X = Soft.twins X ∪ live X := by
  ext p
  simp only [marked,duo,live,semis,mem_inter,mem_union,mem_filter,at_base]
  constructor
  · rintro ⟨⟨a,h,k⟩,_,w⟩
    by_cases t : cardFactors (p+2)=1
    · exact .inl (mem_filter.mpr ⟨a,cardFactors_eq_one_iff_prime.mp t⟩)
    exact .inr ⟨⟨a,by omega⟩,w⟩
  rintro (h|⟨⟨a,e⟩,r⟩)
  · exact mem_inter.mp (twin_mark h).1 |>.imp
      (fun m => mem_filter.mp m) (fun m => at_base.mp m)
  exact ⟨⟨a,by omega,by omega⟩,a,r⟩

theorem live_cost (X : ℕ) : ∑ p ∈ live X, weight X p = tax X := by
  rw [←sum_filter_add_sum_filter_not (live X) (hit X)]
  have a : ∑ p ∈ half X, weight X p = (half X).card / (2:ℝ) := by
    refine (sum_congr rfl (g:=fun _ => (1/2:ℝ)) (fun p h => ?_)).trans ?_
    · exact if_pos (mem_filter.mp h).2
    rw [sum_const,nsmul_eq_mul,mul_one_div]
  have b : ∑ p ∈ full X, weight X p = (full X).card := by
    refine (sum_congr rfl (g:=fun _ => (1:ℝ)) (fun p h => ?_)).trans ?_
    · exact if_neg (mem_filter.mp h).2
    simp
  exact (congrArg₂ (· + ·) a b).trans (add_comm _ _)

theorem split (X : ℕ) : score 0 X = ((Soft.twins X).card:ℝ)+tax X := by
  have d : Disjoint (Soft.twins X) (live X) := by
    apply disjoint_left.mpr
    intro p a b
    have h := cardFactors_apply_prime (mem_filter.mp a).2
    have e : cardFactors (p+2) = 2 := (mem_filter.mp (mem_filter.mp b).1).2
    omega
  rw [score,active_set,sum_union d,live_cost,
    sum_congr rfl (g:=fun _ => (1:ℝ)) (fun p h => (twin_mark h).2)]
  simp

#print axioms semis_size
#print axioms partition
#print axioms active_set
#print axioms live_cost
#print axioms split
end
end GapTwo.Sift

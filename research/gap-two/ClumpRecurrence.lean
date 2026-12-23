import ClumpBins

namespace GapTwo.Clump
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open Strip.Survivor.Ordinary
open Strip.Triple (Y yp yl y_top)
open Wu2004MeanValue MathlibNt.SieveTheory.LinearSieve
open GapTwo.Screen
noncomputable section

def mass (X v j n : ℕ) := volume X j (endpt v j n)
def unit (X v i : ℕ) := ∑ q ∈ window X v i, 1/(q:ℝ)

theorem mass_pos (X v j n : ℕ) : 0 ≤ mass X v j n := by
  unfold mass volume
  exact sum_nonneg fun _ _ => by positivity

theorem constant (X v n : ℕ) : mass X v 0 n ≤ 1 := by
  have h : stock X 0 (endpt v 0 n) ⊆ {1} := by
    intro m a
    obtain ⟨z,_,_,w,_⟩ := mem_filter.mp a
    rw [cardFactors_apply,List.length_eq_zero_iff] at w
    have d := Nat.prod_primeFactorsList (Nat.ne_of_gt (mem_Icc.mp z).1)
    rw [w,List.prod_nil] at d
    exact mem_singleton.mpr d.symm
  refine le_trans (sum_le_sum_of_subset_of_nonneg (f:=fun m : ℕ => 1/(m:ℝ)) h
    (fun _ _ _ => by positivity)) (by simp)

theorem charge (X v j n : ℕ) :
    (j+1:ℝ)*mass X v (j+1) n = ∑ b ∈ marks X v j n, 1/(b.1:ℝ) := by
  rw [marks,sum_sigma,mass,volume,Finset.mul_sum]
  refine sum_congr rfl (fun m a => ?_)
  obtain ⟨_,s,_,w,_⟩ := mem_filter.mp a
  simp only [sum_const,nsmul_eq_mul,sq_card s,w,Nat.cast_add,Nat.cast_one]

theorem recurse (X v j n : ℕ) :
    (j+1:ℝ)*mass X v (j+1) n ≤
      ∑ i ∈ range n, unit X v i * mass X v j (n-i) := by
  obtain ⟨k,r⟩ := action X v j n
  have inj : Set.InjOn k ↑(marks X v j n) := by
    intro b a c d z
    have t := (r b a).2
    rw [z] at t
    exact Sigma.ext (t.2.symm.trans (r c d).2.2) (heq_of_eq (t.1.symm.trans (r c d).2.1))
  rw [charge]
  refine (relocate (g:=fun b : Σ _ : ℕ, ℕ × ℕ => 1/(b.2.1:ℝ) * (1/(b.2.2:ℝ))) k
    (fun b h => (r b h).1) inj (fun b h => ?_) (fun _ _ => by positivity)).trans ?_
  · rw [←mul_div_mul_comm,one_mul,←Nat.cast_mul,(r b h).2.2]
  rw [cut,sum_sigma]
  apply sum_le_sum
  intro i a
  rw [sum_product,unit,Finset.sum_mul]
  apply le_of_eq
  apply sum_congr rfl
  intro q _
  rw [mass,volume,Finset.mul_sum]
  rfl

#print axioms mass_pos
#print axioms constant
#print axioms charge
#print axioms recurse
end
end GapTwo.Clump

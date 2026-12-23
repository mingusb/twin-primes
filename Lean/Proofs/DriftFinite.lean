module
public import TailReward

@[expose] public section


/-! The first two moments of the number of distinct small prime
divisors can be controlled at growing cutoffs. Each unordered pair
of divisors is charged to a different modulus. -/
namespace GapTwo.Drift
open Strip Strip.Survivor Finset Filter Real Classical Tail
noncomputable section

def sym (j : ℕ) (P : Finset ℕ) (f : ℕ → ℝ) :=
  ∑ S ∈ P.powersetCard j, ∏ q ∈ S, f q
def center (P : Finset ℕ) := ∑ q ∈ P, Barrier.g q

variable {P S : Finset ℕ} {X j q : ℕ}

theorem sym_step (m : q ∉ P) (j : ℕ) (f : ℕ → ℝ) :
    sym (j+1) (insert q P) f = sym (j+1) P f + f q * sym j P f := by
  have n (s : Finset ℕ) (u : s ∈ P.powersetCard j) : q ∉ s :=
    fun k => m ((mem_powersetCard.mp u).1 k)
  have d : Disjoint (P.powersetCard (j+1)) ((P.powersetCard j).image (insert q)) := by
    rw [disjoint_left]
    intro s a b
    obtain ⟨t,_,rfl⟩ := mem_image.mp b
    exact m ((mem_powersetCard.mp a).1 (mem_insert_self _ _))
  have i : Set.InjOn (fun r : Finset ℕ => insert q r) ↑(P.powersetCard j) := by
    intro s a t b h
    simpa only [erase_insert (n s a),erase_insert (n t b)] using
      congrArg (fun r : Finset ℕ => r.erase q) h
  unfold sym
  rw [powersetCard_succ_insert m,sum_union d,sum_image i,Finset.mul_sum]
  congr 1
  exact sum_congr rfl (fun s a => prod_insert (n s a))





end
end GapTwo.Drift

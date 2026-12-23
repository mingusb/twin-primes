module
public import TailReward

@[expose] public section


/-! Double the weight of an integer once for each occurrence of a
prime in P. Removing a single occurrence of q gives an exact recursion
for the total increment. The argument counts prime powers as well. -/
namespace GapTwo.Load
open Strip Strip.Survivor Finset Filter Real Tail
open ArithmeticFunction hiding log
noncomputable section


variable {P : Finset ℕ} {m n N q : ℕ}





theorem multiples (p : 0 < q) (N : ℕ) :
    (Icc 1 N).filter (fun n => q ∣ n) = (Icc 1 (N/q)).image (fun m => q*m) := by
  ext n
  simp only [mem_filter,mem_Icc,mem_image]
  constructor
  · rintro ⟨⟨l,h⟩,m,rfl⟩
    exact ⟨m,⟨Nat.pos_of_mul_pos_left l,(Nat.le_div_iff_mul_le p).mpr
      (by rwa [mul_comm])⟩,rfl⟩
  rintro ⟨m,⟨l,h⟩,rfl⟩
  exact ⟨⟨Nat.mul_pos p l,by rw [mul_comm];exact (Nat.le_div_iff_mul_le p).mp h⟩,
    ⟨m,rfl⟩⟩


end
end GapTwo.Load

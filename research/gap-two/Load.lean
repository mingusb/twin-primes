import TailReward

/-! Double the weight of an integer once for each occurrence of a
prime in P. Removing a single occurrence of q gives an exact recursion
for the total increment. The argument counts prime powers as well. -/
namespace GapTwo.Load
open Strip Strip.Survivor Finset Filter Real Tail
open ArithmeticFunction hiding log
noncomputable section

def mark (P : Finset ℕ) (n : ℕ) : ℝ :=
  (n.primeFactorsList.map fun q => if q ∈ P then (2:ℝ) else 1).prod
def mass (P : Finset ℕ) (N : ℕ) := ∑ n ∈ Icc 1 N, mark P n

variable {P : Finset ℕ} {m n N q : ℕ}

theorem nonneg (P : Finset ℕ) (n : ℕ) : 0 ≤ mark P n := by
  apply List.prod_nonneg
  intro a h
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
  split <;> norm_num

theorem mark_mul (P : Finset ℕ) (p : Nat.Prime q) (a : 0 < n) :
    mark P (q*n) = (if q ∈ P then 2 else 1) * mark P n := by
  unfold mark
  have r := (Nat.perm_primeFactorsList_mul p.ne_zero a.ne').map
    (fun t => if t ∈ P then (2:ℝ) else 1)
  rw [r.prod_eq,Nat.primeFactorsList_prime p]
  simp

theorem same (P : Finset ℕ) (a : 0 < n) (h : ¬q ∣ n) :
    mark (insert q P) n = mark P n := by
  unfold mark
  congr 1
  apply List.map_congr_left
  intro b m
  have g : b ≠ q := by
    rintro rfl
    exact h ((Nat.mem_primeFactorsList a.ne').mp m).2
  simp only [mem_insert,g,false_or]

theorem full (p : 0 < n) (odd : Odd n) (u : n ≤ N) :
    mark (Barrier.head N) n = (2:ℝ)^cardFactors n := by
  have e : (n.primeFactorsList.map fun q => if q ∈ Barrier.head (N:ℝ) then (2:ℝ) else 1) =
      n.primeFactorsList.map (fun _ => (2:ℝ)) := by
    apply List.map_congr_left
    intro q m
    obtain ⟨a,b⟩ := (Nat.mem_primeFactorsList p.ne').mp m
    have i : q ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr b)
    apply if_pos
    exact (Barrier.head_iff (Nat.cast_nonneg _)).mpr
      ⟨by have := a.two_le;omega, Nat.cast_le.mpr ((Nat.le_of_dvd p b).trans u),a⟩
  rw [mark,e,cardFactors_apply]
  simp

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

theorem recurrence (p : Nat.Prime q) (m : q ∉ P) (N : ℕ) :
    mass (insert q P) N - mass P N = 2 * mass (insert q P) (N/q) - mass P (N/q) := by
  unfold mass
  rw [←sum_sub_distrib,Finset.mul_sum,←sum_sub_distrib]
  have z : ∀ n ∈ Icc 1 N, ¬q ∣ n → mark (insert q P) n - mark P n = 0 :=
    fun _ h d => sub_eq_zero.mpr (same _ (mem_Icc.mp h).1 d)
  rw [←sum_subset (filter_subset (fun n => q ∣ n) (Icc 1 N))
    (fun n t g => z n t (fun h => g (mem_filter.mpr ⟨t,h⟩))),
    multiples p.pos, sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left p.pos h)]
  apply sum_congr rfl
  intro n h
  rw [mark_mul _ p (mem_Icc.mp h).1,mark_mul _ p (mem_Icc.mp h).1,if_pos (mem_insert_self _ _),
    if_neg m,one_mul]

#print axioms recurrence
end
end GapTwo.Load

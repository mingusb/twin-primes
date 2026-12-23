import ControlInvariants

/-! For each sufficiently large scale, compare two sets of odd numbers.
They have the same size, every monitored non-target pair in common, and
the same full histogram modulo any prescribed common period. The first
beats the mean of the other gaps. The second has no pair two apart. -/
namespace Near.Controls
open Finset
variable {j m : ℕ}

def multiples (j : ℕ) := (Icc 1 (j/8)).image (32*·)

theorem active_only {i : ℕ} (hi : i ∈ (shifts j).erase 1)
    (h : (hits (data j 2) i).Nonempty) : i ∈ multiples j := by
  obtain ⟨a,b⟩ := mem_erase.mp hi
  obtain ⟨lo,top⟩ := mem_Icc.mp b
  rw [other_eq (Or.inl rfl) (by omega) top] at h
  obtain ⟨p,hp⟩ := h
  obtain ⟨u,v⟩ := mem_filter.mp hp
  obtain ⟨x,_,c⟩ := mem_image.mp u
  obtain ⟨y,_,d⟩ := mem_image.mp v
  exact mem_image.mpr ⟨i/32,mem_Icc.mpr (by omega),by omega⟩

theorem above_mean (hj : 512 ≤ j) :
    nearby j (data j 2) ≤ (4*j-1)*(hits (data j 2) 1).card := by
  have pos : 0 < j := by omega
  have sub : multiples j ⊆ (shifts j).erase 1 := by
    intro i hi
    obtain ⟨k,h,rfl⟩ := mem_image.mp hi
    have := mem_Icc.mp h
    exact mem_erase.mpr ⟨by omega,mem_Icc.mpr (by omega)⟩
  have card : (multiples j).card ≤ j/8 := by
    apply card_image_le.trans
    rw [Nat.card_Icc,Nat.add_sub_cancel]
  have per (i : ℕ) (_ : i ∈ multiples j) : (hits (data j 2) i).card ≤ 18*copies j :=
    (card_filter_le _ _).trans (size (by decide) (by omega)).le
  rw [exact_two pos,size_marks,nearby,← sum_subset sub (by
    intro i hi outside
    exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp (mt (active_only hi) outside)))]
  apply (sum_le_card_nsmul _ _ _ per).trans
  rw [smul_eq_mul,← mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem positive (hj : 512 ≤ j) : 0 < nearby j (data j 2) := by
  have p := nonempty hj
  have w : 32 ∈ (shifts j).erase 1 :=
    mem_erase.mpr ⟨by decide,mem_Icc.mpr (by omega)⟩
  apply lt_of_lt_of_le _
    (single_le_sum (f:=fun i => (hits (data j 2) i).card) (fun _ _ => Nat.zero_le _) w)
  rw [other_eq (Or.inl rfl) (by decide) (by omega)]
  apply card_pos.mpr
  exact ⟨first j, mem_filter.mpr
    ⟨mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩,
      mem_image.mpr ⟨1,mem_range.mpr (by omega),rfl⟩⟩⟩

/-- Move an endpoint by the first even multiple of m strictly beyond 8j. -/
def offset (j m : ℕ) := 2 + 2*m*(8*j/(2*m)+1)
theorem displacement (hm : 0 < m) (hj : m ≤ j) :
    8*j < offset j m ∧ offset j m ≤ 12*j+2 ∧ offset j m%2=0 ∧
    2 ≡ offset j m [MOD m] := by
  have lo := Nat.lt_mul_div_succ (8*j) (by omega : 0 < 2*m)
  have hi := Nat.mul_div_le (8*j) (2*m)
  have v : m ∣ 2*m*(8*j/(2*m)+1) := dvd_mul_of_dvd_left (dvd_mul_left m 2) _
  have u : 0 ≡ 2*m*(8*j/(2*m)+1) [MOD m] := by simp [Nat.ModEq,Nat.mod_eq_zero_of_dvd v]
  unfold offset
  refine ⟨by omega,by rw [mul_add,mul_one]; omega,?_,by simpa using u.add_left 2⟩
  rw [mul_assoc]
  omega

structure Matched (j m : ℕ) (A B : Finset ℕ) : Prop where
  rangeA : ∀ p ∈ A, start j < p ∧ p ≤ 2^j ∧ p%2=1
  rangeB : ∀ p ∈ B, start j < p ∧ p ≤ 2^j ∧ p%2=1
  denseA : 3*2^j ≤ 8*j*A.card
  size : A.card = B.card
  marginals : ∀ a, frequency A m a = frequency B m a
  same : ∀ i, 2 ≤ i → i ≤ 4*j → hits A i = hits B i
  evidence : 0 < nearby j A ∧ nearby j A = nearby j B
  passes : nearby j A ≤ (4*j-1)*(hits A 1).card
  difference : (hits A 1).card = copies j ∧ (hits B 1).card = 0

theorem obstruction (hm : 0 < m) (hj : 512 ≤ j) (big : m ≤ j) :
    ∃ A B, Matched j m A B := by
  obtain ⟨lo,hi,even,cg⟩ := displacement hm big
  have far := And.intro lo hi
  obtain ⟨card,total,a,b⟩ := matching hj far
  exact ⟨data j 2,data j (offset j m),situated hj (by omega),situated hj ⟨hi,even⟩,
    dense hj (by decide) (by omega),card,same_residues far cg,
    fun _ => same_starts far,⟨positive hj,total⟩,above_mean hj,⟨a,b⟩⟩

/-- Any fixed list of positive moduli is covered by a single joint period.
Keeping the histogram for that period preserves joint residue information. -/
theorem any_menu (D : Finset ℕ) (pos : ∀ d ∈ D, 0 < d) :
    ∀ j ≥ max 512 (∏ d ∈ D, d), ∃ A B, Matched j (∏ d ∈ D, d) A B := by
  intro j hj
  exact obstruction (prod_pos pos) (max_le_iff.mp hj).1 (max_le_iff.mp hj).2

#print axioms obstruction
#print axioms any_menu
end Near.Controls

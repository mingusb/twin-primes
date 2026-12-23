import ChenCell

/-! Unroll the actual integer loops into a disjoint collection of
open cubes. Empty rows and the omission of cells with no certified
contribution are accounted for exactly. -/
namespace Calculator.ChenBridge.Mesh
open Calculator.ChenGrid Chambers Finset Decode
noncomputable section

theorem subtotal_sum (a b : ℕ) (f : ℕ → ℕ) :
    subtotal a f (b-a) = ∑ k ∈ Ico a b, f k := by
  have aux (n : ℕ) : subtotal a f n = ∑ k ∈ Ico a (a+n), f k := by
    induction n with
    | zero => simp [subtotal]
    | succ n ih =>
      rw [subtotal,ih,←Nat.add_assoc,Finset.sum_Ico_succ_top (Nat.le_add_right _ _)]
  rcases le_total a b with h | h
  · rw [aux,Nat.add_sub_of_le h]
  rw [Ico_eq_empty_of_le h,Nat.sub_eq_zero_of_le h,subtotal,Finset.sum_empty]

abbrev Key := Σ _ : ℕ, Σ _ : ℕ, ℕ

def span (a : Bool) (i : ℕ) := if a then 32*896/7-8*i else 4*(896-i)
def outer (a : Bool) := Ico (if a then 1 else 128 : ℕ) (if a then 128 else 224)
def middle (a : Bool) (i : ℕ) :=
  Ico ((span a i+36)/44+1) (if a then i else (896-i-1)/6)
def inner (a : Bool) (i j : ℕ) := Ico ((span a i-8*j)/36+1) j

def mesh (a : Bool) : Finset Key :=
  (outer a).sigma fun i => (middle a i).sigma fun j => inner a i j

def amount (a : Bool) (p : Key) := cell 896 p.1 p.2.1 p.2.2 a
def patch (a : Bool) := (mesh a).filter fun p => 0 < amount a p
def total (a : Bool) := if a then initialSum 896 else quotientSum 896

theorem index {p : Key} {a : Bool} (h : p ∈ patch a) :
    Index a p.1 p.2.1 p.2.2 := by
  rcases p with ⟨i,j,k⟩
  simp only [patch,mesh,mem_filter,mem_sigma,outer,middle,inner,mem_Ico] at h
  obtain ⟨⟨⟨l,r⟩,⟨_,m⟩,u,o⟩,_⟩ := h
  exact ⟨l,r,m,o,by dsimp; omega⟩

theorem row_sum (a : Bool) (i j : ℕ) :
    row 896 i j a = ∑ k ∈ inner a i j, cell 896 i j k a := by
  unfold row
  exact subtotal_sum _ _ _

theorem slab_sum (a : Bool) (i : ℕ) :
    slab 896 i a = ∑ j ∈ middle a i, row 896 i j a := by
  unfold slab
  exact subtotal_sum _ _ _

theorem patch_sum (a : Bool) : ∑ p ∈ patch a, amount a p = total a := by
  have unroll : total a = ∑ i ∈ outer a, slab 896 i a := by
    cases a <;> simp only [total,initialSum,quotientSum,outer,Bool.false_eq_true,ite_false,ite_true]
    · exact subtotal_sum (896/7) (896/4) (fun i => slab 896 i false)
    · exact subtotal_sum 1 (896/7) (fun i => slab 896 i true)
  unfold patch
  rw [sum_filter_of_ne (fun p _ h => Nat.pos_of_ne_zero h),unroll]
  simp only [mesh,sum_sigma,slab_sum,row_sum,amount]

theorem patch_credit (a : Bool) :
    ∑ p ∈ patch a, credit (amount a p) = credit (total a) := by
  unfold credit
  rw [←sum_div,←Nat.cast_sum,patch_sum]

#print axioms patch_credit
end
end Calculator.ChenBridge.Mesh

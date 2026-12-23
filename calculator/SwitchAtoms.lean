import SwitchSystem

namespace Calculator.Switching
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 3400

variable {L V W : List ℝ} {a b c s t u z r e h k : ℝ}

/-- A cap strictly below 1/2 can leave the middle group empty.
We do not need a large-sieve argument for these atoms. -/
theorem small_branch (m : Medium u z) (full : Squares L (1/2-2*z)) : Fits L u z := by
  obtain ⟨x,y,g,f⟩ := m
  have p : 0 ≤ u-z := by linarith
  have q : 0 ≤ 1/2-2*z-(u-z) := by linarith
  have v := fill (full.weaken (show 1/2-2*z ≤ u-z+(1/2-2*z-(u-z)) by linarith)) p le_rfl q
  exact ⟨_,_,_,p,le_rfl,q,v,le_rfl,by linarith,by linarith⟩

/-- The low-rank atoms need no absolute discrepancy theorem either.
Their two exponents fit in groups two and three, or in one and two. -/
theorem short_branch (m : Medium u z) (len : L.length ≤ 2)
    (h : ∀ s ∈ L, s ≤ 1/5-z) : Fits L u z := by
  obtain ⟨x,y,g,f⟩ := m
  let d := 1/5-z
  have p : 0 ≤ d := by unfold d;linarith
  have split : ∃ A B : List ℝ, L = A ++ B ∧ A.sum ≤ d ∧ B.sum ≤ d := by
    cases L with
    | nil => exact ⟨[],[],rfl,p,p⟩
    | cons a L =>
      have ha : a ≤ d := h a (by simp)
      cases L with
      | nil => exact ⟨[a],[],rfl,by simpa using ha,p⟩
      | cons b L =>
        have hb : b ≤ d := h b (by simp)
        cases L with
        | nil => exact ⟨[a],[b],rfl,by simpa using ha,by simpa using hb⟩
        | cons c L => simp at len
  obtain ⟨A,B,rfl,ha,hb⟩ := split
  by_cases u0 : u ≤ 1/5
  · have v : Packed (A++B) 0 d d := ⟨[],A,B,.rfl,le_rfl,ha,hb⟩
    exact ⟨_,_,_,le_rfl,p,p,v,by linarith,by unfold d;linarith,by unfold d;linarith⟩
  · have v : Packed (A++B) d d 0 := ⟨A,B,[],by simp,ha,hb,le_rfl⟩
    exact ⟨_,_,_,p,p,le_rfl,v,by unfold d;linarith,by unfold d;linarith,by unfold d;linarith⟩

/-- The finite conditions used in the four branches. For the delayed
branch, the first exponent is set aside and V contains the one or two
subsequent exponents with extra square guards. -/
inductive Atom (z : ℝ) : List ℝ → Prop
| short {L : List ℝ} (len : L.length ≤ 2) (size : ∀ s ∈ L, s ≤ 1/5-z) : Atom z L
| light {L : List ℝ} (full : Squares L (1/2-2*z)) : Atom z L
| fixed {L V W : List ℝ} {b e : ℝ} (d : 1/2 ≤ e) (h : e ≤ 5/8) (lo : 2*e-1 ≤ b) (hi : 3*b ≤ 2-2*e)
    (full : Squares L (e-2*z)) (perm : L.Perm (V++W)) (size : V.sum ≤ b)
    (other : Squares W (e-2*z-b)) : Atom z L
| delay {V W : List ℝ} {s t e : ℝ} (d : 1/2 ≤ e) (ht : 0 ≤ t) (h : 8*e+3*t ≤ 5) (full : Squares (s::(V++W)) (e-2*z))
    (first : s ≤ 2*e-1) (prefixFit : Squares V (1-e-2*z))
    (tailSmall : ∀ i ∈ W, i ≤ t) : Atom z (s::(V++W))

theorem pack (m : Medium u z) (atom : Atom z L) : Fits L u z := by
  cases atom with
  | short a b => exact short_branch m a b
  | light a => exact small_branch m a
  | fixed a b c d f g i j => exact fixed_branch m a b c d f g i j
  | delay a b c d f g i => exact delayed_branch m a b c d f g i

theorem smallest (z0 : 0 < z) (zt : z ≤ 1/100000) (lo : 1/12 ≤ u) (a : u ≤ s)
    (b : u ≤ t) (size : u+s+t ≤ 1+z) : Medium u z :=
  ⟨z0,zt,by linarith,by linarith⟩

theorem triple (z0 : 0 < z) (zt : z ≤ 1/100000) (lo : 1/12 ≤ u) (a : u ≤ s)
    (b : u ≤ t) (size : u+s+t ≤ 1+z) (atom : Atom z L)
    (brun : 0 ≤ r) (cap : r ≤ z/2) : CanUse (r::L) u (z/40) :=
  attach (pack (smallest z0 zt lo a b size) atom) brun cap

#print axioms triple

end
end Calculator.Switching

module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section


namespace Calculator.Switching
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 3400

variable {L V W : List ℝ} {a b c s t u z r e h k : ℝ}

/-- An exponent list, read left to right. At every entry its double,
plus the sum of earlier entries, fits within the physical cap. -/
def Squares : List ℝ → ℝ → Prop
  | [], a => 0 ≤ a
  | s :: L, a => 0 ≤ s ∧ 2*s ≤ a ∧ Squares L (a-s)

theorem Squares.weaken (g : Squares L a) (h : a ≤ b) : Squares L b := by
  induction L generalizing a b with
  | nil => exact le_trans g h
  | cons s L ih =>
    rw [Squares] at g ⊢
    exact ⟨g.1,g.2.1.trans h,ih g.2.2 (by linarith)⟩

/-- Every occurrence is used once. Enough even if two entries have
identical sizes. Products are represented by sums of their logarithms. -/
def Packed (L : List ℝ) (a b c : ℝ) :=
  ∃ A B C : List ℝ, L.Perm (A ++ B ++ C) ∧ A.sum ≤ a ∧ B.sum ≤ b ∧ C.sum ≤ c

theorem empty (f : 0 ≤ a) (g : 0 ≤ b) (i : 0 ≤ c) : Packed [] a b c :=
  ⟨[],[],[],.rfl,f,g,i⟩

theorem Packed.cap (d : Packed L a b c) (f : a ≤ t) (g : b ≤ u) (i : c ≤ z) : Packed L t u z := by
  obtain ⟨A,B,C,p,q,r,w⟩ := d
  exact ⟨A,B,C,p,q.trans f,r.trans g,w.trans i⟩

theorem Packed.left (v : Packed L (a-s) b c) : Packed (s::L) a b c := by
  obtain ⟨A,B,C,p,q,r,w⟩ := v
  exact ⟨s::A,B,C,p.cons _, by rw [List.sum_cons];linarith,r,w⟩

theorem Packed.middle (v : Packed L a (b-s) c) : Packed (s::L) a b c := by
  obtain ⟨A,B,C,p,q,r,w⟩ := v
  refine ⟨A,s::B,C,?_,q,by rw [List.sum_cons];linarith,w⟩
  exact (p.cons _).trans (List.perm_middle.symm.append_right _)

theorem Packed.right (v : Packed L a b (c-s)) : Packed (s::L) a b c := by
  obtain ⟨A,B,C,p,q,r,w⟩ := v
  exact ⟨A,B,s::C,(p.cons _).trans List.perm_middle.symm,q,r,by rw [List.sum_cons];linarith⟩

theorem fill (v : Squares L (a+c)) (f : 0 ≤ a) (g : 0 ≤ b) (i : 0 ≤ c) : Packed L a b c := by
  induction L generalizing a c with
  | nil => exact empty f g i
  | cons s L ih =>
    rw [Squares] at v
    by_cases y : s ≤ a
    · apply Packed.left
      exact ih (v.2.2.weaken (by linarith)) (by linarith) i
    · apply Packed.right
      exact ih (v.2.2.weaken (by linarith)) f (by linarith [v.2.1])

theorem fillAB (v : Squares L (a+b)) (f : 0 ≤ a) (g : 0 ≤ b) : Packed L a b 0 := by
  obtain ⟨A,B,C,p,q,r,w⟩ := fill v f (show 0 ≤ (0:ℝ) from le_rfl) g
  refine ⟨A++B,C,[],?_,?_,w,le_rfl⟩
  · simpa using p
  · rw [List.sum_append]; linarith

theorem selected (perm : L.Perm (V++W)) (q : Squares W (a+c)) (t : V.sum ≤ b)
    (f : 0 ≤ a) (i : 0 ≤ c) : Packed L a b c := by
  obtain ⟨A,B,C,p,y,w,r⟩ := fill q f (show 0 ≤ (0:ℝ) from le_rfl) i
  refine ⟨A++B,V,C,?_,by rw [List.sum_append]; linarith,t,r⟩
  apply perm.trans
  have m := p.append_left V
  rw [← List.append_assoc] at m
  exact m.trans (List.perm_append_comm.append_right C)
#print axioms selected

end
end Calculator.Switching

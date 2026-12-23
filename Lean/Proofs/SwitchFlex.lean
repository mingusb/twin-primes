module
public import SwitchSplit

@[expose] public section


namespace Calculator.Switching
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 3400

variable {L V W : List ℝ} {a b c s t u z r e h k : ℝ}

/-! The delayed branch of Wei's packing argument. The variable b is
the remaining exponent in the middle group. A failed slot transfers
just the missing amount from the third capacity, once. -/

def Flex (L : List ℝ) (a b c t : ℝ) :=
  ∃ x : ℝ, 0 ≤ x ∧ x ≤ t ∧ x ≤ c ∧ Packed L a (b+x) (c-x)

theorem flexible (h : 0 ≤ t) (v : Squares L (a+b+c)) (small : ∀ x ∈ L, x ≤ t)
    (fa : 0 ≤ a) (fb : 0 ≤ b) (fc : 0 ≤ c) : Flex L a b c t := by
  induction L generalizing a b c with
  | nil => exact ⟨0,le_rfl,h,fc,empty fa (by linarith) (by linarith)⟩
  | cons s L ih =>
    rw [Squares] at v
    have k : s ≤ t := small s (by simp)
    have j : ∀ x ∈ L, x ≤ t := fun x y => small x (List.mem_cons_of_mem s y)
    by_cases r : s ≤ a
    · obtain ⟨x,d,e,f,z⟩ := ih (a:=a-s) (b:=b) (c:=c)
        (v.2.2.weaken (by linarith)) j (by linarith) fb fc
      exact ⟨x,d,e,f,z.left⟩
    by_cases i : s ≤ b
    · obtain ⟨x,d,e,f,z⟩ := ih (a:=a) (b:=b-s) (c:=c)
        (v.2.2.weaken (by linarith)) j fa (by linarith) fc
      refine ⟨x,d,e,f,Packed.middle ?_⟩
      exact z.cap le_rfl (by linarith) le_rfl
    by_cases y : s ≤ c
    · obtain ⟨x,d,e,f,z⟩ := ih (a:=a) (b:=b) (c:=c-s)
        (v.2.2.weaken (by linarith)) j fa fb (by linarith)
      refine ⟨x,d,e,by linarith [v.1],Packed.right ?_⟩
      exact z.cap le_rfl le_rfl (by linarith)
    · have f : s-b ≤ c := by linarith [v.2.1]
      refine ⟨s-b,by linarith,by linarith,f,Packed.middle ?_⟩
      exact fill (v.2.2.weaken (by linarith)) fa (by linarith) (by linarith)

/-- A short fixed prefix goes into groups one and three before the
flexible algorithm starts. Only this prefix needs extra square guards. -/
theorem head_start (h : 0 ≤ t) (v : Squares (V++W) (a+b+c))
    (early : Squares V (a+c)) (small : ∀ x ∈ W, x ≤ t)
    (fa : 0 ≤ a) (fb : 0 ≤ b) (fc : 0 ≤ c) : Flex (V++W) a b c t := by
  induction V generalizing a c with
  | nil => exact flexible h v small fa fb fc
  | cons s L ih =>
    rw [List.cons_append,Squares] at v
    rw [Squares] at early
    rw [List.cons_append]
    by_cases r : s ≤ a
    · obtain ⟨x,d,e,f,z⟩ := ih (a:=a-s) (c:=c)
        (v.2.2.weaken (by linarith)) (early.2.2.weaken (by linarith)) (by linarith) fc
      exact ⟨x,d,e,f,z.left⟩
    · obtain ⟨x,d,e,f,z⟩ := ih (a:=a) (c:=c-s)
        (v.2.2.weaken (by linarith)) (early.2.2.weaken (by linarith)) fa (by linarith [early.2.1])
      refine ⟨x,d,e,by linarith [early.1],Packed.right ?_⟩
      exact z.cap le_rfl le_rfl (by linarith)

theorem delayed (h : 0 ≤ t) (v : Squares (s::(V++W)) (a+b+c))
    (first : s ≤ b) (early : Squares V (a+c)) (small : ∀ x ∈ W, x ≤ t)
    (fa : 0 ≤ a) (fc : 0 ≤ c) : Flex (s::(V++W)) a b c t := by
  rw [Squares] at v
  obtain ⟨x,d,e,f,z⟩ := head_start (b:=b-s) h (v.2.2.weaken (by linarith)) early small
    fa (by linarith) fc
  refine ⟨x,d,e,f,Packed.middle ?_⟩
  exact z.cap le_rfl (by linarith) le_rfl

#print axioms flexible
#print axioms delayed

end
end Calculator.Switching

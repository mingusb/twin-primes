module
public import GroupWalls

@[expose] public section


namespace Calculator.GroupPrice
open Calculator.Cone MeasureTheory Set
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

namespace Tag
@[simp] theorem eval_first (x : V 3) : eval first x = x 0 := by simp [eval,first]
@[simp] theorem eval_second (x : V 3) : eval second x = x 1 := by simp [eval,second]
@[simp] theorem eval_third (x : V 3) : eval third x = x 2 := by simp [eval,third]
@[simp] theorem eval_last (x : V 3) : eval last x = rest x := by simp [eval,last]

def slot (i : ℕ) (x : ℝ) := bound i < 100000*x ∧ 100000*x < bound (i+1)
theorem mem_slot (p : Row) (i : ℕ) (x : V 3) :
    (∀ q ∈ bin p i, 0 < eval q x) ↔ slot i (eval p x) := by
  simp [slot,bin]

theorem mem {g : Tag} {x : V 3} : x ∈ g.chamber ↔
    x 0 < x 1 ∧ x 1 < x 2 ∧ x 2 < rest x ∧ slot g.a (x 0) ∧ slot g.b (x 1) ∧
    slot g.c (x 2) ∧ slot 4 (rest x) := by
  simp only [chamber,Set.mem_ofPred_eq,walls,List.forall_mem_append,mem_slot,eval_first,
    eval_second,eval_third,eval_last]
  simp [sub_eq_add_neg,← sub_pos]
  tauto

theorem lower (i : ℕ) : 12313 ≤ bound i := by
  rcases i with _|_|_|_|_|i <;> norm_num [bound]

theorem slot_positive {i : ℕ} {t : ℝ} (ht : slot i t) : 1/10 ≤ t := by
  have a : (12313:ℝ) ≤ bound i := by exact_mod_cast lower i
  linarith only [ht.1,a]

theorem bound_mono : Monotone bound := by
  apply monotone_nat_of_le_succ
  intro i
  rcases i with _|_|_|_|_|i <;> norm_num [bound]

theorem unique {i j : ℕ} {t : ℝ} (a : slot i t) (b : slot j t) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · have v : (bound (i+1):ℝ) ≤ bound j := by exact_mod_cast bound_mono h
    exact False.elim ((a.2.trans_le v).asymm b.1)
  · exact h
  · have v : (bound (j+1):ℝ) ≤ bound i := by exact_mod_cast bound_mono h
    exact False.elim ((b.2.trans_le v).asymm a.1)

theorem disjoint {g h : Tag} (d : g ≠ h) : Disjoint g.chamber h.chamber := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨_,_,_,a,b,c,_⟩ := mem.mp hx
  obtain ⟨_,_,_,p,q,r,_⟩ := mem.mp hy
  apply d
  cases g
  cases h
  congr 1
  · exact unique a p
  · exact unique b q
  · exact unique c r
end Tag

def room := Icc (fun _ : Fin 3 => (1:ℝ)/10) (fun _ => (1:ℝ)) ∩ {x | 1/10 ≤ rest x}

theorem in_room (g : Tag) : g.chamber ⊆ room := by
  intro x hx
  obtain ⟨a,b,c,u,v,w,z⟩ := Tag.mem.mp hx
  have p := Tag.slot_positive u
  have q := Tag.slot_positive v
  have r := Tag.slot_positive w
  have d := Tag.slot_positive z
  refine ⟨⟨?_,?_⟩,d⟩
  · intro i
    fin_cases i <;> first | exact p | exact q | exact r
  · have y : rest x < 1 := by unfold rest; linarith
    intro i
    fin_cases i <;> change x _ ≤ 1 <;> norm_num <;> linarith

theorem compact_room : IsCompact room :=
  isCompact_Icc.inter_right (isClosed_le continuous_const (by unfold rest; fun_prop))

end
end Calculator.GroupPrice

module
public import FanLots

@[expose] public section


namespace Calculator.Fan
open PrimeWindows.Regions
set_option maxHeartbeats 1300000

open Calculator.Cone
noncomputable section


open Set MeasureTheory

def part (x : V 5) := x 0+x 1+x 2+x 3
def rest (x : V 5) := 1-part x-x 4
def threshold (x : V 5) := part x + (539/500)*x 1

structure Mark (three : Bool) (x : V 5) : Prop where
  a : 1/12 < x 0
  b : x 0 < x 1
  c : x 1 < x 2
  d : x 2 < 5/36
  e : 5/36 < x 3
  f : x 3 < 2/7
  g : x 2 + x 3 < 17/42
  h : 2/7 < rest x
  i : rest x < 1/3
  j : if three then 5/36 < x 4 ∧ x 4 < x 3 else x 1 < x 4 ∧ x 4 < x 2

def cut (x : V 5) : ℕ → Prop
  | 0 => x 3 < 1/4 ∧ 1/4 < x 1+x 2 ∧ 19/32 < threshold x ∧
      (1+x 3)/2 < threshold x ∧ 1-3*(x 1+x 2)/2 < threshold x
  | 1 => x 3 < 1/4 ∧ x 1+x 2 < 1/4 ∧ 1/4 < x 1+x 3 ∧ 19/32 < threshold x ∧
      (1+x 3)/2 < threshold x ∧ (1+x 1+x 2)/2 < threshold x ∧ 1-3*(x 1+x 3)/2 < threshold x
  | _ => 1/4 < x 3 ∧ 1-3*x 3/2 < threshold x

theorem parse {t : Bool} {b : ℕ} {x : V 5} (h : x ∈ lot t b) : Mark t x ∧ cut x b := by
  simp only [lot,mem_ofPred_eq,forms,List.forall_mem_append] at h
  obtain ⟨⟨h,k⟩,p⟩ := h
  constructor
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true] at h
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals try unfold rest part
    all_goals try linarith only [h]
    cases t <;> simp at k ⊢ <;> constructor <;> linarith
  · match b with
    | 0 | 1 | _+2 =>
      simp only [cut,threshold,part,List.forall_mem_cons,List.not_mem_nil,false_implies,
        forall_const,and_true] at p ⊢
      repeat' first | apply And.intro | linarith only [p]

def room : Set (V 5) := Icc (fun _ => 1/12) (fun _ => 1) ∩ {x | ∑ i, x i ≤ 5/7}
theorem inside_room {t : Bool} {x : V 5} (m : Mark t x) : x ∈ room := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j⟩ := m
  unfold rest part at h
  have v : 1/12 < x 4 ∧ x 4 < 1 := by split at j <;> constructor <;> linarith
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro k; fin_cases k <;> simp <;> linarith
  · intro k; fin_cases k <;> simp <;> linarith
  · simp only [mem_ofPred_eq,Fin.sum_univ_succ]
    norm_num
    linarith

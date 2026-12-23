module
public import CancelLots

@[expose] public section


namespace Calculator.Added
open PrimeWindows.Regions Calculator.Cone Calculator.Fan
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 2000000


structure Marker (t : ℕ) (x : V 5) : Prop where
  a : 1/12 < x 0
  b : x 0 < x 1
  c : x 1 < x 2
  d : x 2 < 5/36
  e : 5/36 < x 3
  f : x 3 < 2/7
  g : x 2 + x 3 < 17/42
  edge : if t = 5 then 2/7 < rest x ∧ rest x < 1/3 else
    x 3 < rest x ∧ rest x < 2/7
  sign : if t = 3 then 5/36 < x 4 ∧ x 4 < x 3 else x 2 < x 4 ∧ x 4 < 5/36
  spare : if t = 5 then 17/42 < x 4 + x 3 else 17/42 < x 1 + rest x

theorem parse {t b : ℕ} {x : V 5} (h : x ∈ lot t b) : Marker t x ∧ cut x b := by
  simp only [lot,mem_ofPred_eq,forms,List.forall_mem_append,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h,e⟩,k⟩,p⟩,a⟩ := h
  constructor
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true] at h a
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals try linarith only [h]
    · by_cases w : t = 5 <;> simp [w,rest,part] at e ⊢ <;> constructor <;> linarith only [e]
    · by_cases w : t = 3 <;> simp [w] at k ⊢ <;> constructor <;> linarith only [k]
    · by_cases w : t = 5 <;> simp [w,rest,part] at a ⊢ <;> linarith only [a]
  · match b with
    | 0 | 1 | _+2 =>
      simp only [cut,threshold,part,List.forall_mem_cons,List.not_mem_nil,false_implies,
        forall_const,and_true] at p ⊢
      repeat' first | apply And.intro | linarith only [p]

theorem place (t b : ℕ) : lot t b ⊆ Offset.vault := by
  intro x h
  obtain ⟨a,q,c,d,e,f,g,j,k,u⟩ := (parse h).1
  have hj : 1/12 < rest x := by split at j <;> linarith
  unfold rest part at hj
  have v : 1/12 < x 4 ∧ x 4 < 1 := by split at k <;> constructor <;> linarith
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i; fin_cases i <;> simp <;> linarith
  · intro i; fin_cases i <;> simp <;> linarith
  · simp only [mem_ofPred_eq,Fin.sum_univ_succ]
    norm_num
    linarith

theorem paid {t b L : ℕ} {ps : List Point} {cs : List Cell}
    (h : Offset.Passed (Cancel.support t b) L ps cs) :
    (amount L ps cs : ℝ)/(scale:ℝ) ≤ ∫ x in lot t b, price x :=
  Offset.value h (affineCut _ _ h.height) (open_lot t b).measurableSet
    (fun _ hx => inlot h.height hx) (place t b)

module
public import DisjointPack
public import FanBox

@[expose] public section


namespace Calculator.Fan
open PrimeWindows.Regions
set_option maxHeartbeats 1300000

open Calculator.Cone
noncomputable section


open Set MeasureTheory

theorem compact : IsCompact room := by
  apply isCompact_Icc.inter_right
  exact isClosed_le (by fun_prop) continuous_const

theorem healthy {x : V 5} (h : x ∈ room) (k : Fin 6) : 0 < bary x k := by
  cases k using Fin.cases with
  | zero =>
    simp only [bary,put,Fin.cons_zero]
    have e : ∑ i, x i ≤ 5/7 := h.2
    linarith
  | succ k =>
    simp only [bary,put,Fin.cons_succ]
    exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/12) (h.1.1 k)

theorem full : IntegrableOn mass room volume := by
  have p : ContinuousOn mass room := by
    change ContinuousOn (fun x => 1/(∏ i, bary x i)) room
    apply continuousOn_const.div
    · apply Continuous.continuousOn
      apply continuous_finsetProd (f := fun (i:Fin 6) (x:V 5) => bary x i) Finset.univ
      intro i _
      cases i using Fin.cases with
      | zero => simp only [bary,put,Fin.cons_zero]; fun_prop
      | succ i => simp only [bary,put,Fin.cons_succ]; fun_prop
    · exact fun _ hx => (Finset.prod_pos (s:=Finset.univ) fun i _ => healthy hx i).ne'
  exact p.integrableOn_compact compact

theorem paid : IntegrableOn price room volume := full.const_mul _
theorem earned (x : V 5) (h : x ∈ room) : 0 ≤ price x := by
  have p : 0 < ∏ i, bary x i := Finset.prod_pos fun i _ => healthy h i
  unfold price mass value
  positivity

theorem place (t : Bool) (b : ℕ) : lot t b ⊆ room := fun _ h => inside_room (parse h).1

theorem value_lot {t : Bool} {b L : ℕ} {ps : List Point} {cs : List Cell}
    (h : Passed t b L ps cs) :
    (amount L ps cs : ℝ)/(scale:ℝ) ≤ ∫ x in lot t b, price x := by
  have sub (c : Cell) (hc : c ∈ cs) : cell (system L ps c) ⊆ lot t b :=
    fun _ p => inlot h.height (subset h.toRules hc p)
  refine Calculator.disjoint_pack (μ:=volume) (fun c => cell (system L ps c))
    (fun c => credit L (points ps c)) _ price cs (lot t b) (open_lot t b).measurableSet
    (paid.mono_set (place t b)) (fun x hx => earned x (place t b hx))
    (pairwise h.toRules) sub ?_
  intro c hc
  have a := h.price c hc
  rw [repr ps (h.size _ hc)] at a ⊢
  exact piece h.height a (full.mono_set ((sub c hc).trans (place t b)))

module
public import CutChart

@[expose] public section


namespace Calculator.Offset
open PrimeWindows.Regions Calculator.Cone Calculator.Fan
open MeasureTheory Set
noncomputable section
set_option maxHeartbeats 2000000


def vault : Set (V 5) := Icc (fun _ => 1/12) (fun _ => 1) ∩ {x | ∑ i, x i ≤ 11/12}
theorem vault_compact : IsCompact vault := by
  apply isCompact_Icc.inter_right
  exact isClosed_le (by fun_prop) continuous_const

theorem sound_at {x : V 5} (h : x ∈ vault) (k : Fin 6) : 0 < bary x k := by
  cases k using Fin.cases with
  | zero =>
    simp only [bary,put,Fin.cons_zero]
    have e : ∑ i, x i ≤ 11/12 := h.2
    linarith
  | succ k =>
    simp only [bary,put,Fin.cons_succ]
    exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/12) (h.1.1 k)

theorem funded : IntegrableOn mass vault volume := by
  have p : ContinuousOn mass vault := by
    change ContinuousOn (fun x => 1/(∏ i, bary x i)) vault
    apply continuousOn_const.div
    · apply Continuous.continuousOn
      apply continuous_finsetProd (f := fun (i:Fin 6) (x:V 5) => bary x i) Finset.univ
      intro i _
      cases i using Fin.cases with
      | zero => simp only [bary,put,Fin.cons_zero]; fun_prop
      | succ i => simp only [bary,put,Fin.cons_succ]; fun_prop
    · exact fun _ hx => (Finset.prod_pos (s:=Finset.univ) fun i _ => sound_at hx i).ne'
  exact p.integrableOn_compact vault_compact

theorem payable : IntegrableOn price vault volume := funded.const_mul _
theorem profitable (x : V 5) (h : x ∈ vault) : 0 ≤ price x := by
  have p : 0 < ∏ i, bary x i := Finset.prod_pos fun i _ => sound_at h i
  unfold price mass value
  positivity


theorem value {q : Faces} {L : ℕ} {ps : List Point} {cs : List Cell}
    (h : Passed q L ps cs) (M : Chart q L) {lot : Set (V 5)} (ms : MeasurableSet lot)
    (fits : ∀ x, (∀ k, 0 < M.facet x k) → x ∈ lot) (cost : lot ⊆ vault) :
    (amount L ps cs : ℝ)/(scale:ℝ) ≤ ∫ x in lot, price x := by
  have sub (c : Cell) (hc : c ∈ cs) : cell (system L ps c) ⊆ lot :=
    fun x p => fits x (subset M h.toRules hc p)
  refine Calculator.disjoint_pack (μ:=volume) (fun c => cell (system L ps c))
    (fun c => credit L (points ps c)) _ price cs lot ms
    (payable.mono_set cost) (fun x hx => profitable x (cost hx))
    (pairwise M h.toRules) sub ?_
  intro c hc
  have a := h.price c hc
  rw [repr ps (h.size _ hc)] at a ⊢
  exact piece h.height a (funded.mono_set ((sub c hc).trans cost))

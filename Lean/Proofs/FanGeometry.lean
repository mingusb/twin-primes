module
public import FanReal

@[expose] public section


namespace Calculator.Fan
open PrimeWindows.Regions
set_option maxHeartbeats 1300000

open Calculator.Cone
noncomputable section


open Set

abbrev Sheet (three : Bool) (b L : ℕ) (ps : List Point) :=
  (records three b L ps).map tight

def interior (three : Bool) (b L : ℕ) : Set (V 5) :=
  {x | ∀ k, 0 < slack three b L x k}

structure Rules (three : Bool) (b L : ℕ) (ps : List Point) (cs : List Cell) : Prop where
  height : 0 < L
  walls : ∀ r ∈ records three b L ps, ∀ t ∈ r, 0 ≤ t
  valid : ∀ c ∈ cs, ∀ i ∈ c, i < ps.length
  nested : ∀ c ∈ cs, inside (Sheet three b L ps) c
  ordered : cs.Pairwise (cmp (Sheet three b L ps))
  size : ∀ c ∈ cs, c.length = 6
  full : ∀ c ∈ cs, code (Sheet three b L ps) c = 0

variable {three : Bool} {b L : ℕ} {ps : List Point} {cs : List Cell}
theorem rules (l : 0 < L) (p : shape L (Switch.support three b) ps cs = true)
    (h : ∀ c ∈ cs, c.length = 6 ∧ code (Sheet three b L ps) c = 0) :
    Rules three b L ps cs := by
  simp only [shape,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at p
  exact ⟨l,p.1.1,fun c hc => (p.1.2 c hc).1,fun c hc => (p.1.2 c hc).2,
    order p.2,fun c hc => (h c hc).1,fun c hc => (h c hc).2⟩

theorem located (a : Rules three b L ps cs) {c : Cell} (hc : c ∈ cs) {x : V 5}
    (hx : x ∈ cell (system L ps c)) : inCone (Sheet three b L ps)
      (entry (records three b L ps)) c (slack three b L x) := by
  obtain ⟨v,hv,rfl⟩ := hx
  have u := weighted (present a.walls) 6 (a.size c hc) (bary v) (weights_pos hv)
  have hi (i : Fin 6) : index c i < ps.length := by
    apply a.valid c hc
    have p : i.val < c.length := by rw [a.size c hc]; exact i.isLt
    rw [index,List.getElem?_eq_getElem p]
    exact List.getElem_mem p
  refine Eq.mp (congrArg (inCone (Sheet three b L ps) (entry (records three b L ps)) c) ?_) u
  funext k
  rw [show slack three b L (vector (system L ps c) v) k =
      mix (fun i => slack three b L (system L ps c i) k) v from lin three b L k _ _]
  exact Finset.sum_congr rfl fun i _ => congrArg ((bary v i)*·) (record a.height (hi i) _ _ _)

theorem subset (a : Rules three b L ps cs) {c : Cell} (hc : c ∈ cs) :
    cell (system L ps c) ⊆ interior three b L := by
  intro x hx
  exact visible (located a hc hx) (by have := a.size c hc; grind) (a.full c hc)

theorem pairwise (a : Rules three b L ps cs) :
    cs.Pairwise (fun u v => Disjoint (cell (system L ps u)) (cell (system L ps v))) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj e
  have l := List.pairwise_iff_getElem.mp a.ordered i j hi hj e
  have u := List.getElem_mem hi
  have v := List.getElem_mem hj
  exact disjoint_left.mpr fun _ p q => separate l ((a.size _ u).trans (a.size _ v).symm)
    (a.nested _ u) (a.nested _ v) (located a u p) (located a v q)

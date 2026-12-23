module
public import FanPack

@[expose] public section


/-! A certificate for any list of affine cuts on the six-factor simplex. -/
namespace Calculator.Offset
open PrimeWindows.Regions Calculator.Cone Calculator.Fan
open Set
noncomputable section
set_option maxHeartbeats 2000000


abbrev Faces := ℤ → Point → List ℤ
def records (q : Faces) (L : ℕ) (ps : List Point) := ps.map (q L)
abbrev Sheet (q : Faces) (L : ℕ) (ps : List Point) := (records q L ps).map tight

structure Chart (q : Faces) (L : ℕ) where
  facet : V 5 → Slack
  linear : ∀ k, flat (fun x => facet x k)
  exactAt : ∀ j p, facet (xy L p) j = ((q L p)[j]?.getD 1 : ℤ)

theorem record {q : Faces} {L : ℕ} {ps : List Point} {j : ℕ} (hj : j < ps.length)
    (M : Chart q L) (k : ℕ) :
    entry (records q L ps) j k = M.facet (xy L (vertex ps j)) k := by
  unfold records entry vertex
  rw [M.exactAt,List.getElem?_map,List.getElem?_eq_getElem hj]
  rfl

structure Rules (q : Faces) (L : ℕ) (ps : List Point) (cs : List Cell) : Prop where
  height : 0 < L
  walls : ∀ r ∈ records q L ps, ∀ t ∈ r, 0 ≤ t
  valid : ∀ c ∈ cs, ∀ i ∈ c, i < ps.length
  nested : ∀ c ∈ cs, inside (Sheet q L ps) c
  ordered : cs.Pairwise (cmp (Sheet q L ps))
  size : ∀ c ∈ cs, c.length = 6
  full : ∀ c ∈ cs, code (Sheet q L ps) c = 0

variable {q : Faces} {L : ℕ} {ps : List Point} {cs : List Cell}
theorem rules (l : 0 < L) (p : shape L q ps cs = true)
    (h : ∀ c ∈ cs, c.length = 6 ∧ code (Sheet q L ps) c = 0) :
    Rules q L ps cs := by
  simp only [shape,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at p
  exact ⟨l,p.1.1,fun c hc => (p.1.2 c hc).1,fun c hc => (p.1.2 c hc).2,
    order p.2,fun c hc => (h c hc).1,fun c hc => (h c hc).2⟩

theorem located (M : Chart q L) (a : Rules q L ps cs) {c : Cell} (hc : c ∈ cs) {x : V 5}
    (hx : x ∈ cell (system L ps c)) : inCone (Sheet q L ps)
      (entry (records q L ps)) c (M.facet x) := by
  obtain ⟨v,hv,rfl⟩ := hx
  have u := Fan.weighted (present a.walls) 6 (a.size c hc) (bary v) (weights_pos hv)
  have hi (i : Fin 6) : index c i < ps.length := by
    apply a.valid c hc
    have p : i.val < c.length := by rw [a.size c hc]; exact i.isLt
    rw [index,List.getElem?_eq_getElem p]
    exact List.getElem_mem p
  refine Eq.mp (congrArg (inCone (Sheet q L ps) (entry (records q L ps)) c) ?_) u
  funext k
  rw [show M.facet (vector (system L ps c) v) k =
      mix (fun i => M.facet (system L ps c i) k) v from M.linear k _ _]
  exact Finset.sum_congr rfl fun i _ => congrArg ((bary v i)*·) (record (hi i) M _)

theorem subset (M : Chart q L) (a : Rules q L ps cs) {c : Cell} (hc : c ∈ cs) :
    cell (system L ps c) ⊆ {x | ∀ k, 0 < M.facet x k} := by
  intro x hx
  exact visible (located M a hc hx) (by have := a.size c hc; grind) (a.full c hc)

theorem pairwise (M : Chart q L) (a : Rules q L ps cs) :
    cs.Pairwise (fun u v => Disjoint (cell (system L ps u)) (cell (system L ps v))) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj e
  have l := List.pairwise_iff_getElem.mp a.ordered i j hi hj e
  have u := List.getElem_mem hi
  have v := List.getElem_mem hj
  exact disjoint_left.mpr fun _ p q => separate l ((a.size _ u).trans (a.size _ v).symm)
    (a.nested _ u) (a.nested _ v) (located M a u p) (located M a v q)

def test (q : Faces) (L : ℕ) (ps : List Point) (cs : List Cell) : Bool :=
  cs.all fun c => decide (c.length = 6 ∧ code (Sheet q L ps) c = 0) &&
      regular L (points ps c)

structure Passed (q : Faces) (L : ℕ) (ps : List Point) (cs : List Cell)
    : Prop extends Rules q L ps cs where
  price : ∀ c ∈ cs, regular L (points ps c) = true

theorem passed {q : Faces} {L : ℕ} {ps : List Point} {cs : List Cell} (l : 0 < L)
    (p : shape L q ps cs = true) (t : test q L ps cs = true) :
    Passed q L ps cs := by
  simp only [test,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] at t
  exact ⟨rules l p (fun c h => (t c h).1),fun c h => (t c h).2⟩

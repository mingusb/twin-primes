module
public import FanRaw

@[expose] public section


namespace Calculator.Fan
open PrimeWindows.Regions
set_option maxHeartbeats 1300000

open Calculator.Cone
noncomputable section


def good (L : ℕ) (p : Point) : Prop :=
  0 < p.a ∧ 0 < p.b ∧ 0 < p.c ∧ 0 < p.d ∧ 0 < p.e ∧ p.a+p.b+p.c+p.d+p.e < L
instance (L : ℕ) (p : Point) : Decidable (good L p) := by unfold good; infer_instance

def regular (L : ℕ) : List Point → Bool
  | [p,q,r,s,t,u] => decide (0 < det5 (shift q p) (shift r p) (shift s p) (shift t p)
                                    (shift u p)) && [p,q,r,s,t,u].all (fun i => decide (good L i))
  | _ => false

def test (three : Bool) (b L : ℕ) (ps : List Point) (cs : List Cell) : Bool :=
  cs.all fun c => decide (c.length = 6 ∧ code (Sheet three b L ps) c = 0) &&
      regular L (points ps c)

structure Passed (three : Bool) (b L : ℕ) (ps : List Point) (cs : List Cell)
    : Prop extends Rules three b L ps cs where
  price : ∀ c ∈ cs, regular L (points ps c) = true

theorem passed {three : Bool} {b L : ℕ} {ps : List Point} {cs : List Cell} (l : 0 < L)
    (p : shape L (Switch.support three b) ps cs = true) (t : test three b L ps cs = true) :
    Passed three b L ps cs := by
  simp only [test,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] at t
  exact ⟨rules l p (fun c h => (t c h).1),fun c h => (t c h).2⟩

theorem repr {c : Cell} (ps : List Point) (len : c.length = 6) :
    points ps c = List.ofFn (vertices ps c) := by
  apply List.ext_getElem
  · simp [points,len]
  intro i hi hj
  have p : i < c.length := by simpa [points] using hi
  simp only [points,List.getElem_map,List.getElem_ofFn,vertices,index,
    List.getElem?_eq_getElem p,Option.getD_some]

theorem six {α : Type} (p : Fin 6 → α) : List.ofFn p = [p 0,p 1,p 2,p 3,p 4,p 5] := rfl

theorem rigid {L : ℕ} {p : Fin 6 → Point} (a : regular L (List.ofFn p) = true) :
    (∀ i, good L (p i)) ∧ 0 < det5 (shift (p 1) (p 0)) (shift (p 2) (p 0))
      (shift (p 3) (p 0)) (shift (p 4) (p 0)) (shift (p 5) (p 0)) := by
  rw [six,regular,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at a
  refine ⟨fun i => of_decide_eq_true (a.2 _ ?_),a.1⟩
  rw [← six]
  exact List.mem_ofFn.mpr ⟨i,rfl⟩

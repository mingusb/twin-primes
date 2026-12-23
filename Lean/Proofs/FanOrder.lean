module
public import ConeChart
public import SwitchCells

@[expose] public section


namespace Calculator.Fan
open PrimeWindows.Regions
set_option maxHeartbeats 1300000


def mask (m : List ℕ) (i : ℕ) := m[i]?.getD 0
def code (m : List ℕ) (c : Cell) := common (c.map (mask m))
def inside (m : List ℕ) (c : Cell) := nested (c.map (mask m)) = true
def cmp (m : List ℕ) (a b : Cell) := before m a b = true

theorem sorted {m : List ℕ} {i j : ℕ} {v w : Cell} :
    cmp m (i::v) (j::w) ↔ i=j ∧ (code m v < code m w ∨ (code m v=code m w ∧ cmp m v w)) := by
  simp only [cmp,before,code,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
  rfl

theorem trans {m : List ℕ} {a b c : Cell} (l : cmp m a b) (h : cmp m b c) : cmp m a c := by
  induction a generalizing b c with
  | nil => simp [cmp,before] at l
  | cons i v ih =>
    match b,c with
    | [],_ => simp [cmp,before] at l
    | _::_,[] => simp [cmp,before] at h
    | _::w,_::z =>
      obtain ⟨rfl,e⟩ := sorted.mp l
      obtain ⟨rfl,t⟩ := sorted.mp h
      apply sorted.mpr
      refine ⟨rfl,?_⟩
      rcases e with e|⟨e,f⟩ <;> rcases t with t|⟨t,g⟩
      · exact Or.inl (e.trans t)
      · exact Or.inl (e.trans_eq t)
      · exact Or.inl (e.trans_lt t)
      exact Or.inr ⟨e.trans t,ih f g⟩

theorem order {m : List ℕ} {cs : List Cell} (o : ordered m cs = true) :
    cs.Pairwise (cmp m) := by
  induction cs with
  | nil => exact .nil
  | cons c tail ih =>
    cases tail with
    | nil => simp
    | cons b cs =>
      rw [ordered,Bool.and_eq_true] at o
      have t := ih o.2
      exact List.pairwise_cons.mpr ⟨fun a h => by
        rcases List.mem_cons.mp h with rfl|l
        · exact o.1
        exact trans o.1 ((List.pairwise_cons.mp t).1 _ l),t⟩

theorem apex {m : List ℕ} {i j : ℕ} {v : Cell} (h : inside m (i::j::v)) :
    inside m (j::v) ∧ ∃ k, (code m (j::v)).testBit k = true ∧
      (mask m i).testBit k = false := by
  simp only [inside,List.map_cons,nested,Bool.and_eq_true,bne_iff_ne] at h
  refine ⟨h.2,?_⟩
  by_contra! hh
  apply h.1
  apply Nat.eq_of_testBit_eq
  intro k
  change (mask m i &&& code m (j::v)).testBit k = (code m (j::v)).testBit k
  rw [Nat.testBit_and]
  cases e : (code m (j::v)).testBit k
  · simp
  simp [hh k e]

theorem tight_at (a : List ℤ) (k : ℕ) :
    (tight a).testBit k = true ↔ a[k]?.getD 1 = 0 := by
  induction a generalizing k with
  | nil => simp [tight]
  | cons i a ih =>
    cases k with
    | zero =>
      simp only [tight,Nat.testBit_zero,decide_eq_true_eq,List.getElem?_cons_zero,Option.getD_some]
      split <;> simp_all
    | succ k =>
      rw [tight,Nat.testBit_succ]
      have p : (2*tight a + if i == 0 then 1 else 0)/2 = tight a := by split <;> omega
      rw [p,ih]
      simp

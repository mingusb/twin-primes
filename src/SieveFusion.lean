import SieveComposition
import Mathlib.Tactic.Primality.Lucas

/-! A plug-in can expose its separate tests on q*r-2 and r, or provide
a bound for one factor q or a bound on the entire interval. The master
plan uses all three levels, in this order. -/
namespace SieveFusion
open SieveKit SieveExchange ShiftTest.Facts Mathlib.Tactic.Primality

def fermat (a : ℕ) : Screen where
  keep n := decide (n ∣ a ∨ powMod a (n-1) n = 1%n)
  safe p _ hp := decide_eq_true (by
    rw [powMod_def]
    exact prime_passes hp [a] a (by simp))

theorem same_test (n a : ℕ) : (fermat a).keep n = true ↔ passesBase a n := by
  simp [fermat,powMod_def,passesBase,Nat.ModEq]

structure Plan where
  left : List Screen := []
  right : List Screen := []
  columns : List Cost := []
  windows : List Method := []

def Plan.add (a b : Plan) : Plan :=
  ⟨a.left ++ b.left,a.right ++ b.right,a.columns ++ b.columns,a.windows ++ b.windows⟩

def Plan.joint (a : Plan) : Cost := counted a.left a.right
def Plan.best (a : Plan) : Cost := a.columns.foldl combine a.joint
def Plan.report (a : Plan) {X : ℕ} (hx : 3 ≤ X) (y : ℕ) (hy : y ≤ X+2) :=
  compete hx (applyCost a.best hx y hy) a.windows

theorem lower {v X q : ℕ} (cs : List Cost) (c : Cost) :
    v ≤ (cs.foldl combine c).amount X q ↔
      v ≤ c.amount X q ∧ ∀ d ∈ cs, v ≤ d.amount X q := by
  induction cs generalizing c with
  | nil => simp
  | cons d ds ih =>
    rw [List.foldl_cons,ih]
    change (v ≤ min (c.amount X q) (d.amount X q) ∧ _) ↔ _
    simp [le_min_iff,and_assoc]

theorem upper {X v : ℕ} (hx : 3 ≤ X) (ms : List Method) (a : Floor X) :
    (compete hx a ms).value ≤ v ↔ a.value ≤ v ∧
      ∀ m ∈ ms, ∀ z, m X hx = some z → z.value ≤ v := by
  induction ms generalizing a with
  | nil => simp [compete]
  | cons m ms ih =>
    change (compete hx (choose a (m X hx)) ms).value ≤ v ↔ _
    rw [ih,List.forall_mem_cons]
    cases h : m X hx <;> simp [choose,max_le_iff,and_assoc]

/-- Every registered plug-in is retained. The condition permits
reordering, de-duplication and extension in the same operation. -/
structure Includes (a b : Plan) : Prop where
  left : ∀ t ∈ a.left, t ∈ b.left
  right : ∀ t ∈ a.right, t ∈ b.right
  columns : ∀ c ∈ a.columns, c ∈ b.columns
  windows : ∀ m ∈ a.windows, m ∈ b.windows

theorem smaller {a b : Plan} (h : Includes a b) (X q : ℕ) :
    b.best.amount X q ≤ a.best.amount X q := by
  have t := (lower b.columns b.joint (v:=b.best.amount X q) (X:=X) (q:=q)).mp le_rfl
  exact (lower a.columns a.joint).mpr
    ⟨t.1.trans (SieveComposition.subset_cost h.left h.right X q),
      fun d hd => t.2 d (h.columns d hd)⟩

theorem improves {a b : Plan} (h : Includes a b) {X : ℕ} (hx : 3 ≤ X)
    (y : ℕ) (hy : y ≤ X+2) :
    (a.report hx y hy).value ≤ (b.report hx y hy).value := by
  have u := (upper hx b.windows (applyCost b.best hx y hy)
    (v:=(b.report hx y hy).value)).mp le_rfl
  refine (upper hx a.windows (applyCost a.best hx y hy)).mpr ⟨?_,
    fun m hm => u.2 m (h.windows m hm)⟩
  have v : cost b.best X y ≤ cost a.best X y := Finset.sum_le_sum fun q _ => smaller h X q
  exact (Nat.sub_le_sub_left v _).trans u.1

theorem upgrade (a b : Plan) {X : ℕ} (hx : 3 ≤ X) (y : ℕ) (hy : y ≤ X+2) :
    max (a.report hx y hy).value (b.report hx y hy).value ≤
      ((a.add b).report hx y hy).value := by
  apply max_le
  · apply improves
    constructor <;> intro t ht <;> exact List.mem_append_left _ ht
  · apply improves
    constructor <;> intro t ht <;> exact List.mem_append_right _ ht

def shared (rs : List Screen) : Plan := { left := rs, right := rs }
def menu (ds bs : List ℕ) : Plan := shared (ds.map divisor ++ bs.map fermat)

#print axioms same_test
#print axioms upgrade
end SieveFusion

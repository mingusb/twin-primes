import BranchExit

namespace Calculator.Branch
open Real Finset Filter
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 4600

/-- In decreasing order the tail past p tests all smaller primes. -/
def refund (r : ℕ → Rule) (g : ℕ → ℝ) (base : List ℕ) : List ℕ → ℝ
| [] => 0
| p::s => refund r g base s + g p*walk (r p) g false [] (s++base)

def residue (r : ℕ → Rule) (g : ℕ → ℝ) (base : List ℕ) : List ℕ → ℝ
| [] => 0
| p::s => residue r g base s + g p*exits (r p) g false [] (s++base)

variable {g : ℕ → ℝ} (r : ℕ → Rule)

theorem split_off (g : ℕ → ℝ) (a b : List ℕ) :
    live g b = live g (a++b) + refund r g b a + residue r g b a := by
  induction a with
  | nil => simp [refund,residue]
  | cons p s ih =>
    rw [List.cons_append,live,refund,residue,first]
    simp only [Bool.false_eq_true,ite_false]
    linear_combination ih

theorem spare (h : Good g) (a b : List ℕ) : 0 ≤ residue r g b a := by
  induction a with
  | nil => exact le_rfl
  | cons p s ih =>
    rw [residue]
    exact add_nonneg ih (mul_nonneg (h p).1 (positive _ h ..))

theorem lower_cut (h : Good g) (a b : List ℕ) : live g (a++b) ≤ live g b := by
  induction a with
  | nil => exact le_rfl
  | cons p s ih =>
    rw [List.cons_append, live]
    exact (mul_le_of_le_one_left (live_good h _).1 (sub_le_self _ (h p).1)).trans ih

/-- Empty top gives a direct upper sieve. The bridge allows
different upper and lower cutoffs without dropping factors. -/
structure Tree where
  top : List ℕ
  bridge : List ℕ
  base : List ℕ
  upper : Rule
  lower : ℕ → Rule

namespace Tree
variable (t : Tree)
def all := t.top ++ (t.bridge ++ t.base)
def net (g : ℕ → ℝ) := walk t.upper g true [] t.base -
    refund t.lower g (t.bridge ++ t.base) t.top

theorem slack (g : ℕ → ℝ) :
    t.net g = live g t.all + exits t.upper g true [] t.base +
      (live g t.base-live g (t.bridge++t.base)) +
        residue t.lower g (t.bridge++t.base) t.top := by
  rw [net,first,all,ite_eq_left rfl]
  linear_combination split_off t.lower g t.top (t.bridge++t.base)

theorem high (h : Good g) : live g t.all ≤ t.net g := by
  rw [slack]
  have u := sub_nonneg.mpr (lower_cut h t.bridge t.base)
  linarith only [u,positive t.upper h true [] t.base,spare t.lower h t.top (t.bridge++t.base)]

theorem nn (h : Good g) : 0 ≤ t.net g := (live_good h _).1.trans (t.high h)
end Tree

#print axioms split_off
#print axioms Tree.slack
#print axioms Tree.high
end
end Calculator.Branch

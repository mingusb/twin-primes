module
public import SwitchJoint

@[expose] public section


namespace Calculator.Branch
open Real Finset Filter
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 4600

/-- Decisions at odd ranks in decreasing prime order. The list
of earlier choices is stored in reverse order. -/
abbrev Rule := List ℕ → ℕ → Bool

def live (g : ℕ → ℝ) : List ℕ → ℝ
| [] => 1
| p::s => (1-g p)*live g s

def walk (r : Rule) (g : ℕ → ℝ) (u : Bool) (a : List ℕ) : List ℕ → ℝ
| [] => 1
| p::s => walk r g u a s -
    (if u && !r a p then 0 else g p*walk r g (!u) (p::a) s)

/-- At the first omitted branch the whole rest of inclusion-exclusion
can be done exactly. -/
def exits (r : Rule) (g : ℕ → ℝ) (u : Bool) (a : List ℕ) : List ℕ → ℝ
| [] => 0
| p::s => exits r g u a s +
    g p*(if u && !r a p then live g s else exits r g (!u) (p::a) s)

def Good (g : ℕ → ℝ) := ∀ p, 0 ≤ g p ∧ g p ≤ 1

variable {g : ℕ → ℝ} (r : Rule)

theorem live_good (h : Good g) (s : List ℕ) : 0 ≤ live g s ∧ live g s ≤ 1 := by
  induction s with
  | nil => exact ⟨zero_le_one,le_rfl⟩
  | cons p s ih =>
    rw [live]
    exact ⟨mul_nonneg (sub_nonneg.mpr (h p).2) ih.1,
      (mul_le_of_le_one_left ih.1 (sub_le_self _ (h p).1)).trans ih.2⟩

theorem first (g : ℕ → ℝ) (u : Bool) (a s : List ℕ) :
    walk r g u a s = live g s + (if u then exits r g u a s else -exits r g u a s) := by
  induction s generalizing a u with
  | nil => cases u <;> simp [walk,live,exits]
  | cons p s ih =>
    cases u <;> cases k : r a p <;>
      simp only [walk,live,exits,ih,k] <;> simp <;> ring

theorem positive (h : Good g) (u : Bool) (a s : List ℕ) : 0 ≤ exits r g u a s := by
  induction s generalizing a u with
  | nil => exact le_rfl
  | cons p s ih =>
    rw [exits]
    refine add_nonneg (ih ..) (mul_nonneg (h p).1 ?_)
    split
    · exact (live_good h s).1
    · exact ih ..

theorem sandwich (h : Good g) (a s : List ℕ) :
    walk r g false a s ≤ live g s ∧ live g s ≤ walk r g true a s := by
  simp only [first,Bool.false_eq_true,ite_false,ite_true]
  exact ⟨add_le_of_nonpos_right (neg_nonpos.mpr (positive r h _ a s)),
         le_add_of_nonneg_right (positive r h _ a s)⟩



end
end Calculator.Branch

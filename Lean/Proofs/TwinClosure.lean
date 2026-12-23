module
public import SieveComposition

@[expose] public section


/-! The final inference consumes a proof valid beyond every cutoff.
A finite table of successful windows cannot supply this input. -/
namespace TwinClosure
open ShiftTest ShiftTest.Facts.Sieve TwinPipeline

def Gap (X : ℕ) : Prop :=
  ∃ y ≤ X+2, ∃ F : ℝ, (composites X y).card ≤ F ∧ F < poolSize X y

def Enough : Prop := ∀ B : ℕ, ∃ X > B, Gap X

theorem from_columns {X y : ℕ} (hy : y ≤ X+2) (a : ColumnSieve.Bound X y)
    (beats : ColumnSieve.total a < poolSize X y) : Gap X :=
  ⟨y, hy, _, ColumnSieve.safe a, beats⟩

theorem gap_iff (X : ℕ) : Gap X ↔ 0 < T X := by
  constructor
  · rintro ⟨y,hy,F,valid,beats⟩
    have h : (composites X y).card < poolSize X y :=
      by exact_mod_cast valid.trans_lt beats
    rw [pool_balance hy] at h
    omega
  · intro h
    have lt : (composites X 1).card < poolSize X 1 := by
      rw [pool_balance (by omega : 1 ≤ X+2)]
      omega
    exact ⟨1, by omega, _, le_rfl, by exact_mod_cast lt⟩

theorem from_method {X : ℕ} (m : SieveKit.Floor X) (yes : 0 < m.value) : Gap X :=
  (gap_iff X).mpr (yes.trans_le m.valid)

theorem close (h : Enough) : PaperLib.Nat.TwinPrimeConjecture := by
  apply TwinPipeline.finish
  intro B
  obtain ⟨X,hx,g⟩ := h (B+3)
  have cap : 2*X ≤ (2*X)^3 := Nat.le_self_pow (by decide) _
  have ok : Checked X [] := by simp [Checked]
  exact ⟨X,by omega,_,[],ok,(exact_hit (by omega : 3 ≤ X) cap ok).mpr
    ((count_pos X).mp ((gap_iff X).mp g))⟩

theorem necessary_and_sufficient : PaperLib.Nat.TwinPrimeConjecture ↔ Enough := by
  refine ⟨fun twins B => ?_, close⟩
  obtain ⟨p,hp,t⟩ := TwinSpecification.unbounded.mp twins (B+3)
  exact ⟨p-1,by omega,(gap_iff _).mpr ((count_pos _).mpr
    ⟨p,by omega,by omega,t⟩)⟩

/-- All three estimates must concern the same windows and the same cutoff. -/
structure Plan where
  X : ℕ → ℕ
  y : ℕ → ℕ
  L : ℕ → ℝ
  F : ℕ → ℝ
  beyond : ∀ B, B < X B
  admissible : ∀ B, y B ≤ X B + 2

def Count (p : Plan) := ∀ B, p.L B ≤ poolSize (p.X B) (p.y B)
def Limit (p : Plan) := ∀ B, (composites (p.X B) (p.y B)).card ≤ p.F B
def Beats (p : Plan) := ∀ B, p.F B < p.L B

theorem combine (p : Plan) (c : Count p) (v : Limit p) (g : Beats p) : Enough :=
  fun B => ⟨p.X B, p.beyond B, p.y B, p.admissible B, p.F B, v B, (g B).trans_le (c B)⟩

/-- Accept a single unbounded certificate or three checked inputs for a plan. -/
macro "finish_twins" : tactic => `(tactic| exact TwinClosure.close (by assumption))

macro "finish_twins" " using " p:term : tactic =>
  `(tactic| exact TwinClosure.close (TwinClosure.combine $p
    (by assumption) (by assumption) (by assumption)))

example (p : Plan) (c : Count p) (v : Limit p) (g : Beats p) :
    PaperLib.Nat.TwinPrimeConjecture := by finish_twins using p

example (h : Enough) : PaperLib.Nat.TwinPrimeConjecture := by finish_twins

#print axioms combine
#print axioms close
#print axioms necessary_and_sufficient
end TwinClosure

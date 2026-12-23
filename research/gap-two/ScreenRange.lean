import ScreenCriterion

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

/-- Closed intervals of integers. A lower endpoint above the upper
endpoint represents inconsistent inputs. -/
structure Span where
  lo : ℤ
  hi : ℤ

def Span.has (s : Span) (x : ℤ) := s.lo ≤ x ∧ x ≤ s.hi

/-- If y integers survived this far and x survive the next step the
signed reading is 2*x-y. Preserve the entire feasible range of x. -/
def advance (s b : Span) : Span :=
  if s.hi < s.lo ∨ b.hi < b.lo then ⟨1,0⟩ else
    ⟨max 0 (max b.lo ((s.lo+b.lo+1)/2)), min s.hi ((s.hi+b.hi)/2)⟩

theorem advance_iff (s b : Span) (x : ℕ) :
    (advance s b).has x ↔ ∃ y : ℕ, s.has y ∧ x ≤ y ∧ b.has (2*x-y) := by
  unfold advance Span.has
  split
  · simp only
    constructor
    · intro u;omega
    · rintro ⟨y,h,i,j⟩;omega
  simp only
  constructor
  · intro h
    refine ⟨(max (2*(x:ℤ)-b.hi) (max s.lo x)).toNat,?_⟩
    omega
  · rintro ⟨y,h,i,j⟩;omega

def run (s : Span) (b : ℕ → Span) : ℕ → Span
  | 0 => ⟨max 0 s.lo,s.hi⟩
  | t+1 => advance (run s b t) (b t)

def path (s : Span) (b : ℕ → Span) (t : ℕ) (g : ℕ → ℕ) :=
  s.has (g 0) ∧ ∀ i < t, g (i+1) ≤ g i ∧ (b i).has (2*(g (i+1):ℤ)-g i)

theorem paths (s : Span) (b : ℕ → Span) (t x : ℕ) :
    (run s b t).has x ↔ ∃ g : ℕ → ℕ, path s b t g ∧ g t = x := by
  induction t generalizing x with
  | zero =>
    rw [run]
    constructor
    · intro h
      exact ⟨fun _ => x,⟨by change s.has x;unfold Span.has at *;simp only at h;omega,by simp⟩,rfl⟩
    · rintro ⟨g,⟨h,_⟩,rfl⟩
      unfold Span.has at *
      simp only
      omega
  | succ t ih =>
    rw [run,advance_iff]
    constructor
    · rintro ⟨y,u,v,w⟩
      obtain ⟨g,⟨a,d⟩,rfl⟩ := (ih y).mp u
      refine ⟨fun i => if i=t+1 then x else g i,⟨by simpa using a,?_⟩,if_pos rfl⟩
      intro i k
      by_cases f : i=t
      · subst i
        simp [v,w]
      · simp only [if_neg (show i ≠ t+1 by omega),if_neg (show i+1 ≠ t+1 by omega)]
        exact d i (by omega)
    · rintro ⟨g,⟨a,d⟩,rfl⟩
      exact ⟨g t,(ih _).mpr ⟨g,⟨a,fun i l => d i (by omega)⟩,rfl⟩,d t (by omega)⟩

#print axioms advance_iff
#print axioms paths
end
end GapTwo.Screen

import ScreenLower

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

variable {m : ℕ} {P η δ E : ℝ}

/-- The observed total is P. Its error may be η. All cosine samples,
even a continuum of them, have deterministic error at most δ. -/
def valid (m : ℕ) (P η δ : ℝ) (v : ℝ → ℝ) (c : ℕ → ℝ) : Prop :=
  fits m P η c ∧ ∀ t : ℝ, |v t - cosRead (2*m+1) c t| ≤ δ

def possible (m : ℕ) (P η δ : ℝ) (E : ℝ) : Prop :=
  ∃ f : (ℝ → ℝ) → ℝ, ∀ v c, valid m P η δ v c → |f v - c 0| ≤ E

theorem collision (s : 0 < m) (p : 0 ≤ P) (u : 0 ≤ η) (b : η ≤ δ) :
    ∃ v : ℝ → ℝ, ∃ c d, valid m P η δ v c ∧ valid m P η δ v d ∧
    c 0 = 2 * best m P η δ ∧ d 0 = 0 := by
  let A := 2 * best m P η δ
  let B := max 0 (A-2*η)
  let U := P+η-A
  let c := front A U
  let d := ramp (2*m) B U
  let v := fun t : ℝ => (cosRead (2*m+1) c t + cosRead (2*m+1) d t)/2
  obtain ⟨g,l,w⟩ := radius_facts m p u b
  have h : B ≤ A := max_le g (by linarith only [u])
  have i (t : ℝ) : 0 ≤ cosRead (2*m+1) c t - cosRead (2*m+1) d t ∧
      cosRead (2*m+1) c t - cosRead (2*m+1) d t ≤ 2*δ := by
    have r := between (by omega : 0 < 2*m) (show 0 ≤ B from le_max_left _ _) h U t
    refine ⟨r.1,r.2.trans ?_⟩
    push_cast
    exact w
  refine ⟨v,c,d,⟨allowed_front s g l u,fun t => ?_⟩,⟨allowed_ramp s g l u,fun t => ?_⟩,
    by simp [c,front,A],by simp [d,ramp]⟩
  all_goals
    unfold v
    rw [abs_le]
    constructor <;> linarith only [i t]

theorem minimax (s : 0 < m) (p : 0 ≤ P) (u : 0 ≤ η) (b : η ≤ δ) :
    IsLeast {E | possible m P η δ E} (best m P η δ) := by
  refine ⟨⟨decideAt m P η δ,fun _ _ h => guaranteed h.1 (fun a _ => h.2 _)⟩,?_⟩
  rintro E ⟨f,h⟩
  obtain ⟨v,c,d,y,z,i,j⟩ := collision s p u b
  have l := (abs_le.mp (h v c y)).1
  have r := (abs_le.mp (h v d z)).2
  linarith only [l,r,i,j]

#print axioms collision
#print axioms minimax
end
end GapTwo.Screen

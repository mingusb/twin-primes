import ScreenShortGrid

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

/-- A normalized nonnegative combination of m cosine readings. -/
structure Mix (m : ℕ) where
  weight : ℕ → ℝ
  angle : ℕ → ℝ
  ok : ∀ i ∈ range m, 0 ≤ weight i
  unit : ∑ i ∈ range m, weight i = 1

def tone (t : ℝ) (d : ℕ) := cos (d * t)
def Mix.atIndex {m : ℕ} (a : Mix m) (d : ℕ) :=
  ∑ i ∈ range m, a.weight i * tone (a.angle i) d
def frame (N : ℕ) (f : ℕ → ℝ) :=
  (N+1:ℝ)*f 0 + 2 * ∑ i ∈ range N, ((N:ℝ)-i) * f (i+1)

variable {m : ℕ}

theorem frame_linear (N : ℕ) (w : ℕ → ℝ) (f : ℕ → ℕ → ℝ) (m : ℕ) :
    frame N (fun d => ∑ i ∈ range m, w i * f i d) =
       ∑ i ∈ range m, w i * frame N (f i) := by
  unfold frame
  simp only [Finset.mul_sum,mul_add,sum_add_distrib]
  congr 1
  · exact sum_congr rfl (fun _ _ => by ring)
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))

theorem frame_cos (N : ℕ) (t : ℝ) :
    frame N (tone t) = (N+1:ℝ) + 2 * triangle N t := by
  simp [frame,tone,triangle]

theorem frame_pos (N : ℕ) (t : ℝ) : 0 ≤ frame N (tone t) := by
  rw [frame_cos]
  linarith only [(kernel N t).1]

theorem frame_top (N : ℕ) : frame N (tone 0) = (N+1:ℝ)^2 := by
  rw [frame_cos,peak]
  ring

theorem frame_prod (N : ℕ) (t u : ℝ) :
    2 * frame N (fun d => tone t d * tone u d) =
      frame N (tone (t-u)) + frame N (tone (t+u)) := by
  have z (d : ℕ) :
      2*(tone t d * tone u d) = tone (t-u) d + tone (t+u) d := by
    rw [tone,tone,tone,tone,mul_sub,mul_add,←mul_assoc,two_mul_cos_mul_cos]
  rw [frame,frame,frame]
  have e : 2 * (∑ i ∈ range N, ((N:ℝ)-i) * (tone t (i+1)*tone u (i+1))) =
    (∑ i ∈ range N, ((N:ℝ)-i)*tone (t-u) (i+1)) +
    (∑ i ∈ range N, ((N:ℝ)-i)*tone (t+u) (i+1)) := by
    rw [Finset.mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [mul_left_comm,z,mul_add]
  rw [e]
  linarith only [congrArg ((N+1:ℝ)*·) (z 0)]

theorem Mix.first (a : Mix m) : a.atIndex 0 = 1 := by
  simp [atIndex,tone,a.unit]

theorem Mix.fejer (a : Mix m) (N : ℕ) : 0 ≤ frame N a.atIndex := by
  unfold atIndex
  rw [frame_linear N a.weight (fun i => tone (a.angle i))]
  exact sum_nonneg fun i h => mul_nonneg (a.ok i h) (frame_pos N _)

theorem Mix.limits (a : Mix m) (d : ℕ) : -1 ≤ a.atIndex d ∧ a.atIndex d ≤ 1 := by
  rw [←abs_le,←a.unit]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i h => ?_)
  rw [abs_mul,abs_of_nonneg (a.ok _ h)]
  exact mul_le_of_le_one_right (a.ok i h) (abs_le.mpr ⟨neg_one_le_cos _,cos_le_one _⟩)

#print axioms frame_linear
#print axioms frame_cos
#print axioms frame_prod
#print axioms Mix.first
#print axioms Mix.fejer
#print axioms Mix.limits
end
end GapTwo.Screen

import ForceBudget

namespace PrimeWindows.Gap.Frequency
open Finset Classical Filter Bare Guard Flanks Progression Extract RootBasis
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

open Localize Erase Form
variable {H R : Finset ℕ} {x p : ℕ} {φ : Test} {L K : ℝ} {F : ℕ → ℕ → Site H}


variable {β : ℝ}
def Reject (H : Finset ℕ) (x : ℕ) (β : ℝ) (n : ℕ) :=
  ∃ d : ↥H, ∃ p ∈ tested x β, p ∣ n+d.val

def fine (H : Finset ℕ) (x : ℕ) (β : ℝ) (y : ℕ → ℝ) (n : ℕ) : ℝ :=
  if Reject H x β n then y n ^ 2 else 0

theorem fine_pos (H : Finset ℕ) (x : ℕ) (β : ℝ) (y : ℕ → ℝ) (n : ℕ) :
    0 ≤ fine H x β y n := by unfold fine; split <;> positivity

theorem cover (H : Finset ℕ) (x : ℕ) (β : ℝ) (y : ℕ → ℝ) (n : ℕ) :
    fine H x β y n ≤
      ∑ d : ↥H, ∑ p ∈ tested x β, mark p d.val n * (y n)^2 := by
  have u (d : ↥H) (p : ℕ) (_ : p ∈ tested x β) :
      0 ≤ mark p d.val n * (y n)^2 := by
    unfold mark
    split <;> positivity
  have l := fun d (_ : d ∈ (univ : Finset ↥H)) => sum_nonneg (u d)
  unfold fine
  split
  · rename_i h
    obtain ⟨d,p,i,t⟩ := h
    refine le_trans ?_ (single_le_sum l (mem_univ d))
    refine le_trans ?_ (single_le_sum (u d) i)
    simp [mark,t]
  · exact sum_nonneg l

theorem avg_mono (φ : Test) (b : ℕ → ℕ) {f g : ℕ → ℝ} (h : ∀ n, f n ≤ g n) :
    TrialBounds.avg x φ b f ≤ TrialBounds.avg x φ b g :=
  sum_le_sum (fun n _ => mul_le_mul_of_nonneg_left (h n) (Localize.nonnegative _ _ _))

theorem avg_sum {ι : Type} (φ : Test) (b : ℕ → ℕ) (s : Finset ι) (a : ι → ℕ → ℝ) :
    TrialBounds.avg x φ b (fun n => ∑ j ∈ s, a j n) = ∑ j ∈ s, TrialBounds.avg x φ b (a j) := by
  simp only [TrialBounds.avg,mul_sum]
  exact sum_comm

theorem eliminate (h : Late x) (l : Lip φ L) (u : ∀ i ∈ H, i ≤ cutoff x)
    (c : H.card=34) (b : ℕ → ℕ) (early : err (cutoff x) ≤ 1)
    {T : Roots H x} {f : Vec} (s : Model T f K β)
    (j : 0 < depth β x) (r : 0 < β) (hb : β ≤ 1/6) :
    TrialBounds.avg x φ b (fine H x β (fun n => Erase.full T n f)) ≤ 34*boundOne x K L β := by
  let y := fun n => Erase.full T n f
  let a := fun (d : ↥H) (p n : ℕ) => mark p d.val n * (y n)^2
  have t (d : ↥H) :
      TrialBounds.avg x φ b (fun n => ∑ p ∈ tested x β, a d p n) ≤ boundOne x K L β := by
    rw [avg_sum φ b _ (a d)]
    exact (sum_le_sum (fun p i => measured_one h l u c b early s i (by linarith) d)).trans
      (one_budget h l.1 j r hb)
  have z := sum_le_sum (s:=univ) (fun i _ => t i)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe,c,Nat.cast_ofNat] at z
  refine (avg_mono φ b (cover H x β y)).trans ?_
  rw [avg_sum φ b univ (fun d n => ∑ p ∈ tested x β, a d p n)]
  exact z

theorem clear_survivor {n : ℕ}
    (a : Clear H (cutoff x) n) (t : ¬ Reject H x β n) : Clear H (depth β x) n := by
  intro i hi p hp hq w
  by_cases u : p ≤ cutoff x
  · exact a i hi p hp u w
  · have k : p ∈ tested x β := mem_sdiff.mpr
      ⟨Nat.mem_primesLE.mpr ⟨hq,hp⟩,fun v => u (Nat.mem_primesLE.mp v).1⟩
    exact t ⟨⟨i,hi⟩,p,k,w⟩

#print axioms eliminate
#print axioms clear_survivor

end
end PrimeWindows.Gap.Frequency

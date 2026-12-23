import ClumpTwo

namespace GapTwo.Clump
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open Strip.Survivor.Ordinary
open Strip.Triple (Y yp yl y_top)
open Wu2004MeanValue MathlibNt.SieveTheory.LinearSieve
open GapTwo.Screen
noncomputable section

open GapTwo.Linear (component)
variable {X : ℕ} {w a b : ℝ}

theorem compare (g : Valid w a b) (t : 4 ≤ X) :
    phase X 8 7 2 + w * phase X 8 7 3 ≤ (1+w+a) * (Soft.twins X).card -
      a * (rough X 8).card + (a+b) * (middle X).card := by
  have r : ((rough X 8).filter fun p => (p+2).Prime) = Soft.twins X := retain
    (Ladder.within t (by decide))
  have s := sum_le_sum (s:=rough X 8) (fun p m =>
    pulse_bound (n:=p+2) g (by omega) (degree_bound (by omega : 2 ≤ X) (by decide) m))
  simp only [pulse,sum_add_distrib,sum_sub_distrib,←Finset.mul_sum,←sum_filter,
    r,sum_const,nsmul_eq_mul] at s
  unfold phase middle
  linarith only [s]

def signal (X : ℕ) (w : ℝ) := component X 3 1 + w * component X 3 2
def adjustment (a b : ℝ) := 4.39444915*a - 1.3113*(a+b)
def gain (X : ℕ) (w a b : ℝ) := (signal X w + adjustment a b)/(1+w+a)

theorem apply_bound : ∀ᶠ X : ℕ in atTop, ∀ w a b : ℝ, Valid w a b →
    gain X w a b * forecast X < (Soft.twins X).card := by
  filter_upwards [crowd,ceiling,eventually_ge_atTop 4] with X r c x w a b g
  have p := Moving.positive (by omega : 1 < X)
  have z := g.1
  have u := g.2.1
  have v := g.2.2.1
  rw [gain,div_mul_eq_mul_div,div_lt_iff₀ (by positivity),add_mul,adjustment]
  change (phase X 8 7 2 / forecast X + w * (phase X 8 7 3 / forecast X)) * forecast X + _ < _
  rw [add_mul,mul_assoc w,div_mul_cancel₀ _ p.ne',div_mul_cancel₀ _ p.ne']
  linarith only [compare g x,mul_lt_mul_of_pos_left r u,mul_lt_mul_of_pos_left c (add_pos u v)]

theorem general_goal {w a b : ℕ → ℝ}
    (h : ∀ N : ℕ, ∃ X ≥ N, Valid (w X) (a X) (b X) ∧
      -adjustment (a X) (b X) ≤ signal X (w X)) : Shared.Goal := by
  obtain ⟨n,f⟩ := eventually_atTop.mp apply_bound
  intro N
  obtain ⟨X,x,g,t⟩ := h (N+n+2)
  apply Screen.force (by omega : N ≤ X)
  apply lt_of_le_of_lt _ (f X (by omega) _ _ _ g)
  have p := Moving.positive (by omega : 1 < X)
  have z := g.1
  have u := g.2.1
  have q : 0 ≤ signal X (w X) + adjustment (a X) (b X) := by linarith only [t]
  unfold gain
  positivity

#print axioms compare
#print axioms apply_bound
#print axioms general_goal
end
end GapTwo.Clump

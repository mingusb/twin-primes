import PairedBase

namespace GapTwo.Paired
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen hiding charge depth
open GapTwo.Lift hiding charge depth target
open GapTwo.Moments
open GapTwo.Profile
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

/-- A guaranteed drop budget v, in units of the forecast. -/
def threshold (m : ℕ) (a v : ℝ) := 0.34325*full m a + bonus m a v

theorem adversary (d : ℕ) {a v : ℝ} (p : 0 < a) (q : 0 < v) :
    ∃ s, supply s ∧ near s ∧ baseCheck s 0.343248 ∧ ∀ᶠ X : ℕ in atTop,
    bin X (s X) 0 = 0 ∧
    dropAt (sample X (s X)) (2*d+1) (a/Drift.scale X) < v*forecast X ∧
    -extrapolate (sample X (s X)) (2*d+1) (a/Drift.scale X) <
      threshold (2*d+1) a v * resolution X := by
  let m := 2*d+1
  let z := splitAt m a v
  let C := slackAt m a z
  have l := lead_positive p m
  have g : Plan (2*d+1) z C :=
    ⟨by omega,lt_min (by norm_num) (div_pos (mul_pos p q) l),min_le_left _ _,le_max_left _ _⟩
  have f : z * Chen.term m a m ≤ a*v := (le_div_iff₀ l).mp (min_le_right _ _)
  have e : 2*a*frontier m a z ≤ C*Chen.term m a m := (div_le_iff₀ l).mp (le_max_right _ _)
  refine ⟨model m z C,supply_model g,close_model g,?_,?_⟩
  · filter_upwards [base_model g,eventually_gt_atTop 1] with X h x
    exact (mul_le_mul_of_nonneg_right (by norm_num) (Moving.positive x).le).trans h
  filter_upwards [valid g,drop_within g p f e,under g p] with X B D H
  rw [show frontier (2*d+1) a z = threshold (2*d+1) a v from least_price m p v] at H
  exact ⟨empty_zero B.1,D,H⟩

theorem guaranteed {s : ℕ → ℕ → ℕ} (g : supply s) (d : ℕ) {a b v : ℝ}
    (p : 0 < a) (u : b < threshold (2*d+1) a v) :
    ∀ᶠ X : ℕ in atTop, dropAt (sample X (s X)) (2*d+1) (a/Drift.scale X) ≤ v*forecast X →
    b*resolution X < omitted X (s X) (2*d+1) (a/Drift.scale X) := by
  unfold threshold bonus at u
  rcases le_total (0.34325*Chen.term (2*d+1) a (2*d+1) - a*v) 0 with w|w
  · rw [max_eq_left w,add_zero] at u
    filter_upwards [common_bound g d p u] with X h
    exact fun _ => h
  rw [max_eq_right w] at u
  have h : b+a*v < 0.34325*generator (2*d+1) a := by rw [coefficient];linarith only [u]
  filter_upwards [limit_bound g d p h,
    Drift.scale_limit.eventually (eventually_gt_atTop 0)] with X r l
  intro k
  rw [adjust _ (by omega)] at r
  have e := mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ a/Drift.scale X)
  rw [show a / Drift.scale X * (v * forecast X) = a*v*resolution X by unfold resolution;ring] at e
  unfold omitted
  linarith only [r,e]

def soundAt (m : ℕ) (a v b : ℝ) := ∀ s, supply s → near s → baseCheck s 0.343248 →
    ∀ᶠ X : ℕ in atTop, dropAt (sample X (s X)) m (a/Drift.scale X) ≤ v*forecast X →
    -extrapolate (sample X (s X)) m (a/Drift.scale X) ≤ b*resolution X →
    0 < bin X (s X) 0

theorem exact_frontier (d : ℕ) {a v b : ℝ} (p : 0 < a) (q : 0 < v) :
    soundAt (2*d+1) a v b ↔ b < threshold (2*d+1) a v := by
  constructor
  · intro h
    by_contra! k
    obtain ⟨s,g,f,kb,j⟩ := adversary d p q
    obtain ⟨X,⟨⟨u,w,b⟩,l⟩,x⟩ := ((j.and (h s g f kb)).and (long.eventually (eventually_gt_atTop 0))).exists
    exact (ne_of_gt (l w.le (b.le.trans (mul_le_mul_of_nonneg_right k x.le)))) u
  intro h s g _ _
  filter_upwards [guaranteed g d p h] with X H
  intro r e
  have v := H r
  rw [omitted] at v
  exact (Nat.cast_pos (α:=ℝ)).mp (by linarith only [e,v])

#print axioms adversary
#print axioms guaranteed
#print axioms exact_frontier
end
end GapTwo.Paired

import QuarticCost

namespace GapTwo.Quartic
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open Strip.Survivor.Ordinary
open Strip.Triple (Y yp yl y_top)
open Wu2004MeanValue MathlibNt.SieveTheory.LinearSieve
open GapTwo.Screen
open GapTwo.Linear (rad baseSet kept)
open Strip.Triple (atLog)
noncomputable section

variable {X p : ℕ} {a : ℝ}

def trial (a : ℝ) (X : ℕ) :=
  (kept X (4+a)).filter fun p => cardFactors (p+2) % 3 = 1

def crowd (a : ℝ) (X : ℕ) : ℝ := (kept X (4+a)).card
def hits (a : ℝ) (X : ℕ) : ℝ := (trial a X).card
def rate (a : ℝ) (X : ℕ) := hits a X / crowd a X
def error (a : ℝ) := (0.11112/1.62186)*a^2

theorem short (t : 0 < a) (h : a ≤ 1) (x : 2 ≤ X) (u : p ∈ kept X (4+a)) :
    1 ≤ cardFactors (p+2) ∧ cardFactors (p+2) ≤ 4 := by
  have w := include_rough X (by linarith : 0 < 4+a) (by push_cast;linarith : 4+a ≤ (5:ℕ)) u
  have y := degree_bound x (k:=5) (by decide) w
  refine ⟨?_,by omega⟩
  rw [cardFactors_apply]
  exact List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil _).mpr (by omega))

theorem decompose (t : 0 < a) (h : a ≤ 1) (x : 4 ≤ X) :
    hits a X = (Soft.twins X).card + ((candidates a X).card:ℝ) := by
  have e : trial a X = ((kept X (4+a)).filter fun p => (p+2).Prime) ∪ candidates a X := by
    ext p
    simp only [trial,candidates,mem_union,mem_filter,←ArithmeticFunction.cardFactors_eq_one_iff_prime]
    by_cases w : p ∈ kept X (4+a)
    · have g := short t h (by omega) w
      simp only [w,true_and]
      omega
    · simp [w]
  have b : Disjoint ((kept X (4+a)).filter fun p => (p+2).Prime) (candidates a X) := by
    apply disjoint_left.mpr
    intro p u v
    have i := cardFactors_apply_prime (mem_filter.mp u).2
    have j := (mem_filter.mp v).2
    omega
  rw [hits,e,card_union_of_disjoint b,retain_all x (by linarith),Nat.cast_add]

theorem cubic (t : 0 < a) (h : a ≤ 1) :
    ∀ᶠ X : ℕ in atTop, 1.62186*a*forecast X < crowd a X ∧
      hits a X - 0.11112*a^3*forecast X < (Soft.twins X).card ∧
      ((Soft.twins X).card:ℝ) ≤ hits a X := by
  filter_upwards [upper t h,kept_lower t h,eventually_ge_atTop 4] with X u w x
  refine ⟨w,?_⟩
  rw [decompose t h x]
  exact ⟨by linarith only [u],le_add_of_nonneg_right (Nat.cast_nonneg _)⟩

theorem rate_bound (t : 0 < a) (h : a ≤ 1) :
    ∀ᶠ X : ℕ in atTop, 0 < crowd a X ∧
      rate a X - error a < (Soft.twins X).card / crowd a X ∧
      ((Soft.twins X).card:ℝ) / crowd a X ≤ rate a X := by
  filter_upwards [cubic t h,eventually_gt_atTop 1] with X w x
  have p := Moving.positive x
  have u := (show 0 < 1.62186*a*forecast X by positivity).trans w.1
  refine ⟨u,?_,div_le_div_of_nonneg_right w.2.2 u.le⟩
  rw [rate,lt_div_iff₀ u,sub_mul,div_mul_cancel₀ _ u.ne',error]
  linarith only [w.2.1,mul_lt_mul_of_pos_right w.1 (pow_pos t 2)]

theorem from_rate (t : 0 < a) (h : a ≤ 1)
    (g : ∀ N : ℕ, ∃ X ≥ N, error a ≤ rate a X) : Shared.Goal := by
  obtain ⟨n,r⟩ := eventually_atTop.mp (rate_bound t h)
  intro N
  obtain ⟨X,x,w⟩ := g (N+n+1)
  obtain ⟨c,u,_⟩ := r X (by omega)
  rw [lt_div_iff₀ c] at u
  exact Screen.force (by omega) (lt_of_le_of_lt (mul_nonneg (sub_nonneg.mpr w) c.le) u)

#print axioms short
#print axioms decompose
#print axioms cubic
#print axioms rate_bound
#print axioms from_rate
end
end GapTwo.Quartic

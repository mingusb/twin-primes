module
public import GapSixWidth
public import GapRetainedLoss
public import GapFriable31
public import GapFortyOne
public import GapFriable47

@[expose] public section


/-! We separate the bounds supplied in Song--Yue Lemmas 3.1098,
3.1100, 3.1106 and 3.1107 from the consequences proved here.
No declaration of the estimates as axioms. -/
namespace PrimeWindows.Gap.Published
open Finset Classical Progression Extract
noncomputable section
set_option maxHeartbeats 2000000

/-- The entries include the common nonnegative averaging factor. -/
structure Block (H : Finset ℕ) (m x t c : ℕ) where
  s : Finset ℕ
  w : ℕ → ℝ
  signed : ℕ → ℝ
  support : ∀ n ∈ s, interval m x n ∧ n ≡ c [MOD wheel t]
  positive : ∀ n ∈ s, 0 ≤ w n
  dominates : ∀ n ∈ s, signed n ≤ w n

def Estimates (P D : ℝ) : Prop :=
  ∀ H : Finset ℕ, H.card = 34 → Admissible H → ∀ m : ℕ, 0 < m →
    ∀ y : ℕ, ∀ c : ℕ → ℕ, (∀ t, y ≤ t → eligible H t (c t)) →
    ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ x ≥ k, ∃ t ≥ y,
      ∃ b : Block H m x t (c t),
        P - ε ≤ ∑ n ∈ b.s, b.signed n * (hits H n).card ∧
        ∑ n ∈ b.s, b.w n ≤ D + ε

def printed := Estimates 0.9553671275858655 0.95536081653125

theorem local_of_estimates {P D : ℝ} (src : Estimates P D)
    (margin : 1.000006605 * D < P) : LocalScores := by
  intro H size adm m hm y c hc
  let ε := (P - 1.000006605 * D) / 3
  obtain ⟨k, h⟩ := src H size adm m hm y c hc ε (by unfold ε; linarith only [margin])
  refine ⟨k, fun x hx => ?_⟩
  obtain ⟨t, ht, b, low, high⟩ := h x hx
  refine ⟨t, ht, ⟨⟨b.s, b.w, b.support, b.positive, ?_⟩⟩⟩
  have a : P - ε ≤ ∑ n ∈ b.s, b.w n * (hits H n).card := by
    apply low.trans
    exact sum_le_sum fun n hn => mul_le_mul_of_nonneg_right (b.dominates n hn)
      (Nat.cast_nonneg _)
  unfold ε at a high
  linarith only [a, high, margin]

theorem local_scores (src : printed) : LocalScores :=
  local_of_estimates src (by norm_num)

theorem consequences (src : printed) :
    Star After 181 ∧ 5555 ≤ Tally After 0 1000000 ∧
    (∀ q : ℕ, 0 < q → ∃ j ∈ Icc 1 54, After (q*(6*j))) ∧
    (∀ r D, Smooth.Fits r D → ∃ d ≤ D, Smooth.Regular r d ∧ After d) := by
  have loc := local_scores src
  have c := after_capture loc
  exact ⟨transfer c, (many_multiples c 1000000).1, fun _ p => cover_six c p,
    fun _ _ good => smooth_after loc good⟩

open Smooth in
theorem smooth_sizes (src : printed) :
    (∃ d ≤ 2880, Regular 31 d ∧ After d) ∧
    (∃ d ≤ 1320, Regular 37 d ∧ After d) ∧
    (∃ d ≤ 1080, Regular 41 d ∧ After d) ∧
    (∃ d ≤ 456, Regular 43 d ∧ After d) ∧
    (∃ d ≤ 336, Regular 47 d ∧ After d) := by
  have h := (consequences src).2.2.2
  exact ⟨h _ _ ⟨_, marks31⟩, h _ _ ⟨_, marks37⟩, h _ _ ⟨_, better41⟩,
         h _ _ ⟨_, marks43⟩, h _ _ ⟨_, marks47⟩⟩

#print axioms smooth_sizes
#print axioms local_of_estimates
#print axioms consequences
end
end PrimeWindows.Gap.Published

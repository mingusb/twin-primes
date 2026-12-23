module
public import GapResidue

@[expose] public section


/-! Use the progression in Song--Yue Definitions 3.1092--1093.
The analytic premise below states precisely the part of their weighted
argument needed here, including the choice of test function. It does
not follow from the bare conclusion DHL 34 alone. -/
namespace PrimeWindows.Gap.Progression
open Finset Classical
noncomputable section

def interval (m x n : ℕ) : Prop := x < n ∧ m*(n-x) < x

def eligible (H : Finset ℕ) (t c : ℕ) :=
  c < wheel t ∧ ∀ h ∈ H, (c+h).Coprime (wheel t)

def hits (H : Finset ℕ) (n : ℕ) := H.filter fun h => Nat.Prime (n+h)

structure Score (H : Finset ℕ) (m x t c : ℕ) where
  s : Finset ℕ
  w : ℕ → ℝ
  keep : ∀ n ∈ s, interval m x n ∧ n ≡ c [MOD wheel t]
  nonneg : ∀ n ∈ s, 0 ≤ w n
  excess : 1.000006605 * (∑ n ∈ s, w n) < ∑ n ∈ s, w n * (hits H n).card

/-- Choose c for each primorial before taking the limit. The positive
integer m allows a fixed smooth weight supported in (1,1+1/m). For
each fixed y the pre-sieving cutoff eventually reaches y. -/
def LocalScores : Prop :=
  ∀ H : Finset ℕ, H.card = 34 → Admissible H → ∀ m : ℕ, 0 < m →
    ∀ y : ℕ, ∀ c : ℕ → ℕ, (∀ t, y ≤ t → eligible H t (c t)) →
    ∃ x₀, ∀ x ≥ x₀, ∃ t ≥ y, Nonempty (Score H m x t (c t))

theorem select {H : Finset ℕ} {p a m : ℕ} (src : LocalScores)
    (card : H.card = 34) (adm : Admissible H) (hp : p.Prime)
    (goodStart : good H p a) (hm : 0 < m) :
    ∃ x₀, ∀ x ≥ x₀, ∃ t c, ∃ z : Score H m x t c,
      ∀ n ∈ z.s, n ≡ a [MOD p] := by
  have all (t : ℕ) : ∃ c, p ≤ t → eligible H t c ∧ c ≡ a [MOD p] := by
    by_cases h : p ≤ t
    · obtain ⟨c,l,v,k⟩ := lift adm hp goodStart h
      exact ⟨c,fun _ => ⟨⟨l,k⟩,v⟩⟩
    exact ⟨0,fun e => (h e).elim⟩
  choose f hf using all
  obtain ⟨k,b⟩ := src H card adm m hm p f (fun t h => (hf t h).1)
  refine ⟨k,fun x hx => ?_⟩
  obtain ⟨t,l,⟨z⟩⟩ := b x hx
  exact ⟨t,f t,z,fun n hn => respects hp l (z.keep n hn).2 (hf t l).2⟩

theorem Score.multiple {H : Finset ℕ} {m x t c : ℕ} (z : Score H m x t c) :
    ∃ n ∈ z.s, 1 < (hits H n).card := by
  by_contra! low
  apply z.excess.not_ge
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  rw [mul_comm (1.000006605:ℝ)]
  have b : ((hits H n).card:ℝ) ≤ 1 := by exact_mod_cast low n hn
  exact mul_le_mul_of_nonneg_left (b.trans (by norm_num)) (z.nonneg n hn)

#print axioms select
#print axioms Score.multiple

end
end PrimeWindows.Gap.Progression

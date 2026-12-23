import GapClassBudget

/-! Price an actual occurrence by the largest weight that can fall on
one start. Zero-hit translates increase what must be paid. -/
namespace PrimeWindows.Gap.Progression
open Finset Classical
noncomputable section

def fiber (m x p a : ℕ) := (starts m x).filter fun n => n ≡ a [MOD p]

theorem two_or_less {b n : ℕ} {H : Finset ℕ}
    (fit : Fit H) (late : b < n)
    (apart : ∀ p q, b < p → p < q → p.Prime → q.Prime → 156 ≤ q-p) :
    (hits H n).card ≤ 2 := by
  by_cases many : 1 < (hits H n).card
  · have g := endpoints fit apart late many
    have sub : hits H n ⊆ {0,156} := by
      intro i hi
      obtain ⟨m,v⟩ := mem_filter.mp hi
      have high := (fit.2.2 i m).1
      simp only [mem_insert,mem_singleton]
      by_cases l : i = 0
      · exact Or.inl l
      have lo := apart n (n+i) late (by omega) g.1 v
      omega
    exact (card_le_card sub).trans card_le_two
  omega

def blanks (H s : Finset ℕ) (w : ℕ → ℝ) :=
  ∑ n ∈ s, if hits H n = ∅ then w n else 0

theorem class_mass {b p a m x t c : ℕ} {H : Finset ℕ} (fit : Fit H)
    (apart : ∀ i j, b < i → i < j → i.Prime → j.Prime → 156 ≤ j-i)
    (late : b ≤ x) (pos : 0 < m) (z : Score H m x t c)
    (res : ∀ n ∈ z.s, n ≡ a [MOD p]) {M : ℝ} (nn : 0 ≤ M)
    (cap : ∀ n ∈ z.s, Consecutive n (n+156) → z.w n ≤ M) :
    0.000006605 * (∑ n ∈ z.s, z.w n) + blanks H z.s z.w <
      ((fiber m x p a).card:ℝ)*M := by
  let S := z.s.filter fun n => Consecutive n (n+156)
  have sub : S ⊆ fiber m x p a := by
    intro n hn
    obtain ⟨m',g⟩ := mem_filter.mp hn
    have a' := (z.keep n m').1
    have l := a'.1
    have h := (Nat.le_mul_of_pos_left (n-x) pos).trans_lt a'.2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨l,by omega⟩,a',g⟩,res n m'⟩
  have price : (∑ n ∈ z.s, z.w n * (hits H n).card) + blanks H z.s z.w ≤
      (∑ n ∈ z.s, z.w n) + ∑ n ∈ S, z.w n := by
    unfold blanks S
    rw [sum_filter, ←sum_add_distrib, ←sum_add_distrib]
    apply sum_le_sum
    intro n hn
    have l := late.trans_lt (z.keep n hn).1.1
    have nn' := z.nonneg n hn
    by_cases empty : hits H n = ∅
    · simp only [empty,card_empty,Nat.cast_zero,mul_zero,zero_add,ite_true]
      split <;> linarith
    rw [ite_eq_right empty,add_zero]
    split
    · have c : ((hits H n).card:ℝ) ≤ 2 := by exact_mod_cast two_or_less fit l apart
      nlinarith only [mul_le_mul_of_nonneg_left c nn']
    next h =>
      have one : (hits H n).card ≤ 1 :=
        le_of_not_gt fun k => h (endpoints fit apart l k)
      have real : ((hits H n).card:ℝ) ≤ 1 := by exact_mod_cast one
      nlinarith only [mul_le_mul_of_nonneg_left real nn']
  have cost : ∑ n ∈ S, z.w n ≤ (S.card:ℝ)*M := by
    simpa using (sum_le_sum (s:=S) (g:=fun _ => M)
      (fun n hn => cap n (mem_filter.mp hn).1 (mem_filter.mp hn).2))
  have width := mul_le_mul_of_nonneg_right
    (show (S.card:ℝ) ≤ (fiber m x p a).card from Nat.cast_le.mpr (card_le_card sub)) nn
  linarith only [price,z.excess,cost,width]

#print axioms two_or_less
#print axioms class_mass

end
end PrimeWindows.Gap.Progression

module
public import FactorWindow

@[expose] public section


/-! The analytic estimates in this file are explicit hypotheses. A small
enough proportion of far-apart products would then force twin primes. -/
namespace ShiftTest
open Classical
noncomputable section

def pool (X : ℕ) := H X - D X
def fewFar (X : ℕ) := 100 * farCount X ≤ 72 * pool X

theorem pool_eq (X : ℕ) : pool X = T X + nearCount X + farCount X := by
  unfold pool
  have := by_size X
  omega

/-- A finite, assumption-free inequality at any integral endpoint. -/
theorem leftover (X : ℕ) (h : fewFar X) :
    28 * pool X ≤ 100 * (T X + nearCount X) := by
  unfold fewFar at h
  have := pool_eq X
  omega

/-- The estimate for close products, stated separately from the
fourth-root sieve estimates in ShiftTest.Inputs. -/
def CloseInput (M : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ b, ∀ X ≥ b,
    (nearCount X : ℝ) ≤ (balancedCoefficient + ε) * M X

theorem rate {X : ℕ} {m : ℝ} (hm : 0 < m)
    (ht : 0.288 * m ≤ (pool X:ℝ))
    (hn : (nearCount X:ℝ) ≤ 0.08001 * m) (hf : fewFar X) :
    0.00062 * m < (T X:ℝ) := by
  have h : 28 * (pool X:ℝ) ≤ 100 * ((T X:ℝ) + nearCount X) := by
    exact_mod_cast leftover X hf
  linarith

theorem conditional_estimate {M : ℕ → ℝ} (u : Inputs M) (v : CloseInput M) :
    ∃ b, ∀ X ≥ b, 0 < M X ∧ (fewFar X → 0.00062 * M X < (T X:ℝ)) := by
  obtain ⟨b,h⟩ := u 0.0005 (by norm_num)
  obtain ⟨c,g⟩ := v (0.08001 - balancedCoefficient) (by linarith only [coefficient])
  refine ⟨max b c, fun X hX => ?_⟩
  obtain ⟨pos,lb,ub⟩ := h X ((le_max_left b c).trans hX)
  have close := g X ((le_max_right b c).trans hX)
  have eq : (pool X:ℝ) + D X = H X := by
    exact_mod_cast (show pool X + D X = H X by rw [pool_eq,by_size])
  refine ⟨pos, rate pos ?_ ?_⟩
  · linarith only [lb,ub,eq,mul_lt_mul_of_pos_right lower_ok pos,
      mul_lt_mul_of_pos_right upper_ok pos]
  · linarith only [close]

theorem target {M : ℕ → ℝ} (u : Inputs M) (v : CloseInput M)
    (remain : ∀ b : ℕ, ∃ X > b, fewFar X) : PaperLib.Nat.TwinPrimeConjecture := by
  obtain ⟨c,h⟩ := conditional_estimate u v
  apply turn_iff.mpr
  intro b
  obtain ⟨X,w,z⟩ := remain (max b c)
  obtain ⟨pos,e⟩ := h X ((le_max_right b c).trans w.le)
  have t : (0:ℝ) < T X := lt_trans (by positivity) (e z)
  exact ⟨X,lt_of_le_of_lt (le_max_left b c) w,(exact_sign X).mpr (by exact_mod_cast t)⟩

theorem forced_tail {M : ℕ → ℝ} (u : Inputs M) (v : CloseInput M)
    (last : ¬ PaperLib.Nat.TwinPrimeConjecture) :
    ∃ b, ∀ X > b, 72 * pool X < 100 * farCount X := by
  have h := mt (target u v) last
  unfold fewFar at h
  push Not at h
  exact h

#print axioms leftover
#print axioms rate
#print axioms conditional_estimate
#print axioms target
#print axioms forced_tail
end
end ShiftTest

module
public import ConductorZeros

@[expose] public section


namespace PrimeWindows.Brun.Pole.Gu
open Real Set MeasureTheory Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600


/-- The product over primes outside the small wheel. -/
def atom (p : ℕ) : ℝ :=
  if 7 < p ∧ Nat.Prime p then 1+1/((p:ℝ)*(p-2)) else 1
def prefixP (n : ℕ) := ∏ p ∈ Finset.range n, atom p
def normal := (8:ℝ)/35 * (⨆ n, prefixP n)

theorem atom_min (p : ℕ) : 1 ≤ atom p := by
  unfold atom
  split
  · rename_i h
    have w : 7 < (p:ℝ) := by exact_mod_cast h.1
    have t : 0 < (p:ℝ)-2 := by linarith
    have l : 0 < (p:ℝ) := by linarith
    exact le_add_of_nonneg_right (by positivity)
  exact le_rfl

theorem head_pos (n : ℕ) : 0 < prefixP n :=
  prod_pos fun i _ => zero_lt_one.trans_le (atom_min i)
theorem head_next (n : ℕ) : prefixP (n+1) = prefixP n * atom n :=
  prod_range_succ .. 
theorem rising : Monotone prefixP := monotone_nat_of_le_succ fun n =>
  (le_mul_of_one_le_right (head_pos n).le (atom_min n)).trans_eq (head_next n).symm

theorem cap (n : ℕ) (u : 3 ≤ n) :
    prefixP n ≤ 2*((n:ℝ)-2)/(n-1) := by
  induction n, u using Nat.le_induction with
  | base => norm_num [prefixP,atom,Finset.prod_range_succ]
  | succ p hp h =>
    have s : (3:ℝ) ≤ p := by exact_mod_cast hp
    have i : 0 < (p:ℝ)-1 := by linarith
    have k : 0 < (p:ℝ)-2 := by linarith
    have g : 0 < (p:ℝ) := by linarith
    have m : atom p ≤ 1+1/((p:ℝ)*(p-2)) := by
      unfold atom
      split
      · exact le_rfl
      exact le_add_of_nonneg_right (by positivity)
    rw [head_next,Nat.cast_succ]
    refine (mul_le_mul h m (zero_le_one.trans (atom_min p)) (by positivity)).trans_eq ?_
    rw [add_sub_cancel_right,show (p:ℝ)+1-2=p-1 by ring]
    field_simp
    ring

theorem finite : BddAbove (Set.range prefixP) := by
  refine ⟨2,?_⟩
  rintro _ ⟨n,rfl⟩
  have u : 3 ≤ max 3 n := le_max_left ..
  refine ((rising (le_max_right 3 n)).trans (cap _ u)).trans ?_
  have q : (3:ℝ) ≤ (max 3 n:ℕ) := by exact_mod_cast u
  rw [div_le_iff₀ (by linarith : 0 < ((max 3 n:ℕ):ℝ)-1)]
  linarith

theorem normal_limit : Tendsto (fun n => (8:ℝ)/35 * prefixP n) atTop (𝓝 normal) :=
  (tendsto_atTop_ciSup rising finite).const_mul _



end
end PrimeWindows.Brun.Pole.Gu

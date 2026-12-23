import GapLabelCopies

/-! The same interval pays both charges for every copy. -/
namespace PrimeWindows.Gap.Progression.Bands
open Finset Classical Multi SieveKit ShiftTransfer ShiftTest Benchmark PrimeWindows.Gap.Progression.Right Pool
noncomputable section
variable {x K : ℕ} {p : Policy} {δ ε : ℝ}

def repeatRoom (T P V : ℝ) (K : ℕ) :=
  min (T-75275-591387840*K) (P-75275-1182775680*K) - V

theorem one_copy (T P V : ℝ) : repeatRoom T P V 1 = room156 T P V := by
  simp only [repeatRoom,room156,Nat.cast_one,mul_one,sub_sub]
  norm_num

theorem next_copy (T P V : ℝ) (K : ℕ) :
    repeatRoom T P V (K+1) + 591387840 ≤ repeatRoom T P V K := by
  unfold repeatRoom
  push_cast
  rw [le_sub_iff_add_le]
  have a := min_le_left (T-75275-591387840*((K:ℝ)+1)) (P-75275-1182775680*((K:ℝ)+1))
  have b := min_le_right (T-75275-591387840*((K:ℝ)+1)) (P-75275-1182775680*((K:ℝ)+1))
  exact le_min (by linarith only [a]) (by linarith only [b])

theorem Measured.copies (r : Measured p δ ε x) (h : Multiplicity x 1000000 K)
    {s : Finset ℕ} (sub : s ⊆ band x) {a : ℕ}
    (modulo : ∀ n ∈ s, n%14640915779490 = a) {B : ℝ} {f : ℕ → ℝ} (nn : 0 ≤ B)
    (cap : ∀ n ∈ s, f n ≤ B) (large : 3 ≤ x) (v : Table x)
    (u : Bounds ((primes x).card:ℝ)) (t : Bounds ((near 1000000 x).card:ℝ)) :
    charge s f ≤ B * repeatRoom t.hi u.hi v.twins.lo K := by
  obtain ⟨lo,hi⟩ := pooled h
  let ctr : Bounds ((near 1000000 x).card:ℝ) :=
    ⟨0,u.hi-↑(591387840*K:ℕ),Nat.cast_nonneg _,by
      apply le_sub_iff_add_le.mpr
      exact le_trans (by exact_mod_cast hi) u.upper⟩
  have w := residual (by decide) highMark sub modulo nn cap lo r.allClasses large v (t.merge ctr)
  refine w.trans (mul_le_mul_of_nonneg_left ?_ nn)
  change min t.hi (u.hi-↑(591387840*K:ℕ)) - v.twins.lo -
    (↑(591387840*K:ℕ)+↑(75276-1:ℕ)) ≤ _
  norm_num only [Nat.cast_mul, Nat.cast_ofNat,Nat.reduceSub]
  unfold repeatRoom
  rw [le_sub_iff_add_le]
  exact le_min (by linarith only [min_le_left t.hi (u.hi-591387840*(K:ℝ))])
    (by linarith only [min_le_right t.hi (u.hi-591387840*(K:ℝ))])

#print axioms Measured.copies
#print axioms next_copy
end
end PrimeWindows.Gap.Progression.Bands

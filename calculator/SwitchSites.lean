import SwitchAtoms
import SharedWindow

namespace Calculator.Switching
open PrimeWindows PrimeWindows.Benchmark PrimeWindows.Triple PrimeWindows.TwinBins
open Finset Classical Real Filter
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

variable {x n r s q : ℕ} {L : List ℝ} {z u v : ℝ}

theorem raises {C : Cuts} (need : 0 < TwinBins.repair (weight C n)) (h : 2 ≤ n) :
    C.a ≤ (n.minFac:ℝ) ∧ (n.minFac:ℝ) < C.e := by
  have p : n.minFac ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd _,by omega⟩
  unfold weight at need
  split at need
  · rename_i hf
    refine ⟨hf _ p,?_⟩
    by_contra! hm
    have small {a b : ℝ} (h : b ≤ C.e) : count a b n = 0 := by
      unfold count
      rw [card_eq_zero,eq_empty_iff_forall_notMem]
      intro t ht
      obtain ⟨a,_,d⟩ := mem_filter.mp ht
      have c := Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors a).two_le
        (Nat.dvd_of_mem_primeFactors a)
      exact not_lt_of_ge (le_trans (h.trans hm) (by exact_mod_cast c)) d
    have t := need_three need
    rw [small ((C.bc.trans C.cd).trans C.de),small (C.cd.trans C.de),small C.de,small le_rfl] at t
    omega
  · simp [TwinBins.repair] at need

theorem supported (h : 1 < x) (q : 0 < TwinBins.repair (weight (TwinCharge.trial x).next (n+2))) :
    0.12313 ≤ size x (n+2).minFac ∧ size x (n+2).minFac < 0.275 := by
  have g : (1:ℝ) < x := by exact_mod_cast h
  have e := zero_lt_one.trans g
  have a := raises q (by omega)
  change (max 1 (x:ℝ))^(0.12313:ℝ) ≤ _ ∧ _ < (max 1 (x:ℝ))^(0.275:ℝ) at a
  rw [max_eq_right g.le] at a
  unfold size
  rw [le_div_iff₀ (log_pos g),div_lt_iff₀ (log_pos g),← log_rpow e,← log_rpow e]
  exact ⟨log_le_log (rpow_pos_of_pos e _) a.1,
    log_lt_log (by exact_mod_cast Nat.minFac_pos (n+2)) a.2⟩

def Active (w : Row) := w = r12 ∨ w = r13 ∨ w = r14

theorem member {w : Row} (a : Active w) (h : select w x (r,s,q)) :
    1/12 ≤ size x r ∧ size x r < 1/3 := by
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ w.lo ≤ size x r ∧ size x r < w.hi ∧ _ at h
  have p := h.2.2.2.2.2.2.2
  rcases a with rfl|rfl|rfl <;> norm_num [r12,r13,r14] at p <;> constructor <;> linarith [p.1,p.2.1]

theorem locate (h : 0 < z) (t : z ≤ 1/100000)
    (allowance : 1/12 ≤ u ∧ u < 1/3) (scale : u ≤ v ∧ v ≤ u+z/2)
    {b : ℝ} (atom : Atom z L) (f : 0 ≤ b) (extra : b ≤ z/2) :
    CanUse (b::L) v (z/40) := by
  have m : Medium v z := ⟨h,t,by linarith [scale.1,allowance.1],by linarith [scale.2,allowance.2]⟩
  exact attach (pack m atom) f extra

#print axioms supported
#print axioms member

end
end Calculator.Switching

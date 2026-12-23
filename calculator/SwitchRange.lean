import SwitchNet

namespace Calculator.Switching
open PrimeWindows PrimeWindows.Benchmark PrimeWindows.Triple PrimeWindows.TwinBins
open Finset Classical Real Filter
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

variable {x n r s q : ℕ} {L : List ℝ} {z u v : ℝ}


open TwinCharge
theorem min_window (a : 1 < x) (h : 0 < newFee (trial x) n) :
    0.12313 ≤ size x (n+2).minFac ∧ size x (n+2).minFac < 0.275 := by
  have o := lt_of_lt_of_le h (smaller _ _)
  by_cases e : 0 < TwinBins.repair (weight (trial x).next (n+2))
  · exact supported a e
  have ze := Nat.eq_zero_of_not_pos e
  unfold oldFee restoredAt TwinCharge.delta at o
  rw [ze,Nat.cast_zero,add_zero] at o
  split at o
  · rename_i ok
    have rt : TwinBins.count (trial x).orig.a (trial x).orig.b (n+2) ≠ 0 :=
      fun d => by simp [d] at o
    have pp : (n+2).minFac ∈ (n+2).primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd _,by omega⟩
    obtain ⟨p,m⟩ := card_pos.mp (Nat.pos_of_ne_zero rt)
    obtain ⟨k,_,g⟩ := mem_filter.mp m
    have z := Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors k).two_le
      (Nat.dvd_of_mem_primeFactors k)
    have upper := ((trial x).orig.bc.trans (trial x).orig.cd).trans (trial x).orig.de
    have b := ok _ pp
    have c := lt_of_le_of_lt (show ((n+2).minFac:ℝ) ≤ (p:ℝ) by exact_mod_cast z) (g.trans_le upper)
    change (max 1 (x:ℝ))^(0.12313:ℝ) ≤ _ at b
    change _ < (max 1 (x:ℝ))^(0.275:ℝ) at c
    have X : (1:ℝ) < x := by exact_mod_cast a
    have t := zero_lt_one.trans X
    rw [max_eq_right X.le] at b c
    unfold size
    rw [le_div_iff₀ (log_pos X),div_lt_iff₀ (log_pos X),← log_rpow t,← log_rpow t]
    exact ⟨log_le_log (rpow_pos_of_pos t _) b,
      log_lt_log (by exact_mod_cast Nat.minFac_pos (n+2)) c⟩
  · simp at o

theorem third (f : Eligible x n) : (n+2).minFac ^ 3 < x := by
  obtain ⟨t,r,_,c⟩ := f
  unfold ChenCharge.fac at c
  have a := Nat.minFac_pos (n+2)
  have hl : ∀ q ∈ (n+2).primeFactors, (n+2).minFac ≤ q := fun _ h =>
    Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors h).two_le (Nat.dvd_of_mem_primeFactors h)
  obtain ⟨p,u,v⟩ := Finset.exists_mem_ne (show 1 < (n+2).primeFactors.card by omega) (n+2).minFac
  have z := prod_lt_prod₀ (f := fun _ => (n+2).minFac) (g := fun i => i)
    (fun _ _ => a) hl ⟨p,u,lt_of_le_of_ne (hl _ u) v.symm⟩
  rw [prod_const,Nat.prod_primeFactors_of_squarefree r] at z
  exact ((Nat.pow_le_pow_right a c).trans_lt z).trans_le t

theorem min_window21 (a : 1 < x) (h : 0 < fee21 x n) :
    1/12 ≤ size x (n+2).minFac ∧ size x (n+2).minFac < 1/3 := by
  have f : Eligible x n := by by_contra w; simp [fee21,w] at h
  have b := f.2.2.1 _ (Nat.mem_primeFactors.mpr (show (n+2).minFac.Prime ∧
    (n+2).minFac ∣ n+2 ∧ n+2 ≠ 0 from ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd _,by omega⟩))
  have l := ChenCharge.below (a:=1) (b:=12) a (Nat.minFac_pos (n+2)) (by decide)
  have u := ChenCharge.below (a:=1) (b:=3) a (Nat.minFac_pos (n+2)) (by decide)
  norm_num at l u
  exact ⟨le_of_not_gt (l.not.mpr (not_lt_of_ge b)),u.mpr (third f)⟩

#print axioms min_window
#print axioms min_window21

end
end Calculator.Switching

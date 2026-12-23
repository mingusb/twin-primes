import GapSlotLimit

/-! A shared cap on the square cannot be combined successfully with an
upper count that covers the entire retained sample at this normalization. -/
namespace PrimeWindows.Gap.Flanks
open Guard Finset Classical Bare Progression Bands Benchmark ShiftTransfer ShiftTest SieveKit
noncomputable section
variable {H : Finset ℕ} {z : Trial H} {Z R M x a q r : ℕ}

theorem Witness.cover_cost (w : Witness z Z R)
    (mass : 0.99999965 ≤ energy z.s z.ρ z.y) {C : ℝ}
    (covers : ((z.s \ w.B).card : ℝ) ≤ C) :
    0.999999 < w.U * C := by
  have sq : 4000000 * energy z.s z.ρ z.y ≤ 4000001 * energy z.s z.ρ w.g +
      (4000000*4000001) * energy z.s z.ρ (fun n => z.y n-w.g n) := by
    unfold energy
    rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib]
    exact sum_le_sum fun n h => by
      nlinarith only [mul_nonneg (z.measure n h)
        (sq_nonneg (4000001*w.g n-4000000*z.y n))]
  have split : energy (z.s ∩ w.B) z.ρ w.g + energy (z.s \ w.B) z.ρ w.g =
      energy z.s z.ρ w.g := sum_inter_add_sum_sdiff ..
  have b := (energy_mono (fun n h => z.measure n (w.incl h))
    (inter_subset_right (s₁:=z.s)) w.g).trans w.small
  have p := price_bad (ρ:=z.ρ) (d:=w.g) (s:=z.s \ w.B)
    (fun n h => w.cap n (mem_sdiff.mp h).1 (mem_sdiff.mp h).2)
  have k := p.trans ((mul_le_mul_of_nonneg_right covers w.pos).trans
    (mul_comm C w.U).le)
  have e := w.approx
  unfold tol at b e
  linarith only [mass,sq,b,k,e,split]

theorem Witness.both_counts (w : Witness z Z R)
    (mass : 0.99999965 ≤ energy z.s z.ρ z.y) (sieve : WheelCap H Z q r)
    (fit : Fit H) (sub : z.s ⊆ band x) (modulo : ∀ n ∈ z.s, n%qstep = a)
    (hz : 1 < Z) (cut : Z^280 ≤ M) :
    0.999999 < w.U * min (cost34 (room x) Z M) (wheelFee x q r Z M) := by
  apply w.cover_cost mass
  have sub' : z.s \ w.B ⊆ z.s := sdiff_subset
  have ok : ∀ n ∈ z.s \ w.B, Clear H Z n :=
    fun n h => w.ok.rough n (sub' h) (mem_sdiff.mp h).2
  exact le_min (mark_cap fit (sub'.trans sub) (fun n h => modulo n (sub' h)) hz cut ok)
    (multiple_periods sieve fit (sub'.trans sub) (fun n h => modulo n (sub' h)) hz cut ok)

theorem Witness.required_exclusion (w : Witness z Z R)
    (mass : 0.99999965 ≤ energy z.s z.ρ z.y) {C : ℝ}
    (meets : w.U * C ≤ smoothBudget) :
    C < ((z.s \ w.B).card:ℝ)/40721 := by
  have m := w.cover_cost mass (le_refl _)
  unfold smoothBudget at meets
  have t : w.U * C * 40721 < w.U * ((z.s \ w.B).card:ℝ) := by linarith only [m,meets]
  rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 40721)]
  exact lt_of_mul_lt_mul_left (by simpa only [mul_assoc] using t) w.pos

/-- The new estimate needs to cap the square on isolated endpoint pairs
outside the exceptional set. The cap on all starts remains usable for
the earlier estimate for the loss from deleting nearby primes. -/
theorem Witness.only_pairs (w : Witness z Z R) {C : ℝ}
    {V : ℝ} (nonneg : 0 ≤ V)
    (pair_cap : ∀ n ∈ starts z Z R, n ∉ w.B → z.ρ n * w.g n ^ 2 ≤ V)
    (upper : ((starts z Z R).card : ℝ) ≤ C) (fee : V * C ≤ smoothBudget) :
    charge z Z R ≤ Schur.newMass := by
  let S := starts z Z R
  have sub : S ⊆ z.s := filter_subset _ _
  have split : energy (S ∩ w.B) z.ρ w.g + energy (S \ w.B) z.ρ w.g =
      energy S z.ρ w.g := sum_inter_add_sum_sdiff ..
  have a := (energy_mono (fun n h => z.measure n (w.incl h))
    (inter_subset_right (s₁:=S)) w.g).trans w.small
  have m : energy (S \ w.B) z.ρ w.g ≤ smoothBudget := by
    have p := price_bad (ρ:=z.ρ) (d:=w.g) (s:=S \ w.B)
      (fun n h => pair_cap n (mem_sdiff.mp h).1 (mem_sdiff.mp h).2)
    have size : ((S \ w.B).card:ℝ) ≤ C :=
      le_trans (by exact_mod_cast card_le_card (sdiff_subset (s:=S) (t:=w.B))) upper
    exact p.trans ((mul_le_mul_of_nonneg_right size nonneg).trans
      ((mul_comm C V).le.trans fee))
  have e := (energy_mono z.measure sub (fun n => z.y n-w.g n)).trans w.approx
  change energy S z.ρ z.y ≤ Schur.newMass
  unfold tol at a e
  unfold smoothBudget at m
  unfold Schur.newMass
  linarith only [compare_squares sub w.g,split,a,m,e]

#print axioms Witness.only_pairs
#print axioms Witness.cover_cost
#print axioms Witness.both_counts
#print axioms Witness.required_exclusion
end
end PrimeWindows.Gap.Flanks

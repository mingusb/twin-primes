module
public import GapSlotLimit

@[expose] public section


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




#print axioms Witness.cover_cost
end
end PrimeWindows.Gap.Flanks

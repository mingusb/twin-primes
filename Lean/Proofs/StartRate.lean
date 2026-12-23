module
public import StartScale

@[expose] public section


namespace PrimeWindows.Gap.Frequency
open Finset Classical Filter Bare Guard Flanks Progression Extract RootBasis
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000


open Real
variable {H : Finset ℕ} {D : ℕ} {b u β : ℝ}

def Population (H : Finset ℕ) (D : ℕ) (β b : ℝ) :=
  ∀ B : ℕ, ∃ x > B, ∃ T : Finset ℕ, Starts H T D (depth β x) x b

def RateAt (d : ℕ) (r : ℝ) := ∃ c : ℝ, 0 < c ∧ ∀ B : ℕ, ∃ x > B,
  AtRate r x (before d x ⌊c * Real.log x⌋₊).card

theorem select (size : H.card=34) (small : ∀ i ∈ H, i ≤ D)
    (hp : 0 < β) (hb : β ≤ 1/2240)
    (s : Population H D β b) (p : 0 < u) :
    Meets (fun d => RateAt d ((b-u)/561)) H := by
  let c := width D (2/β) 1 u
  have kp : 0 < 2/β := by positivity
  have cp : 0 < c := width_pos D kp zero_lt_one p
  let g := fun (a : ℕ × ℕ) (x : ℕ) =>
    AtRate ((b-u)/561) x (before (a.2-a.1) x ⌊c * log x⌋₊).card
  have t := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have high : ∀ᶠ x : ℕ in atTop, 1 < x ∧ max 140 D ≤ depth β x ∧
      ((depth β x ^ 280:ℕ):ℝ)^4 * log x ^ 35 ≤ x ∧
      (D:ℝ)+1 ≤ c*log x ∧ depth β x + ⌊c * log (x:ℝ)⌋₊ ≤ x := by
    filter_upwards [eventually_gt_atTop 1,(depth_high hp).eventually
      (eventually_ge_atTop (max 140 D)),truncation hb,
      t.eventually (eventually_ge_atTop (((D:ℝ)+1)/c)),
      clear_length (show β ≤ 1/2 by linarith) cp] with x h i j k m
    exact ⟨h,i,j,by rw [mul_comm];exact (div_le_iff₀ cp).mp k,m⟩
  obtain ⟨J,hJ⟩ := eventually_atTop.1 high
  have r (B : ℕ) : ∃ x > B, ∃ a ∈ pairs H, g a x := by
    obtain ⟨x,z,T,a⟩ := s (max B J)
    obtain ⟨h,i,j,k,m⟩ := hJ x (by omega)
    have xu : (1:ℝ) < x := by exact_mod_cast h
    have q : 0 < log x := Real.log_pos xu
    refine ⟨x,by omega,choose_start size small a (by omega) i kp h
      (log_level hp (by omega) (by omega)) j p k (Nat.floor_le (mul_nonneg cp.le q.le)) m⟩
  obtain ⟨a,m,v⟩ := infinite_choice _ _ r
  obtain ⟨s',lt⟩ := mem_filter.mp m
  obtain ⟨i,j⟩ := mem_product.mp s'
  exact ⟨_,i,_,j,lt,c,cp,v⟩

theorem follows (size : H.card=34) (small : ∀ i ∈ H, i ≤ D)
    (hp : 0 < β) (hb : β ≤ 1/2240)
    (s : Population H D β b) (bp : 0 < b) : Meets Follows H := by
  obtain ⟨i,hi,j,hj,w,c,p,k⟩ := select size small hp hb s (show 0 < b/2 by positivity)
  exact ⟨i,hi,j,hj,w,c,p,(b-b/2)/561,by linarith,k⟩

#print axioms select
#print axioms follows

end
end PrimeWindows.Gap.Frequency

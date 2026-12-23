module
public import StartClean

@[expose] public section


namespace PrimeWindows.Gap.Frequency
open Finset Classical Filter Bare Guard Flanks Progression Extract RootBasis
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

open Localize Erase Form
variable {H R : Finset ℕ} {x p : ℕ} {φ : Test} {L K : ℝ} {F : ℕ → ℕ → Site H}


variable {A : ℕ} {β : ℝ} {d : Data H x} {f : Vec}

def rate (η K L β : ℝ) := η / (4 * scaleCost K L β)

theorem rate_pos {η : ℝ} (b : 0 < η) (K β : ℝ) (a : 0 ≤ L) : 0 < rate η K L β :=
  div_pos b (mul_pos (by norm_num) (scale_pos K β a))

/-- Finite step from a weighted reserve to an actual count. -/
theorem survive {η : ℝ} (h : Late x) (hx : 1 < x) (l : Lip φ L)
    (u : ∀ i ∈ H, i ≤ cutoff x) (g : 34 ≤ cutoff x) (size : H.card=34)
    (adm : Admissible H) (t : 2*A ≤ x) (small : ∀ i ∈ H, i ≤ A) (w : Narrow φ)
    (s : Model d.roots f K β) (r : 0 < β) (hb : β ≤ 1/6)
    (early : err (cutoff x) ≤ 1) (j : 0 < depth β x)
    (cost : 34*boundOne x K L β ≤ η/8)
    (mass : η < (alt φ d).pairMass)
    (res : energy (activeSet H φ x) (densityAt H φ x)
      (fun n => d.y₁ n - Erase.full d.roots n f) ≤ η/8) :
    ∃ T, Starts H T A (depth β x) x (rate η K L β) := by
  let S := (activeSet H φ x).filter fun n => 1 < (hits H n).card
  have r0 := rare h l u size adm early s j r hb
  have k := smooth_transfer (s:=activeSet H φ x) (S:=S) (ρ:=densityAt H φ x)
    (f:=d.y₁) (g:=fun n => Erase.full d.roots n f)
    (fun n _ => density_pos H φ x n) (filter_subset _ _)
    (bad H φ x β) (δ:=η) mass res (r0.trans cost) (filter_subset _ _)
    (control_peak h hx l u g size adm t small w s r)
  refine ⟨S \ bad H φ x β,scale_count (scale_pos K β l.1) h.pos k,?_⟩
  intro n hn
  obtain ⟨y,a⟩ := mem_sdiff.mp hn
  obtain ⟨m,v⟩ := mem_filter.mp y
  obtain ⟨lo,hi⟩ := limits h t w m
  exact ⟨lo,hi,v,outside m a⟩
#print axioms survive

end
end PrimeWindows.Gap.Frequency

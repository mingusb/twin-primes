module
public import StartTransfer

@[expose] public section


namespace PrimeWindows.Gap.Frequency
open Finset Classical Filter Bare Guard Flanks Progression Extract RootBasis
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

open Localize Erase Form
variable {H R : Finset ℕ} {x p : ℕ} {φ : Test} {L K : ℝ} {F : ℕ → ℕ → Site H}


variable {A : ℕ} {β : ℝ} {d : Data H x} {f : Vec}

open TrialBounds

theorem diagonal_error (h : Late x) (l : Lip φ L) (c : ℕ → ℕ) (u : ∀ i ∈ H, i ≤ cutoff x)
    (size : H.card = 34) (p : Legal d.roots)
    (b : ∀ i ∈ d.roots.labels, |f i| ≤ K) :
    |integr d φ c f f - pair d f f| ≤ priceError x L K := by
  have z (i : ℕ) (hi : i ∈ d.roots.labels) :
      (↑(num (occupied (allPrimes x) (RootBasis.assign d.roots i))):ℝ) ≤ ceiling x := by
    rw [← number (routing p) hi]
    exact p.small i hi
  have t := total_error h l u size (c (cutoff x)) (visible p) z
  rw [← directed (routing p) φ c f f (positive_scale h.lg),← diagonal (routing p) f f]
  exact mix h l.1 b b t

theorem approximation {η : ℝ} (h : Late x) (l : Lip φ L) (u : ∀ i ∈ H, i ≤ cutoff x)
    (size : H.card=34) (adm : Admissible H) (s : Model d.roots f K β)
    {M : ℝ} (v : ∀ i ∈ d.roots.labels, |d.V i| ≤ M) (e : priceError x L (M+K) ≤ η/16)
    (a : pair d (d.V-f) (d.V-f) ≤ η/16) :
    energy (activeSet H φ x) (densityAt H φ x)
      (fun n => d.y₁ n - Erase.full d.roots n f) ≤ η/8 := by
  have b (i : ℕ) (m : i ∈ d.roots.labels) : |(d.V-f) i| ≤ M+K :=
    (abs_sub _ _).trans (add_le_add (v i m) (s.bounded i m))
  apply pooled_upper (f:=fun n => (d.y₁ n - Erase.full d.roots n f)^2) adm
  intro i _
  have t := (abs_le.mp ((diagonal_error (d:=d) h l (fun _ => i) u size s.legal b).trans e)).2
  have w : integr d φ (fun _ => i) (d.V-f) (d.V-f) ≤ η/8 := by
    linarith only [t,a]
  simpa only [integr,form,Erase.subtract,Data.y₁,pow_two] using w
#print axioms approximation

end
end PrimeWindows.Gap.Frequency

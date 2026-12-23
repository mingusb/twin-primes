import StartSignal

namespace PrimeWindows.Gap.Frequency
open Finset Classical Filter Bare Guard Flanks Progression Extract RootBasis
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

open Localize Erase Form
variable {H R : Finset ℕ} {x p : ℕ} {φ : Test} {L K : ℝ} {F : ℕ → ℕ → Site H}


open Real
variable {i j : ℕ} {z u v δ : ℝ} {P : Finset ℕ}

open TrialBounds
variable {d : Data H x} {D : ∀ t, Data H t} {β : ℝ}

/-- Measured on all eligible residue classes together. Only a subsequence
of intervals has to pass this inequality. -/
def Advantage (φ : Test) (D : ∀ t, Data H t) :=
  ∃ η : ℝ, 0 < η ∧ ∃ᶠ x in atTop, η < gain φ (D x) (cheaper (D x))

theorem from_net (narrow : Narrow φ) (size : H.card=34) (adm : Admissible H)
    (v : RegularV D) (signal : Advantage φ D) : Meets Follows H := by
  obtain ⟨η,p,t⟩ := signal
  have b : 0 < η/58.535337766 := by positivity
  have enough := remove_approx b size v
  obtain ⟨K,_,m⟩ := v
  have z : Limited D := ⟨size,K,m.mono (fun _ k => k.bounded)⟩
  refine general b adm narrow z (t.mono ?_) enough
  intro x a
  rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 58.535337766),mul_comm]
  exact lt_of_lt_of_le a (pay size (D x) φ)

theorem threshold (a : ∀ H : Finset ℕ, H.card=34 → Admissible H →
    ∃ (φ : Test) (D : ∀ t, Data H t), Narrow φ ∧ RegularV D ∧ Advantage φ D) :
    Differences.Rows Follows ∧ Differences.Rows After := by
  have s : Captures Follows := by
    intro H c adm
    obtain ⟨φ,D,w,v,g⟩ := a H c adm
    exact from_net w c adm v g
  refine ⟨Differences.all s,Differences.all ?_⟩
  intro H size adm
  obtain ⟨i,f,j,g,l,z⟩ := s H size adm
  exact ⟨i,f,j,g,l,after_rate z⟩

def Primary (φ : Test) (D : ∀ t, Data H t) :=
  ∀ c : ℕ → ℕ, (∀ t, c t ∈ allowed H t) →
    ∀ᶠ x in atTop,
      0.9553671275858655 - Bare.ε ≤ Erase.charge φ c (D x) ∧
      avg x φ c (D x).W ≤ 0.95536081653125 + Bare.ε

theorem from_primary (adm : Admissible H) (a : Primary φ D) :
    Advantage φ D := by
  have k := uniform_index grows (available adm) (fun x i =>
    0.9553671275858655 - Bare.ε ≤ Erase.charge φ (fun _ => i) (D x) ∧
    avg x φ (fun _ => i) (D x).W ≤ 0.95536081653125 + Bare.ε) a
  refine ⟨0.00000631105459,by norm_num,Eventually.frequently ?_⟩
  filter_upwards [k] with x h
  have g := pooled_lower (φ:=φ) (x:=x) (f:=fun n => (D x).T n * (hits H n).card)
    (b:=0.9553671275858655 - Bare.ε) adm (fun i hi =>
      by rw [charge_identity D φ];exact (h i hi).1)
  have p := pooled_upper (φ:=φ) (x:=x) (f:=(D x).W) adm (fun i hi => (h i hi).2)
  refine lt_of_lt_of_le ?_ ((le_max_left _ _).trans (best_of_two φ (D x)))
  unfold gain
  simp only [mul_sub,sum_sub_distrib]
  exact lt_of_lt_of_le (by norm_num [Bare.ε]) (sub_le_sub g p)

theorem cited_rows (a : ∀ H : Finset ℕ, H.card=34 → Admissible H →
    ∃ (φ : Test) (D : ∀ t, Data H t), Narrow φ ∧ RegularV D ∧ Primary φ D) :
    Differences.Rows Follows ∧ Differences.Rows After := by
  apply threshold
  intro H c adm
  obtain ⟨φ,D,w,v,g⟩ := a H c adm
  exact ⟨φ,D,w,v,from_primary adm g⟩
#print axioms threshold
#print axioms cited_rows

end
end PrimeWindows.Gap.Frequency

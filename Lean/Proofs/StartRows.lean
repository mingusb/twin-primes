module
public import StartJoint
public import OneProgression

@[expose] public section


namespace PrimeWindows.Gap.Frequency
open Finset Classical Filter Bare Guard Flanks Progression Extract RootBasis
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

open Localize Erase Form
variable {H R : Finset ℕ} {x p : ℕ} {φ : Test} {L K : ℝ} {F : ℕ → ℕ → Site H}


variable {A : ℕ} {β : ℝ} {d : Data H x} {f : Vec}

theorem after_rate {d : ℕ} (t : Follows d) : After d := by
  obtain ⟨c,hc,b,hb,y⟩ := t
  intro M
  have r := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨B,g⟩ := eventually_atTop.1 (r.eventually (eventually_ge_atTop ((M:ℝ)/c)))
  obtain ⟨x,lt,v⟩ := y B
  have w : M ≤ ⌊c * Real.log x⌋₊ := by
    apply Nat.le_floor
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp (g x lt.le)
  have j : (before d x ⌊c * Real.log x⌋₊).Nonempty := by
    apply card_pos.mp
    by_contra! empty
    have pos : 0 < x := by omega
    have h : 0 < b*x := by positivity
    unfold AtRate at v
    rw [Nat.eq_zero_of_le_zero empty,Nat.cast_zero,zero_mul] at v
    exact h.not_ge v
  obtain ⟨p,hp⟩ := j
  obtain ⟨a,ha,pr,wide⟩ := (mem_filter.mp hp).2
  exact ⟨a,p,p+d,ha,pr,w.trans_lt wide,by omega⟩

def Inputs :=
  ∀ H : Finset ℕ, H.card = 34 → Admissible H →
    ∃ (φ : Test) (D : ∀ t, Data H t), Narrow φ ∧ Common φ D ∧
      ∃ K : ℝ, ∀ β : ℝ, 0 < β → β ≤ 1/2240 → Approx reserve1 D K β

theorem frequency_rows (a : Inputs) :
    Differences.Rows Follows ∧ Differences.Rows After := by
  have h : Captures Follows := by
    intro H size adm
    obtain ⟨φ,D,w,z,s⟩ := a H size adm
    exact joint adm w z s
  refine ⟨Differences.all h,Differences.all ?_⟩
  intro H size adm
  obtain ⟨i,f,j,g,l,z⟩ := h H size adm
  exact ⟨i,f,j,g,l,after_rate z⟩
#print axioms frequency_rows

end
end PrimeWindows.Gap.Frequency

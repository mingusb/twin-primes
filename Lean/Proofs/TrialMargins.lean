module
public import TrialSplit

@[expose] public section


namespace PrimeWindows.Gap.TrialBounds
open Finset Localize Progression Erase Form Schur Bare.Price Recompute Filter
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
variable {H : Finset ℕ} {x : ℕ} (d : Data H x) (φ : Test) (c : ℕ → ℕ)

/-- A single tolerance for the ordinary limiting moments. The units
of v,u,f are millionths. No bound on a prime-count ratio is requested. -/
def tol : ℝ := 10^(-17:ℤ)

structure Moments (s : Losses) : Prop where
  core : avg x φ c d.firstBlock ≤ coarse+tol
  orig : avg x φ c (cross d source) ≤ tol
  edited : avg x φ c (cross d fresh) ≤ tol
  v : sq φ c x d.v₁ ≤ s.v/10^6+tol
  u : sq φ c x (second d) ≤ s.u/10^6+tol
  f : sq φ c x d.v₂ ≤ s.f/10^6+tol
  vv : sq φ c x d.y₁ ≤ 0.999999664309128073+tol
  vu : 1.037118629661424094-tol ≤ form φ c x d.y₁ (innerAll d)
  uu : sq φ c x (innerAll d) ≤ 1.208745707839616191+tol

variable {d φ c}
theorem costs {s : Losses} (m : Moments d φ c s) :
    avg x φ c d.W ≤ value0 s ∧ avg x φ c (changed d) ≤ value1 s := by
  have a : tol = 0.00000000000000001 := by norm_num [tol]
  rw [old_avg,new_avg]
  unfold remainder value0 value1 unaltered discarded Schur.principal Bare.ε
  constructor
  · linarith only [m.core,m.orig,m.v,m.u,m.f,a]
  · linarith only [m.core,m.edited,m.v,m.u,m.f,m.vv,m.vu,m.uu,a]

def base0 : ℝ := 0.95537383807583 / 0.95534898496820
def base1 : ℝ := 0.95537383807583 / 0.95534895006331

theorem margins : 1.00002601468994 < base0 ∧ 1.00002605122716 < base1 := by
  norm_num [base0,base1]

theorem finite {s : Losses} (m : Moments d φ c s)
    (p : adjusted s ≤ Erase.charge φ c d) :
    base0 ≤ score x φ c H d.W ∧ base1 ≤ score x φ c H (changed d) := by
  obtain ⟨a,b⟩ := costs m
  obtain ⟨z,⟨_,h⟩,_,k⟩ := enclosure s
  exact ⟨(divide d φ c d.positive (a.trans h) (z.trans p) (by norm_num)).2,
    (divide d φ c (covers d) (b.trans k) (z.trans p) (by norm_num)).2⟩
#print axioms costs
#print axioms margins
#print axioms finite

end
end PrimeWindows.Gap.TrialBounds

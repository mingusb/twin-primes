module
public import RootMoments

@[expose] public section


namespace PrimeWindows.Gap.TrialBounds
open Finset Localize Progression Erase Form Schur Bare.Price Recompute Filter
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
variable {H : Finset ℕ} {x : ℕ} (d : Data H x) (φ : Test) (c : ℕ → ℕ)

/-- Uniform finite form of the bare-sum comparison, Song and Yue
Lemma 3.1003, for just its four specified coefficient vectors. -/
def Match (e : ℝ) :=
  ∀ f ∈ vectors d, ∀ g ∈ vectors d, |integr d φ c f g - pair d f g| ≤ e

variable {d φ c} {e : ℝ}
theorem cancelled (u : Match d φ c e) {f g : Vec}
    (a : f ∈ vectors d) (b : Erase.cut d.discarded f ∈ vectors d)
    (z : Erase.cut d.discarded g ∈ vectors d) :
    |boundary d φ c f g| ≤ 2*e := by
  have h := abs_le.mp (u _ a _ z)
  have k := abs_le.mp (u _ b _ z)
  rw [support] at h
  unfold boundary
  rw [abs_le]
  constructor <;> linarith only [h.1,h.2,k.1,k.2]

theorem simultaneous (u : Match d φ c e) :
    |avg x φ c (cross d source)| ≤ 8*e ∧
    |avg x φ c (cross d fresh)| ≤ 8*e := by
  have i : d.V ∈ vectors d := by classical simp [vectors]
  have j : d.U ∈ vectors d := by classical simp [vectors]
  have a : Erase.cut d.discarded d.V ∈ vectors d := by classical simp [vectors]
  have b : Erase.cut d.discarded d.U ∈ vectors d := by classical simp [vectors]
  obtain ⟨l,r⟩ := abs_le.mp (cancelled (g:=d.V) u i a a)
  obtain ⟨h,k⟩ := abs_le.mp (cancelled (g:=d.U) u i a b)
  obtain ⟨m,n⟩ := abs_le.mp (cancelled (g:=d.V) u j b a)
  obtain ⟨p,q⟩ := abs_le.mp (cancelled (g:=d.U) u j b b)
  rw [mixed,mixed,abs_le,abs_le]
  norm_num [source,fresh]
  constructor <;> constructor <;> linarith only [l,r,h,k,m,n,p,q]

theorem cancel_limit {D : (t : ℕ) → Data H t}
    (a : ∀ e : ℝ, 0 < e → ∀ᶠ t in atTop, Match (D t) φ c e) (r : ℝ) (hr : 0 < r) :
    ∀ᶠ t in atTop,
      |avg t φ c (cross (D t) source)| ≤ r ∧ |avg t φ c (cross (D t) fresh)| ≤ r := by
  filter_upwards [a (r/8) (by positivity)] with t ht
  simpa only [mul_div_cancel₀ _ (by norm_num : (8:ℝ) ≠ 0)] using simultaneous ht

#print axioms simultaneous
#print axioms cancel_limit

end
end PrimeWindows.Gap.TrialBounds

module
public import TrialLimit

@[expose] public section


namespace PrimeWindows.Gap.TrialBounds
open Finset Localize Progression Erase Form Schur Bare.Price Recompute Filter
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
variable {H : Finset ℕ} {x : ℕ} (d : Data H x) (φ : Test) (c : ℕ → ℕ)

def rootMass (r : ℕ) :=
  1 / (Erase.scale x ^ 34 * (Nat.totient (∏ h ∈ H, d.roots.atMark r h):ℝ))
def pair (f g : Vec) := ∑ r ∈ d.roots.labels, rootMass d r * (f r * g r)
def integr (f g : Vec) :=
  form φ c x (fun n => full d.roots n f) (fun n => full d.roots n g)

open Classical in
def vectors := ({d.V,d.U,Erase.cut d.discarded d.V,Erase.cut d.discarded d.U} : Finset Vec)

theorem support (f g : Vec) :
    pair d f (Erase.cut d.discarded g) =
    pair d (Erase.cut d.discarded f) (Erase.cut d.discarded g) := by
  unfold pair
  apply sum_congr rfl
  intro r _
  by_cases q : r ∈ d.discarded <;> simp [Erase.cut,q]

theorem sub_left (f g h : Vec) :
    integr d φ c (f-g) h = integr d φ c f h - integr d φ c g h := by
  simp only [integr,form,avg,subtract,sub_mul,mul_sub,sum_sub_distrib]
theorem sub_right (f g h : Vec) :
    integr d φ c f (g-h) = integr d φ c f g - integr d φ c f h := by
  simp only [integr,form,avg,subtract,mul_sub,sum_sub_distrib]

def boundary (f g : Vec) :=
  integr d φ c f (Erase.cut d.discarded g) -
  integr d φ c (Erase.cut d.discarded f) (Erase.cut d.discarded g)

theorem mixed (b : Border) :
    avg x φ c (cross d b) =
      2*(b.a * boundary d φ c d.V d.V +
         b.c * (boundary d φ c d.V d.V - boundary d φ c d.U d.V) +
         b.b * (boundary d φ c d.V d.V - boundary d φ c d.V d.U) +
         b.d * (boundary d φ c d.V d.V - boundary d φ c d.U d.V -
             boundary d φ c d.V d.U + boundary d φ c d.U d.U)) := by
  simp only [boundary,integr,form,avg,cross,Data.y₁,Data.y₂,Data.v₁,Data.v₂,subtract,
    mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro i _
  ring
#print axioms support
#print axioms mixed

end
end PrimeWindows.Gap.TrialBounds

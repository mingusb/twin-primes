module
public import RootSupport

@[expose] public section


namespace PrimeWindows.Gap.RootBasis
open Finset Localize Progression Erase Form TrialBounds Filter
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500


variable {H : Finset ℕ} {x : ℕ} {d : Data H x} {F : ℕ → ℕ → Site H}

theorem diagonal (a : Routing d.roots F) (f g : Vec) :
    blend x d.roots.labels f g (main (allPrimes x) F) = pair d f g := by
  unfold blend pair
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro i hi
  rw [sum_eq_single_of_mem i hi]
  · rw [main,ite_eq_left rfl,rootMass,number a hi]
    ring
  · intro j _ h
    simp [main,Ne.symm h]

def lump (x : ℕ) (F : ℕ → ℕ → Site H) (n i : ℕ) :=
  channel (allPrimes x) (F i) n

theorem full_route (a : Routing d.roots F) (n : ℕ) (f : Vec) :
    full d.roots n f = (Erase.scale x)⁻¹^34 *
      ∑ i ∈ d.roots.labels, f i * lump x F n i := by
  unfold Erase.full
  congr 1
  exact sum_congr rfl fun _ h => congrArg (_ * ·) (coords a h n)

theorem interchange {A B C : Type} (s : Finset A) (t : Finset B) (u : Finset C)
    (f : A → B → C → ℝ) :
    (∑ i ∈ s, ∑ j ∈ t, ∑ n ∈ u, f i j n) = ∑ n ∈ u, ∑ i ∈ s, ∑ j ∈ t, f i j n := by
  rw [sum_comm (s:=u) (t:=s)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem directed (a : Routing d.roots F) (φ : Test) (c : ℕ → ℕ) (f g : Vec)
    (k : 0 < Erase.scale x) :
    blend x d.roots.labels f g
      (fun i j => moment φ x (c (cutoff x)) (F i) (F j)) =
    integr d φ c f g := by
  have h (i j : ℕ) : moment φ x (c (cutoff x)) (F i) (F j) =
      ∑ n ∈ Localize.band x c, (wheel (cutoff x):ℝ) * (wt φ x n *
        (lump x F n i * lump x F n j)) := by
    rw [moment,sample,mul_sum]
    rfl
  unfold blend integr form avg
  simp only [h,mul_sum]
  rw [interchange,sum_div]
  apply sum_congr rfl
  intro n _
  rw [full_route a,full_route a,mul_mul_mul_comm ((Erase.scale x)⁻¹^34),
    Finset.sum_mul_sum]
  simp only [mul_sum,sum_div]
  refine sum_congr rfl ?_
  intro i _
  refine sum_congr rfl ?_
  intro j _
  change _ = ((wheel (cutoff x):ℝ)*Erase.scale x^34/x * φ.g (point x n))*_
  unfold wt
  field_simp

#print axioms diagonal
#print axioms directed

end
end PrimeWindows.Gap.RootBasis

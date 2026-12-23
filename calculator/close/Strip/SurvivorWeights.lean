import Strip.SurvivorSupport

/-! Explicit levels and signed sums for both parts of the Buchstab
decomposition. The levels follow Ratliff, doi:10.5281/zenodo.24441524,
(4.2), (5.1) and Appendix A.1, restricted to the branches used by the
calculator. The full level may change at depth four. The second-position
test always uses the baseline, so for t > 1/7 it enforces the ordinary
quotient cutoff. A common power loss σ is permitted. -/
namespace Strip.Survivor
open Finset Real Filter Classical
noncomputable section

def theta (x : ℝ) := min ((1+x)/2) (1-3*x/2)
def baseline (t : ℝ) : ℝ := if t ≤ 1/7 then 4/7 else theta t

def prefixLevel (t u v : ℝ) := max (theta (t+u)) (theta (t+u+v))
def quotientLevel (t u v : ℝ) :=
  max (max (prefixLevel t u v) (min ((5-3*v)/8) (1-2*u)))
    (max (if t+2*u+v < theta (t+v) then theta (t+v) else 0)
      (if 2*t+u+v < theta (u+v) then theta (u+v) else 0))

def raised (t u v : ℝ) :=
  if t ≤ 1/7 then max (baseline t) (prefixLevel t u v)
  else if t < 1/4 ∧ u < (1-t)/6 then max (baseline t) (quotientLevel t u v)
  else baseline t

def highest (s : Finset ℕ) := s.sup id
def tail (s : Finset ℕ) := s.erase (highest s)
def coordinate (X q : ℕ) := log q / log (2*(X:ℝ)+2)
def level (X : ℕ) (σ : ℝ) (s : Finset ℕ) :=
  let t := coordinate X (highest s)
  let u := coordinate X (highest (tail s))
  let v := coordinate X (highest (tail (tail s)))
  (2*(X:ℝ)+2) ^ ((if 4 ≤ s.card then raised t u v else baseline t) - σ)

def density (X : ℕ) (D : Finset ℕ → ℝ) :=
  ∑ s ∈ sets X D, sign s * ∏ q ∈ s, ((q:ℝ)-1)⁻¹

def large (X : ℕ) (θ : ℝ) (D : Finset ℕ → ℝ) :=
  (sets X D).filter fun s => (X:ℝ)^θ < (modulus s:ℝ)
def largeError (X : ℕ) (θ : ℝ) (D : Finset ℕ → ℝ) :=
  ∑ s ∈ large X θ D, sign s * remainder X (modulus s)

variable {X : ℕ} {θ : ℝ} {D : Finset ℕ → ℝ} {s : Finset ℕ}

theorem high_modulus (m : s ∈ large X θ D) :
    Odd (modulus s) ∧ Squarefree (modulus s) ∧
      (X:ℝ)^θ < (modulus s:ℝ) ∧ modulus s ^ 8 ≤ (2*X+2)^5 := by
  obtain ⟨m,h⟩ := mem_filter.mp m
  exact ⟨odd m,(arithmetic (s:=s) (fun _ a => prime m a)).1,h,bound m⟩

theorem expansion (big : 2 ≤ X) (D : Finset ℕ → ℝ) :
    density X D * (primes X).card +
      ∑ s ∈ sets X D, sign s * remainder X (modulus s) ≤ ((rows X).card:ℝ) := by
  apply le_trans (le_of_eq ?_) (finite big D)
  rw [density,sum_mul,←sum_add_distrib]
  apply sum_congr rfl
  intro s m
  rw [remainder,product m]
  ring

theorem small_cost (big : 8 ≤ X) (θ : ℝ) (D : Finset ℕ → ℝ) :
    |∑ s ∈ sets X D with ¬(X:ℝ)^θ < (modulus s:ℝ),
        sign s * remainder X (modulus s)| ≤ smallError X θ := by
  let I := (sets X D).filter fun s => ¬(X:ℝ)^θ < (modulus s:ℝ)
  have sub : I.image modulus ⊆ low X θ := by
    intro d hd
    obtain ⟨s,h,rfl⟩ := mem_image.mp hd
    obtain ⟨m,b⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨pos m,below m big⟩,odd m,le_of_not_gt b⟩
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have e : Set.InjOn modulus ↑I := (unique X D).mono (filter_subset _ _)
  have le : (∑ d ∈ I.image modulus, |remainder X d|) ≤ smallError X θ :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => abs_nonneg _)
  rw [sum_image e] at le
  apply le_trans (le_of_eq ?_) le
  apply sum_congr rfl
  intro s _
  rw [abs_mul,sign]
  split <;> simp

/-- Only signed discrepancies above X^θ remain after paying the absolute
error below that threshold once. This inequality also applies to finite X. -/
theorem split (big : 8 ≤ X) (θ : ℝ) (D : Finset ℕ → ℝ) :
    density X D * (primes X).card + largeError X θ D - smallError X θ ≤
      ((rows X).card:ℝ) := by
  have h := expansion (show 2 ≤ X by omega) D
  rw [←sum_filter_add_sum_filter_not (sets X D)
    (fun s => (X:ℝ)^θ < (modulus s:ℝ))] at h
  unfold largeError large
  linarith only [h,(abs_le.mp (small_cost big θ D)).1]

#print axioms split
#print axioms high_modulus
end
end Strip.Survivor

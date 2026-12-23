module
public import GapResolved
public import GapUnmasked

@[expose] public section


/-! Keep the energy on a restricted set. B removes small factors of marked
integers. E removes all other obstructions, such as a nearby unmarked prime.
The mass test uses the original outer profile, not its smooth approximation. -/
namespace PrimeWindows.Gap.Flanks
open Bare Finset Classical Progression
noncomputable section

variable {H : Finset ℕ} {z : Trial H} {B E : Finset ℕ}

theorem union_energy {ρ d : ℕ → ℝ} {s : Finset ℕ}
    (nn : ∀ n ∈ s, 0 ≤ ρ n) (b : B ⊆ s) (_e : E ⊆ s) :
    energy (B ∪ E) ρ d ≤ energy B ρ d + energy E ρ d := by
  have k := energy_nonneg (fun i hi => nn i (b (mem_inter.mp
    (show i ∈ B ∩ E from hi)).1)) d (s := B ∩ E)
  exact (le_add_of_nonneg_right k).trans_eq sum_union_inter

theorem lower_on_rest (S : Finset ℕ) (sub : S ⊆ z.s)
    (d : ℕ → ℝ) (b : B ⊆ z.s) (e : E ⊆ z.s) :
    energy S z.ρ z.y - 2 * (energy z.s z.ρ (fun n => z.y n - d n)
      + energy B z.ρ d + energy E z.ρ d) ≤ energy (S \ (B ∪ E)) z.ρ z.y := by
  have u : B ∪ E ⊆ z.s := union_subset b e
  have v : S ∩ (B ∪ E) ⊆ z.s := inter_subset_left.trans sub
  have y : energy (S ∩ (B ∪ E)) z.ρ z.y ≤
      2 * energy (S ∩ (B ∪ E)) z.ρ (fun n => z.y n - d n) +
      2 * energy (S ∩ (B ∪ E)) z.ρ d := by
    unfold energy
    rw [mul_sum, mul_sum, ←sum_add_distrib]
    exact sum_le_sum fun n hn => by
      nlinarith only [mul_nonneg (z.measure n (v hn)) (sq_nonneg (z.y n - 2*d n))]
  have a := energy_mono z.measure v (fun n => z.y n - d n)
  have c := (energy_mono (fun n h => z.measure n (u h))
    (inter_subset_right (s₁ := S)) d).trans (union_energy z.measure b e)
  have k : energy (S ∩ (B ∪ E)) z.ρ z.y + energy (S \ (B ∪ E)) z.ρ z.y =
      energy S z.ρ z.y := sum_inter_add_sum_sdiff ..
  linarith only [k, y, a, c]

theorem price_bad {s : Finset ℕ} {ρ d : ℕ → ℝ} {M : ℝ}
    (point : ∀ n ∈ s, ρ n * d n ^ 2 ≤ M) : energy s ρ d ≤ s.card * M := by
  simpa [energy] using sum_le_sum (g := fun _ => M) point

/-- Small neighborhoods may overlap. No subtraction of overlap is needed. -/
theorem count_bad {G : Finset ℤ} {C : ℤ → Finset ℕ} {M : ℤ → ℝ}
    (cover : E ⊆ G.biUnion C)
    (one : ∀ h ∈ G, ((C h).card:ℝ) ≤ M h) :
    (E.card:ℝ) ≤ ∑ h ∈ G, M h := by
  have h := (card_le_card cover).trans (card_biUnion_le (s := G) (t := C))
  exact le_trans (by exact_mod_cast h : (E.card:ℝ) ≤ ∑ i ∈ G, ((C i).card:ℝ))
    (sum_le_sum one)

def Quiet (H : Finset ℕ) (D R n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → n ≤ p+R → p ≤ n+D+R → ∃ h ∈ H, p = n+h

def Clear (H : Finset ℕ) (Z n : ℕ) : Prop :=
  ∀ h ∈ H, ∀ p : ℕ, p.Prime → p ≤ Z → ¬p ∣ n+h

def Isolated (R n : ℕ) : Prop :=
  Consecutive n (n+156) ∧
    ∀ p : ℕ, p.Prime → n ≤ p+R → p ≤ n+156+R → p = n ∨ p = n+156

theorem from_marks {b n R : ℕ} (fit : Fit H)
    (apart : ∀ p q, b < p → p < q → p.Prime → q.Prime → 156 ≤ q-p)
    (late : b < n) (hit : 1 < (hits H n).card) (q : Quiet H 156 R n) :
    Isolated R n := by
  have k := endpoints fit apart late hit
  refine ⟨k, fun p hp l u => ?_⟩
  obtain ⟨h,m,rfl⟩ := q p hp l u
  have small := (fit.2.2 _ m).1
  by_cases hh : h = 0
  · exact Or.inl (by omega)
  have := apart n (n+h) late (by omega) k.1 hp
  omega

def charge (z : Trial H) (Z R : ℕ) :=
  energy (z.s.filter fun n => Clear H Z n ∧ Isolated R n) z.ρ z.y

-- Each of the three errors can consume at most 7 * 10⁻¹⁴.
def tol : ℝ := 0.00000000000007

theorem retained {b Z R : ℕ} (fit : Fit H)
    (apart : ∀ p q, b < p → p < q → p.Prime → q.Prime → 156 ≤ q-p)
    (late : ∀ n ∈ z.s, b < n) (src : Schur.Ready z)
    (d : ℕ → ℝ) (b0 : B ⊆ z.s) (e0 : E ⊆ z.s)
    (rough : ∀ n ∈ z.s, n ∉ B → Clear H Z n)
    (quiet : ∀ n ∈ z.s, n ∉ B → n ∉ E → Quiet H 156 R n)
    (smooth : energy z.s z.ρ (fun n => z.y n-d n) ≤ tol)
    (small : energy B z.ρ d ≤ tol) (outside : energy E z.ρ d ≤ tol) :
    Schur.newMass < charge z Z R := by
  have pay := Schur.bill src.1 (fun i h => two_or_less fit (late i h) apart)
  have lo := src.2.1
  have hi := src.2.2
  have s : z.pairs ⊆ z.s := filter_subset _ _
  have sub : z.pairs \ (B ∪ E) ⊆ z.s.filter (fun n => Clear H Z n ∧ Isolated R n) := by
    intro n hn
    obtain ⟨a,u⟩ := mem_sdiff.mp hn
    have l := s a
    have f : n ∉ B := fun h => u (mem_union_left _ h)
    have g : n ∉ E := fun h => u (mem_union_right _ h)
    exact mem_filter.mpr ⟨l,rough n l f,from_marks fit apart (late n l)
      (mem_filter.mp a).2 (quiet n l f g)⟩
  have k := lower_on_rest z.pairs s d b0 e0
  have y := energy_mono (fun n h => z.measure n (mem_filter.mp h).1) sub z.y
  unfold charge Schur.newMass
  unfold Schur.price Trial.pairMass at pay
  unfold Schur.floorP Bare.ε at lo
  unfold Schur.capNew Bare.ε at hi
  unfold tol at smooth small outside
  linarith only [k,y,pay,lo,hi,smooth,small,outside]

#print axioms retained
#print axioms count_bad
end
end PrimeWindows.Gap.Flanks

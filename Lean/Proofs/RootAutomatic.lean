module
public import RootContract

@[expose] public section


namespace PrimeWindows.Gap.RootBasis
open Finset Localize Progression Erase Form TrialBounds Filter
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 30000


/-! A special case of Song and Yue's bare-sum estimate, Lemma 3.1003.
The comparison is uniform over distinct legal tuples and bounded profiles.
It requires no prime distribution estimate. -/
variable {H : Finset ℕ} {x : ℕ} {φ : Test} {L K : ℝ} {d : Data H x}

def Bounded (d : Data H x) (K : ℝ) :=
  ∀ i ∈ d.roots.labels, |d.V i| ≤ K ∧ |d.U i| ≤ K

theorem bounded_vector (b : Bounded d K) {f : Vec} (v : f ∈ vectors d)
    (i : ℕ) (hi : i ∈ d.roots.labels) : |f i| ≤ K := by
  classical
  obtain ⟨u,w⟩ := b i hi
  have k := (abs_nonneg _).trans u
  simp only [vectors,mem_insert,mem_singleton] at v
  rcases v with rfl|rfl|rfl|rfl
  · exact u
  · exact w
  · unfold Erase.cut; split
    · exact u
    · rw [abs_zero]; exact k
  · unfold Erase.cut; split
    · exact w
    · rw [abs_zero]; exact k

theorem finite (h : Late x) (l : Lip φ L) (c : ℕ → ℕ) (u : ∀ i ∈ H, i ≤ cutoff x)
    (size : H.card = 34) (p : Legal d.roots) (b : Bounded d K) :
    Match d φ c (priceError x L K) := by
  have z (i : ℕ) (hi : i ∈ d.roots.labels) :
      (↑(num (occupied (allPrimes x) (assign d.roots i))):ℝ) ≤ ceiling x := by
    rw [← number (routing p) hi]
    exact p.small i hi
  have t := total_error h l u size (c (cutoff x)) (visible p) z
  intro f hf g hg
  rw [← directed (routing p) φ c f g (positive_scale h.lg),← diagonal (routing p) f g]
  exact mix h l.1 (bounded_vector b hf) (bounded_vector b hg) t

def Valid (D : ∀ x, Data H x) :=
  H.card = 34 ∧ ∃ K : ℝ, ∀ᶠ x in atTop, Legal (D x).roots ∧ Bounded (D x) K

theorem automatic (φ : Test) (c : ℕ → ℕ) {D : ∀ x, Data H x} (u : Valid D) :
    ∀ e : ℝ, 0 < e → ∀ᶠ x in atTop, Match (D x) φ c e := by
  obtain ⟨size,K,k⟩ := u
  obtain ⟨L,h⟩ := lip φ
  intro e he
  filter_upwards [k,late,(error_zero L K).eventually (gt_mem_nhds he),
    grows.eventually (eventually_ge_atTop (H.sup id))] with x pairOfBounds t a z
  have g : ∀ i ∈ H, i ≤ cutoff x := fun i hi => (Finset.le_sup (f:=id) hi).trans z
  intro f hf j hj
  exact (finite t h c g size pairOfBounds.1 pairOfBounds.2 f hf j hj).trans a.le

#print axioms finite
#print axioms automatic

end
end PrimeWindows.Gap.RootBasis

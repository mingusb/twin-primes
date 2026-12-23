module
public import RootRoute

@[expose] public section


namespace PrimeWindows.Gap.RootBasis
open Finset Localize Progression Erase Form TrialBounds Filter
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500


variable {H : Finset ℕ} {x : ℕ} {R : Roots H x}
def integer (R : Roots H x) (r : ℕ) := ∏ h ∈ H, R.atMark r h

/-- Restrictions on the list of tuples, independent of any prime-sum bound. -/
structure Legal (R : Roots H x) : Prop where
  unique : ∀ i ∈ R.labels, ∀ j ∈ R.labels, (∀ h ∈ H, R.atMark i h = R.atMark j h) → i=j
  sf : ∀ i ∈ R.labels, Squarefree (integer R i)
  foreign : ∀ i ∈ R.labels, Nat.Coprime (integer R i) (wheel (cutoff x))
  small : ∀ i ∈ R.labels, (integer R i:ℝ) ≤ ceiling x

theorem oneSite (l : Legal R) {i : ℕ} (hi : i ∈ R.labels)
    {p h k : ℕ} (hh : h ∈ H) (hk : k ∈ H)
    (a : p ∈ (R.atMark i h).primeFactors) (b : p ∈ (R.atMark i k).primeFactors) : h=k := by
  by_contra e
  have w : p ∣ ∏ j ∈ H.erase h, R.atMark i j :=
    (Nat.mem_primeFactors.mp b).2.1.trans (dvd_prod_of_mem _ (mem_erase.mpr ⟨Ne.symm e,hk⟩))
  have q : p*p ∣ integer R i := by
    unfold integer
    rw [← prod_erase_mul H (R.atMark i) hh]
    exact mul_dvd_mul w (Nat.mem_primeFactors.mp a).2.1
  exact (Nat.prime_of_mem_primeFactors a).ne_one (Nat.isUnit_iff.mp (l.sf i hi p q))

theorem large (l : Legal R) {i : ℕ} (hi : i ∈ R.labels)
    {p h : ℕ} (hh : h ∈ H) (a : p ∈ (R.atMark i h).primeFactors) : p ∈ allPrimes x := by
  have s := Nat.mem_primeFactors.mp a
  have t : p ∣ integer R i := s.2.1.trans (dvd_prod_of_mem (R.atMark i) hh)
  have z := (s.1.coprime_iff_not_dvd).mp ((l.foreign i hi).of_dvd_left t)
  exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨R.cap i hi h hh p a,s.1⟩,
    fun v => z (dvd_prod_of_mem (fun y => y) v)⟩

open Classical in
def assign (R : Roots H x) (i p : ℕ) : Site H :=
  if a : ∃ h : ↥H, p ∈ (R.atMark i h).primeFactors then some a.choose else none

theorem routing (l : Legal R) : Routing R (assign R) := by
  intro i hi h hh p
  unfold assign
  split
  · rename_i a
    have k := a.choose_spec
    simp only [plain,Option.map_some,Option.some.injEq]
    exact ⟨fun m => ⟨large l hi hh m,oneSite l hi a.choose.property hh k m⟩,
      fun m => m.2 ▸ k⟩
  · rename_i a
    simp [plain,show p ∉ (R.atMark i h).primeFactors from fun u => a ⟨⟨h,hh⟩,u⟩]

theorem visible (l : Legal R) : Visible (allPrimes x) R.labels (assign R) := by
  intro i hi j hj e
  apply l.unique i hi j hj
  intro h hh
  have s : (R.atMark i h).primeFactors = (R.atMark j h).primeFactors := by
    ext p
    rw [routing l _ hi _ hh,routing l _ hj _ hh]
    by_cases k : p ∈ allPrimes x
    · rw [e p k]
    · simp [k]
  rw [← Nat.prod_primeFactors_of_squarefree (R.free i hi h hh),
    ← Nat.prod_primeFactors_of_squarefree (R.free j hj h hh),s]
#print axioms visible

end
end PrimeWindows.Gap.RootBasis

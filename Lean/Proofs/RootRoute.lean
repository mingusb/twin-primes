module
public import RootBudget

@[expose] public section


namespace PrimeWindows.Gap.RootBasis
open Finset Localize Progression Erase Form TrialBounds Filter
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500


/-! Match the coordinates used in Erase.full to the assignments of the
preceding finite argument. No injectivity is required after projection. -/
variable {H : Finset ℕ} {x : ℕ} {R : Roots H x} {F : ℕ → ℕ → Site H}

def Routing (R : Roots H x) (F : ℕ → ℕ → Site H) : Prop :=
  ∀ r ∈ R.labels, ∀ h ∈ H, ∀ p,
    p ∈ (R.atMark r h).primeFactors ↔ p ∈ allPrimes x ∧ plain (F r p) = some h

theorem reindex (a : Routing R F) {r : ℕ} (hr : r ∈ R.labels)
    {M : Type} [CommMonoid M] (f : ℕ → ℕ → M) :
    (∏ h ∈ H, ∏ p ∈ (R.atMark r h).primeFactors, f p h) =
      ∏ p ∈ allPrimes x, ∏ h ∈ H, if plain (F r p)=some h then f p h else 1 := by
  rw [prod_comm (s:=allPrimes x)]
  refine prod_congr rfl ?_
  intro h hh
  rw [← prod_filter]
  have v : (R.atMark r h).primeFactors =
      (allPrimes x).filter fun p => plain (F r p) = some h := by
    ext p
    rw [mem_filter]
    exact a r hr h hh p
  rw [v]

theorem collapse {M : Type} [CommMonoid M] (a : Site H) (f : ℕ → M) :
    (∏ h ∈ H, if plain a=some h then f h else 1) =
      match a with | none => 1 | some h => f h.val := by
  cases a with
  | none => simp [plain]
  | some j => simp [plain,j.property]

theorem coords (a : Routing R F) {r : ℕ} (hr : r ∈ R.labels) (n : ℕ) :
    (∏ h ∈ H, column (R.atMark r h) (n+h)) = channel (allPrimes x) (F r) n := by
  unfold column channel
  rw [reindex a hr (fun p h => factor p (n+h))]
  apply prod_congr rfl
  intro p _
  rw [collapse]
  cases F r p <;> rfl

theorem number (a : Routing R F) {r : ℕ} (hr : r ∈ R.labels) :
    ∏ h ∈ H, R.atMark r h = num (occupied (allPrimes x) (F r)) := by
  have k : (∏ h ∈ H, R.atMark r h) =
      ∏ h ∈ H, ∏ p ∈ (R.atMark r h).primeFactors, p :=
    prod_congr rfl (fun i u => (Nat.prod_primeFactors_of_squarefree (R.free r hr i u)).symm)
  rw [k,reindex a hr (fun p _ => p),num,occupied,prod_filter]
  refine prod_congr rfl ?_
  intro p _
  rw [collapse (F r p) (fun _ => p)]
  cases F r p <;> simp
#print axioms coords
#print axioms number

end
end PrimeWindows.Gap.RootBasis

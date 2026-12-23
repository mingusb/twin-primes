module
public import RootChoice

@[expose] public section


namespace PrimeWindows.Gap.RootBasis
open Finset Localize Progression Erase Form TrialBounds Filter
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500


/-! Enlarge the actual list of distinct assignments to all assignments.
The enlargement is applied only to a nonnegative difference. -/
variable {α β : Type} [Fintype β] {P : Finset ℕ} {R : Finset α}
def Visible (P : Finset ℕ) (R : Finset α) (F : α → ℕ → β) :=
  ∀ i ∈ R, ∀ j ∈ R, (∀ p ∈ P, F i p = F j p) → i = j

theorem census (P : Finset ℕ) (f : ℕ → β → ℝ) :
    ∑ z : ↥P → β, ∏ p : ↥P, f p (z p) = ∏ p ∈ P, ∑ j, f p j := by
  rw [← prod_attach P (fun p => ∑ j, f p j)]
  exact (Fintype.prod_sum (κ:=fun _ : ↥P => β) (fun p : ↥P => f p)).symm

theorem net {F : α → ℕ → β} (v : Visible P R F)
    (f g : ℕ → β → ℝ) (pos : ∀ p j, 0 ≤ g p j) (order : ∀ p j, g p j ≤ f p j) :
    (∑ i ∈ R, ((∏ p ∈ P, f p (F i p)) - ∏ p ∈ P, g p (F i p))) ≤
      (∏ p ∈ P, ∑ j, f p j) - (∏ p ∈ P, ∑ j, g p j) := by
  classical
  let code := fun i (p : ↥P) => F i p.val
  have inj : Set.InjOn code R := by
    intro i hi j hj e
    exact v i hi j hj (fun p hp => congrFun e ⟨p,hp⟩)
  let w := fun z : ↥P → β => (∏ p : ↥P, f p (z p)) - ∏ p : ↥P, g p (z p)
  have eq (i : α) : w (code i) = (∏ p ∈ P, f p (F i p)) - ∏ p ∈ P, g p (F i p) :=
    congrArg₂ (· - ·) (prod_attach P (fun p => f p (F i p))) (prod_attach P (fun p => g p (F i p)))
  rw [← census P f,← census P g,← sum_sub_distrib]
  have b : ∀ i : ↥P → β, 0 ≤ w i := fun i =>
    sub_nonneg.mpr (less (fun p _ => pos _ _) (fun p _ => order _ (i p)))
  have l := sum_le_sum_of_subset_of_nonneg (f:=w) (subset_univ (R.image code)) (fun i _ _ => b i)
  rw [sum_image inj] at l
  simp only [eq] at l
  exact l

theorem fullNet {F : α → ℕ → β} (v : Visible P R F)
    (f : ℕ → β → ℝ) (pos : ∀ p j, 0 ≤ f p j) :
    (∑ i ∈ R, (∏ p ∈ P, f p (F i p))) ≤ ∏ p ∈ P, ∑ j, f p j := by
  classical
  let code := fun i (p : ↥P) => F i p.val
  have inj : Set.InjOn code R := by
    intro i hi j hj e
    exact v i hi j hj (fun p hp => congrFun e ⟨p,hp⟩)
  let w := fun z : ↥P → β => ∏ p : ↥P, f p (z p)
  have eq (i : α) : w (code i) = (∏ p ∈ P, f p (F i p)) :=
    prod_attach P (fun p => f p (F i p))
  rw [← census P f]
  have b : ∀ i : ↥P → β, 0 ≤ w i := fun i => prod_nonneg fun _ _ => pos _ _
  have l := sum_le_sum_of_subset_of_nonneg (f:=w) (subset_univ (R.image code)) (fun i _ _ => b i)
  rw [sum_image inj] at l
  simp only [eq] at l
  exact l

variable {H : Finset ℕ}
def duo (F : α → ℕ → Site H) (ij : α × α) (p : ℕ) : SitePair H :=
  (F ij.1 p,F ij.2 p)
theorem twice {F : α → ℕ → Site H} (v : Visible P R F) :
    Visible P (R ×ˢ R) (duo F) := by
  intro i hi j hj h
  obtain ⟨u,m⟩ := mem_product.mp hi
  obtain ⟨a,b⟩ := mem_product.mp hj
  exact Prod.ext (v _ u _ a fun p hp => congrArg Prod.fst (h p hp))
    (v _ m _ b fun p hp => congrArg Prod.snd (h p hp))

def diffMass (P : Finset ℕ) (F : α → ℕ → Site H) (i j : α) :=
  (∏ p ∈ P, price p (duo F (i,j) p)) - ∏ p ∈ P, clean p (duo F (i,j) p)
theorem diffBound {F : α → ℕ → Site H} (v : Visible P R F) :
    (∑ i ∈ R, ∑ j ∈ R, diffMass P F i j) ≤
    (∏ p ∈ P, gross H p) - ∏ p ∈ P, cleanTotal H p := by
  have e := net (twice v) price clean clean_nonneg costs
  rw [sum_product] at e
  exact e
#print axioms diffBound

end
end PrimeWindows.Gap.RootBasis

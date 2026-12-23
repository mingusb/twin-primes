module
public import RootDecay

@[expose] public section


namespace PrimeWindows.Gap.RootBasis
open Finset Localize Progression Erase Form TrialBounds Filter
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500


variable {H P : Finset ℕ}
def channel (P : Finset ℕ) (a : ℕ → Site H) (n : ℕ) :=
  ∏ p ∈ P, val p (plain (a p)) n
def avgChannel (P : Finset ℕ) (a b : ℕ → Site H) :=
  ∏ p ∈ P, mean p (plain (a p)) (plain (b p))

theorem same {p : ℕ} (a : Site H) (hp : Nat.Prime p) :
    mean p (plain a) (plain a) = (if a ≠ none then ((p:ℝ)-1)⁻¹ else 1) ∧
    0 ≤ mean p (plain a) (plain a) := by
  have u : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have t : 0 ≤ (p:ℝ)-1 := by linarith
  cases a <;> simp [plain,mean,one_div]
  exact_mod_cast hp.pos

theorem diag (pr : ∀ p ∈ P, Nat.Prime p) (a : ℕ → Site H) :
    avgChannel P a a = (↑(num (occupied P a)).totient:ℝ)⁻¹ := by
  have t (p : ℕ) (h : p ∈ occupied P a) := pr p (mem_filter.mp h).1
  rw [avgChannel,tot t,← prod_inv_distrib,occupied,prod_filter]
  exact prod_congr rfl (fun p h => (same (a p) (pr _ h)).1)

variable {R : Finset ℕ} {F : ℕ → ℕ → Site H}
def main (P : Finset ℕ) (F : ℕ → ℕ → Site H) (i j : ℕ) :=
  if i = j then (↑(num (occupied P (F i))).totient:ℝ)⁻¹ else 0

theorem diff_eq (pr : ∀ p ∈ P, Nat.Prime p) (v : Visible P R F)
    {i j : ℕ} (hi : i ∈ R) (hj : j ∈ R) :
    |avgChannel P (F i) (F j) - main P F i j| = diffMass P F i j := by
  by_cases eq : i=j
  · subst j
    simp only [diffMass,main,diag pr,ite_true,sub_self,abs_zero,duo,clean]
  · have u : ¬∀ p ∈ P, F i p = F j p := fun a => eq (v _ hi _ hj a)
    push Not at u
    obtain ⟨p,hp,d⟩ := u
    have z : (∏ p ∈ P, clean p (duo F (i,j) p)) = 0 :=
      prod_eq_zero hp (by simp [duo,clean,d])
    rw [diffMass,z,sub_zero,main,ite_eq_right eq,sub_zero,avgChannel,abs_prod]
    rfl

theorem sub {a b : ℕ → Site H} :
    occupied P a ∪ occupied P b ⊆ P := by
  intro i hi
  exact (mem_union.mp hi).elim (fun h => (mem_filter.mp h).1) (fun h => (mem_filter.mp h).1)

theorem skip {a b : ℕ → Site H} {p : ℕ} (hp : p ∈ P)
    (hi : p ∉ occupied P a ∪ occupied P b) : a p = none ∧ b p = none := by
  exact ⟨Classical.byContradiction fun q => hi (mem_union_left _ (mem_filter.mpr ⟨hp,q⟩)),
    Classical.byContradiction fun q => hi (mem_union_right _ (mem_filter.mpr ⟨hp,q⟩))⟩

theorem cut_down (a b : ℕ → Site H) (n : ℕ) :
    channel P a n * channel P b n =
      ∏ p ∈ occupied P a ∪ occupied P b, val p (plain (a p)) n * val p (plain (b p)) n := by
  rw [channel,channel,← prod_mul_distrib]
  exact (prod_subset sub fun p hp h => by
    obtain ⟨q,r⟩ := skip hp h
    simp [q,r,val,plain]).symm

theorem shorten (a b : ℕ → Site H) :
    avgChannel P a b =
      ∏ p ∈ occupied P a ∪ occupied P b, mean p (plain (a p)) (plain (b p)) := by
  unfold avgChannel
  exact (prod_subset sub fun p hp h => by
    obtain ⟨q,r⟩ := skip hp h
    simp [q,r,mean,plain]).symm
#print axioms diff_eq

end
end PrimeWindows.Gap.RootBasis

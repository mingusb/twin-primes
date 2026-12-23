module
public import StartTrial

@[expose] public section


namespace PrimeWindows.Gap.Frequency
open Finset Classical Filter Bare Guard Flanks Progression Extract RootBasis
noncomputable section
set_option maxHeartbeats 230000
set_option maxRecDepth 50000

open Localize Erase Form
variable {H R : Finset ℕ} {x p : ℕ} {φ : Test} {L K : ℝ} {F : ℕ → ℕ → Site H}


open TrialBounds Recompute FiniteRows Renewal Buchstab Knots
variable {D : ∀ t, Data H t}

theorem charge_identity (D : ∀ t, Data H t) (φ : Test) (c : ℕ → ℕ) (x : ℕ) :
    avg x φ c (fun n => (D x).T n * (hits H n).card) = Erase.charge φ c (D x) := by
  rw [← erase_average φ c D x]
  simp only [avg,primeSum,mul_assoc]

theorem joint_floor (adm : Admissible H) (size : H.card=34)
    (a : ∀ i ∈ samples H x, ∃ s : Schur.Losses, Moments (D x) φ (fun _ => i) s ∧
      adjusted s ≤ Erase.charge φ (fun _ => i) (D x)) :
    reserve0 < (old φ (D x)).pairMass ∧ reserve1 < (alt φ (D x)).pairMass := by
  have b (i : ℕ) (hi : i ∈ samples H x) :
      0.95537383807583 ≤ avg x φ (fun _ => i) (fun n => (D x).T n * (hits H n).card) ∧
      avg x φ (fun _ => i) (D x).W ≤ 0.95534898496820 ∧
      avg x φ (fun _ => i) (TrialBounds.changed (D x)) ≤ 0.95534895006331 := by
    obtain ⟨s,m,v⟩ := a i hi
    obtain ⟨z,⟨_,h⟩,_,k⟩ := enclosure s
    rw [charge_identity D]
    exact ⟨z.trans v,(costs m).1.trans h,(costs m).2.trans k⟩
  have p := pooled_lower (φ:=φ) (x:=x) (f:=fun n => (D x).T n * (hits H n).card)
    adm (fun i hi => (b i hi).1)
  have w := pooled_upper (φ:=φ) (x:=x) (f:=(D x).W) adm (fun i hi => (b i hi).2.1)
  have v := pooled_upper (φ:=φ) (x:=x) (f:=TrialBounds.changed (D x)) adm (fun i hi => (b i hi).2.2)
  exact ⟨stronger0 φ (D x) size p w,stronger φ (D x) size p v⟩

theorem uniform_compare (φ : Test) {D : ∀ x, Data H x} (u : RootBasis.Valid D) :
    ∀ e : ℝ, 0 < e → ∀ᶠ x in atTop, ∀ c : ℕ → ℕ, Match (D x) φ c e := by
  obtain ⟨size,K,k⟩ := u
  obtain ⟨L,h⟩ := lip φ
  intro e he
  filter_upwards [k,RootBasis.late,(error_zero L K).eventually (gt_mem_nhds he),
    grows.eventually (eventually_ge_atTop (H.sup id))] with x pairOfBounds t a z
  have g : ∀ i ∈ H, i ≤ cutoff x := fun i hi => (Finset.le_sup (f:=id) hi).trans z
  intro c f hf j hj
  exact (RootBasis.finite t h c g size pairOfBounds.1 pairOfBounds.2 f hf j hj).trans a.le

def Common (φ : Test) (D : ∀ t, Data H t) :=
  RootBasis.Valid D ∧
  (∀ᶠ t in atTop, ∀ i ∈ samples H t, ordinary (avg t φ (fun _ => i) (D t).firstBlock)) ∧
  ∃ m : Line → ℕ → ℝ, ∃ h : Profiles m,
    (∀ e : ℝ, 0 < e → ∀ᶠ t in atTop, Control (D t) (withColumns h) e) ∧
    ∀ᶠ t in atTop, ∀ i ∈ samples H t, primed (D t) φ (fun _ => i) (withColumns h)

theorem earned (adm : Admissible H) (a : Common φ D) :
    ∀ᶠ x in atTop, reserve0 < (old φ (D x)).pairMass ∧ reserve1 < (alt φ (D x)).pairMass := by
  obtain ⟨u,w,m,h,t,r⟩ := a
  have p : 0 < TrialBounds.tol/8 := by unfold TrialBounds.tol; positivity
  filter_upwards [uniform_compare φ u _ p,w,t _ p,r] with x i j k g
  apply joint_floor adm u.1
  intro a ha
  exact ⟨_,recover_moments (i _) (TrialBounds.first (j a ha)) k,g a ha⟩

#print axioms earned

end
end PrimeWindows.Gap.Frequency

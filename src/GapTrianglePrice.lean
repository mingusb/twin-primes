import GapSmoothTriangle
import GapRenewalBudget

/-! Feed the three simultaneous requirements into the same weighted
comparison as the counts and the integral estimates. -/
namespace PrimeWindows.Gap.Progression.Pool
open Finset Classical Multi SieveKit ShiftTransfer ShiftTest Benchmark SingleBase
noncomputable section

open Smooth

variable {x D : ℕ}

def found (x D d : ℕ) := ∃ z ∈ events x (Icc 156 D), z.2 = d

def tripleList := [choice0,choice1,choice2]

theorem tripleCompilation : ∀ H ∈ tripleList, ∃ r b, b ≤ 1000000 ∧ Shape r b H := by
  intro H h
  simp only [tripleList,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact ⟨_,_,by decide,ex0.fits⟩
  · exact ⟨_,_,by decide,ex1.fits⟩
  · exact ⟨_,_,by decide,ex2.fits⟩

theorem band_option {H : Finset ℕ} {i j : ℕ} (h : Triangle H i j) (req : Required H x D) :
    (∃ d ≤ 3600, d ≠ 156 ∧ Regular 29 d ∧ found x D d) ∨ found x D i ∨ found x D j := by
  obtain ⟨z,hz,u,r,v,t,lt,e⟩ := req
  rcases h.cases u r v t lt with f|q|q
  · refine .inl ⟨v-u,(condition h.fits r t lt).1,h.avoids u r v t,
      ⟨by omega,fun p hp dv => ?_⟩,z,hz,e.symm⟩
    exact hp.dvd_factorial.mp (hp.dvd_of_dvd_pow (dv.trans f))
  · exact .inr (.inl ⟨z,hz,e.symm.trans q⟩)
  · exact .inr (.inr ⟨z,hz,e.symm.trans q⟩)

theorem combines {A B C Z : Prop} (h : Z ∨ A ∨ B) (k : Z ∨ A ∨ C)
    (l : Z ∨ B ∨ C) : Z ∨ A ∧ B ∨ A ∧ C ∨ B ∧ C := by tauto

theorem triangle_in_band (src : LocalScores) (no : ¬RecursWithin 154) :
    ∃ k, ∀ x ≥ k, Ternary (found x 1000000) := by
  obtain ⟨a,ha⟩ := combine_marks src no tripleCompilation
  refine ⟨a,fun x hx => ?_⟩
  have m := ha x hx
  exact combines (band_option ex0 (m choice0 (by simp only [tripleList,List.mem_cons,true_or])))
    (band_option ex1 (m choice1 (by simp only [tripleList,List.mem_cons,true_or,or_true])))
    (band_option ex2 (m choice2 (by simp only [tripleList,List.mem_cons,true_or,or_true])))

theorem two_charges {a b : ℕ} (ha : found x D a) (hb : found x D b) (ne : a ≠ b)
    {p : ℕ → ℝ} (nn : ∀ d, 0 ≤ p d) :
    p a + p b ≤ ∑ z ∈ events x (Icc 156 D), p z.2 := by
  obtain ⟨u,hu,rfl⟩ := ha
  obtain ⟨v,hv,rfl⟩ := hb
  have neq : u ≠ v := fun h => ne (congrArg Prod.snd h)
  have sub : ({u,v} : Finset Event) ⊆ events x (Icc 156 D) := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl <;> assumption
  have r := sum_le_sum_of_subset_of_nonneg (f := fun z => p z.2) sub
    (fun z _ _ => nn z.2)
  simpa [neq] using r

def Claim.triple (h : Ternary (found x D)) (p : ℕ → ℝ) (v : ℝ)
    (nn : ∀ d, 0 ≤ p d) (ok : ∀ d ≤ 3600, 156 < d → Regular 29 d → v ≤ p d)
    (a : v ≤ p 372 + p 930) (b : v ≤ p 372 + p 1860)
    (c : v ≤ p 930 + p 1860) : Claim x D where
  due z := p z.2
  floor := v
  sound := by
    rcases h with ⟨d,hi,ne,r,z,hz,e⟩|⟨m,n⟩|⟨m,n⟩|⟨m,n⟩
    · have l := (mem_Icc.mp (mem_product.mp (mem_filter.mp hz).1).2).1
      subst d
      exact (ok _ hi (lt_of_le_of_ne l (Ne.symm ne)) r).trans (single_le_sum (f := fun z => p z.2) (fun _ _ => nn _) hz)
    · exact a.trans (two_charges m n (by decide) nn)
    · exact b.trans (two_charges m n (by decide) nn)
    · exact c.trans (two_charges m n (by decide) nn)

theorem triple154 (src : LocalScores) {H : Finset ℕ} (fit : Fit H)
    (supply : ∀ k, ∃ x ≥ k, Necessary x → Ternary (found x 1000000) →
      ∃ (s : Bare.Trial H) (u : ℝ), Renewal.Supports s u ∧ Accept x s u) :
    RecursWithin 154 := by
  by_contra no
  obtain ⟨a,ha⟩ := triangle_in_band src no
  apply no
  apply Renewal.all154 src fit
  intro k
  obtain ⟨x,l,q⟩ := supply (a+k)
  exact ⟨x,by omega,fun t => q t (ha x (by omega))⟩

#print axioms triangle_in_band
#print axioms Claim.triple
#print axioms triple154

end
end PrimeWindows.Gap.Progression.Pool

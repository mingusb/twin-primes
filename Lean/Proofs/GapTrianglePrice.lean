module
public import GapSmoothTriangle
public import GapRenewalBudget

@[expose] public section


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




#print axioms triangle_in_band

end
end PrimeWindows.Gap.Progression.Pool

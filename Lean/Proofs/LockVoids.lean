module
public import LockRates

@[expose] public section


namespace PrimeWindows.Gap.Extract.Modular
open Finset Progression Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 2800

namespace Last

variable {A B C D : Finset ℕ} {j : Z} {N U T h k : ℕ}

/-- Write the two vacant slots with multiplicity. They need not be
in two different classes. -/
theorem missing (len : A.card = 89) (a : ∀ i, mass A i ≤ 13) :
    ∃ s t : Z, ∀ i : Z, mass A i + (if s=i then 1 else 0) +
      (if t=i then 1 else 0) = 13 := by
  have small : ∀ f : Z → ℕ, (∑ i, f i) < 91 → ∃ i, f i < 13 := by
    intro f u
    by_contra! v
    have e := sum_le_sum (s:=univ) (fun i _ => v i)
    rw [sum_const,card_univ,ZMod.card,smul_eq_mul] at e
    omega
  obtain ⟨s,c⟩ := small (mass A) (by rw [total,len]; decide)
  let f := fun (i : Z) => mass A i + (if s=i then 1 else 0)
  have w : (∑ i, f i) = 90 := by simp [f,sum_add_distrib,total,len]
  have u (i : Z) : f i ≤ 13 := by
    by_cases e : s=i
    · subst i; simp [f];omega
    simpa [f,e] using a i
  obtain ⟨t,d⟩ := small f (by omega)
  let g := fun (i : Z) => f i + (if t=i then 1 else 0)
  have p : (∑ i, g i)=91 := by simp [g,sum_add_distrib,w]
  have cap (i : Z) (_ : i ∈ univ) : g i ≤ 13 := by
    by_cases e : t=i
    · subst i; simp [g];omega
    simpa [g,e] using u i
  refine ⟨s,t,fun i => (sum_eq_sum_iff_of_le cap).mp ?_ i (mem_univ _)⟩
  rw [p,sum_const,card_univ,ZMod.card,smul_eq_mul]

def voids (A : Finset ℕ) (s t : Z) :=
  ∀ i : Z, mass A i + (if s=i then 1 else 0) + (if t=i then 1 else 0) = 13

theorem boxes {s t : Z} (e : voids A s t) (D : Finset ℕ) (r : Z) :
    ways A D r + mass D (r-s) + mass D (r-t) = 13*D.card := by
  have q (i : Z) (_ : i ∈ univ) := congrArg (· * mass D (r-i)) (e i)
  have z := sum_congr rfl q
  simp only [Nat.add_mul,sum_add_distrib,ite_mul,one_mul,zero_mul,
    sum_ite_eq,mem_univ,ite_true,←mul_sum,reverse,total] at z
  rw [ways,partition]
  exact z

theorem residual_pair {s t : Z} (u : voids A s t) (tD : D.card=5596) (r : Z) :
    mass D (r-s) + mass D (r-t) ≤ mass (range (7*71428) \ sums A D) r + 1320 := by
  have h := deficit (N:=71428) A D r
  have e := boxes u D r
  omega

#print axioms missing
#print axioms residual_pair

end Last

end
end PrimeWindows.Gap.Extract.Modular

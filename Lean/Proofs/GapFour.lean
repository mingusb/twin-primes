module
public import GapResidue

@[expose] public section


/-! Four fixed sets cover the admissible endpoint residues for every
prime at least 73. Search is used for discovery only. -/
namespace PrimeWindows.Gap.Progression
open Finset Classical
noncomputable section

set_option maxHeartbeats 4500000
set_option maxRecDepth 4096

def Fit (H : Finset ℕ) :=
  H.card = 34 ∧ Admissible H ∧ ∀ h ∈ H, h ≤ 156 ∧ 2 ∣ h

def H0 : Finset ℕ :=
  [0,4,10,16,18,24,28,36,40,46,54,58,60,66,70,78,84,88,94,100,106,108,114,120,124,126,130,136,138,144,148,150,154,156].toFinset

theorem check0 : Fit H0 := by
  exact ⟨by decide +kernel,lift_check _ (by decide +kernel),by decide +kernel⟩

def H1 : Finset ℕ :=
  [0,4,6,10,12,16,24,30,34,40,42,46,52,54,60,66,72,76,82,84,90,94,100,112,114,126,130,132,136,142,144,150,154,156].toFinset

theorem check1 : Fit H1 := by
  exact ⟨by decide +kernel,lift_check _ (by decide +kernel),by decide +kernel⟩

def H2 : Finset ℕ :=
  [0,2,6,12,14,20,24,26,30,42,44,56,62,66,72,74,80,84,90,96,102,104,110,114,116,122,126,132,140,144,146,150,152,156].toFinset

theorem check2 : Fit H2 := by
  exact ⟨by decide +kernel,lift_check _ (by decide +kernel),by decide +kernel⟩

def H3 : Finset ℕ :=
  [0,2,6,8,12,18,20,26,30,32,36,42,48,50,56,62,68,72,78,86,90,96,98,102,110,116,120,128,132,138,140,146,152,156].toFinset

theorem check3 : Fit H3 := by
  exact ⟨by decide +kernel,lift_check _ (by decide +kernel),by decide +kernel⟩

theorem avoid_one {h : ℕ} (m : h ∈ H0) (lo : h ≠ 0) (hi : h ≠ 156) :
    ∃ H, Fit H ∧ h ∉ H := by
  have tiny : ∀ r ∈ H0, r ≠ 0 → r ≠ 156 → r ∉ H1 ∨ r ∉ H3 := by decide +kernel
  rcases tiny h m lo hi with b|b
  · exact ⟨H1,check1,b⟩
  · exact ⟨H3,check3,b⟩

theorem avoid73 {a : ℕ} (lo : ¬73 ∣ a) (hi : ¬73 ∣ a+156) :
    ∃ H, Fit H ∧ good H 73 a := by
  have tiny : ∀ r ∈ H0, ¬73 ∣ r → r%73 ≠ 156%73 →
      (∀ s ∈ H1, s%73 ≠ r%73) ∨ (∀ s ∈ H2, s%73 ≠ r%73) ∨ (∀ s ∈ H3, s%73 ≠ r%73) := by
    decide +kernel
  by_cases ok : good H0 73 a
  · exact ⟨_,check0,ok⟩
  unfold good at ok
  push Not at ok
  obtain ⟨r,m,d⟩ := ok
  have ban (s : ℕ) (dv : 73 ∣ a+s) : s%73 = r%73 :=
    Nat.ModEq.add_left_cancel' a (dv.modEq_zero_nat.trans d.modEq_zero_nat.symm)
  have l : ¬73 ∣ r := fun h => lo (by simpa only [Nat.add_sub_cancel] using Nat.dvd_sub d h)
  have u : r%73 ≠ 156%73 :=
    fun h => hi (Nat.modEq_zero_iff_dvd.mp (((show r ≡ 156 [MOD 73] from h).add_left a).symm.trans
      d.modEq_zero_nat))
  rcases tiny r m l u with b|b|b
  · exact ⟨_,check1,fun s ms dv => b s ms (ban _ dv)⟩
  · exact ⟨_,check2,fun s ms dv => b s ms (ban _ dv)⟩
  · exact ⟨_,check3,fun s ms dv => b s ms (ban _ dv)⟩

theorem apart {p a r s : ℕ} (hp : p.Prime) (big : 79 ≤ p)
    (c : r ≤ 156 ∧ 2 ∣ r) (d : s ≤ 156 ∧ 2 ∣ s)
    (x : p ∣ a+r) (y : p ∣ a+s) : r ≤ s := by
  by_contra! h
  have cp := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  have dv : 2*p ∣ r-s :=
    cp.mul_dvd_of_dvd_of_dvd (Nat.dvd_sub c.2 d.2)
      ((Nat.modEq_iff_dvd' h.le).mp
        (Nat.ModEq.add_left_cancel' a (y.modEq_zero_nat.trans x.modEq_zero_nat.symm)))
  have := Nat.le_of_dvd (by omega : 0 < r-s) dv
  omega

theorem cover {p a : ℕ} (hp : p.Prime) (big : 73 ≤ p)
    (lo : ¬p ∣ a) (hi : ¬p ∣ a+156) : ∃ H, Fit H ∧ good H p a := by
  by_cases small : p < 79
  · have v : ∀ i ∈ Ico 73 79, Nat.Prime i → i = 73 := by decide +kernel
    have e := v p (mem_Ico.mpr ⟨big,small⟩) hp
    subst p
    exact avoid73 lo hi
  by_cases ok : good H0 p a
  · exact ⟨_,check0,ok⟩
  unfold good at ok
  push Not at ok
  obtain ⟨r,m,x⟩ := ok
  obtain ⟨H,h,b⟩ := avoid_one m (by rintro rfl; simp [lo] at x)
    (by rintro rfl; exact hi x)
  refine ⟨H,h,?_⟩
  intro s hs y
  have c := check0.2.2 r m
  have d := h.2.2 s hs
  have e := le_antisymm (apart hp (by omega) c d x y) (apart hp (by omega) d c y x)
  exact b (e.symm ▸ hs)

#print axioms check0
#print axioms check1
#print axioms check2
#print axioms check3
#print axioms avoid_one
#print axioms avoid73
#print axioms apart
#print axioms cover

end
end PrimeWindows.Gap.Progression

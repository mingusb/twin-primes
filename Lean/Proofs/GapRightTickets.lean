module
public import GapBlockRoster
public import GapIndexSieve

@[expose] public section


/-! Each surviving block and class gives an admissible array, with
the same right-end residue regardless of which close mark hits. -/
namespace PrimeWindows.Gap.Progression.Right
open Finset Classical
open JointCRT Extract ShiftTest Bands
noncomputable section

def tip (i : ℕ) := 312 + 156*i

theorem good_at_tip {a i : ℕ} (ha : ∀ p ∈ fixedPrimes, ¬p ∣ a)
    (hi : i ∈ survivors movable (a+312) 156 6409) :
    ∀ p ∈ mods, ¬p ∣ a+tip i := by
  intro p hp v
  have d : ∀ q ∈ mods, q ∈ fixedPrimes ∨ q ∈ movable := by decide +kernel
  rcases d p hp with f|m
  · have t : p ∣ 156 := (show ∀ q ∈ fixedPrimes, q ∣ 156 by decide +kernel) p f
    have u : p ∣ tip i := by
      rw [show tip i = 156*(2+i) by unfold tip; ring]
      exact dvd_mul_of_dvd_left t _
    exact ha p f ((Nat.dvd_add_left u).mp v)
  · exact (mem_filter.mp hi).2 p m ((show a+tip i = a+312+156*i by unfold tip;omega) ▸ v)

theorem admissible_good {a : ℕ} {U : Finset ℕ} (c : U.card = 34)
    (g : ∀ p ∈ mods, good U p a) : Admissible U := by
  apply lift_check
  rw [c]
  intro p hp pp
  refine ⟨(p-a%p)%p,mem_range.mpr (Nat.mod_lt _ pp.pos),fun h m e => ?_⟩
  have v : h ≡ (p-a%p) [MOD p] := e
  have w : a ≡ a%p [MOD p] := (Nat.mod_mod ..).symm
  have z := w.add v
  rw [Nat.add_sub_of_le (Nat.mod_lt a pp.pos).le] at z
  exact g p (inc p hp pp) h m (Nat.modEq_zero_iff_dvd.mp (z.trans (dvd_refl p).modEq_zero_nat))

def app (r : Tag) (i : ℕ) := insert (tip i) r.sites

theorem usable {a i : ℕ} {r : Tag} (v : Verified r) (h : a ∈ relevant small side r)
    (hi : i ∈ survivors movable (a+312) 156 6409) :
    (app r i).card = 34 ∧ Admissible (app r i) ∧ ∀ p ∈ mods, good (app r i) p a := by
  obtain ⟨_,y,k⟩ := start_facts v h
  have z := good_at_tip k hi
  have g (p : ℕ) (m : p ∈ mods) : good (app r i) p a := by
    intro t u
    rcases mem_insert.mp u with rfl | u
    · exact z p m
    exact y p m t u
  have n : tip i ∉ r.sites := fun t => by
    have := v.2.2.1 _ t
    unfold tip at this
    omega
  have c : (app r i).card = 34 := by rw [app,card_insert_of_notMem n,v.2.1]
  exact ⟨c,admissible_good c g,g⟩

def tickets (a : ℕ) := survivors movable (a+312) 156 6409
def entries : Finset (Σ _a : ℕ, ℕ) := classSet.sigma tickets

theorem lower_count (A : Finset ℕ) (h : 191760 ≤ A.card) :
    591387840 ≤ (A.sigma tickets).card := by
  rw [card_sigma]
  have s : ∑ _a ∈ A, (3084:ℕ) ≤ ∑ a ∈ A, (tickets a).card :=
    sum_le_sum fun a _ => keep (a+312)
  rw [sum_const,smul_eq_mul] at s
  exact (Nat.mul_le_mul_right 3084 h).trans s

theorem many_entries : 591387840 ≤ entries.card := lower_count classSet class_count

#print axioms usable
#print axioms many_entries

end
end PrimeWindows.Gap.Progression.Right

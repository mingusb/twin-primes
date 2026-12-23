import OneProgression
import TriadCount

/-! Keep the residue of the successful translate. A bare theorem
asserting infinitely many translates can discard this information. -/
namespace PrimeWindows.Gap
open Finset Filter Progression Extract OneProgression
noncomputable section

/-- At every sufficiently large scale every eligible residue has a translate
with two prime entries. The choice of residue may change with the scale. -/
def Dyadic (k : ℕ) : Prop :=
  ∀ H : Finset ℕ, H.card = k → Admissible H →
    ∀ᶠ x : ℕ in atTop, ∀ c, eligible H (level x) c →
      ∃ n ∈ Ioc x (2*x), n ≡ c [MOD wheel (level x)] ∧ 1 < (hits H n).card

/-- It suffices to visit one tagged translate of each shifted tuple,
including arbitrary left padding. -/
def Tagged (k : ℕ) : Prop :=
  ∀ H : Finset ℕ, H.card = k → Admissible H →
    ∃ n : ℕ, ready H + 2 < n ∧ Filled H (cap H) n ∧ 1 < (hits H n).card

theorem Dyadic.tagged {k : ℕ} (pos : Dyadic k) : Tagged k := by
  intro H num adm
  obtain ⟨x, win, large, past⟩ := ((pos H num adm).and
    ((rises.eventually (eventually_ge_atTop (ready H))).and
      (eventually_ge_atTop (ready H+2)))).exists
  obtain ⟨c, ok, fill⟩ := available adm (level x)
  obtain ⟨n, m, residue, count⟩ := win c ok
  exact ⟨n, lt_of_le_of_lt past (mem_Ioc.mp m).1, fill large n residue, count⟩

theorem Tagged.meets {k : ℕ} (obtainHit : Tagged k) : Counts.MeetsAll k After := by
  intro H size adm
  obtain ⟨M, deadline'⟩ := deadline (range (H.sup id + 1))
  let S := H.image (fun x => 1*x+M)
  have count : S.card = k := by
    rw [show S = H.image (fun x => x+M) by simp [S]]
    rw [card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h),size]
  have ad : Admissible S := affine (fun p hp => Or.inr (adm p hp))
  have lo : ∀ i ∈ S, M ≤ i := by
    intro i hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    omega
  have up : ∀ i ∈ S, i ≤ cap S := fun _ v => le_sup (f := id) v
  obtain ⟨n, past, fill, many⟩ := obtainHit S count ad
  unfold ready at past
  obtain ⟨i,mi,j,mj,lt,a,u,v,z⟩ := first_gap lo up fill (by omega) (by omega) many
  obtain ⟨x,hx,rfl⟩ := mem_image.mp mi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp mj
  have b : y ≤ H.sup id := le_sup (f:=id) hy
  have r := deadline' _ _ _ u v z (mem_range.mpr (by omega))
  exact ⟨x,hx,y,hy,by omega,by convert r using 1; omega⟩

theorem fifty_sizes (ok : Dyadic 50) : 3471 ≤ Tally After 0 1000000 :=
  Modular.Triad.million ok.tagged.meets

#print axioms fifty_sizes
end
end PrimeWindows.Gap

module
public import GapPreceded
public import Weighted50

@[expose] public section


/-!
The common-leading-coefficient hypothesis is stated explicitly.
The extraction and covering theorems apply to *any* set of differences.
Ahmad, Hexagon 2612.03963v1, Proposition 5 and Lemma 6.
-/
namespace PrimeWindows.Gap.Extract.Counts
open Finset Progression Classical
noncomputable section

/-- No fixed prime factor in the product of the distinct linear forms. -/
def Linear (k : ℕ) : Prop :=
  ∀ (H : Finset ℕ), H.card = k → ∀ Q c : ℕ, 0 < Q →
    (∀ p : ℕ, p.Prime → ∃ t, good H p (c + Q * t)) →
    ∀ N : ℕ, ∃ t > N, 1 < (hits H (c + Q * t)).card

def MeetsAll (k : ℕ) (E : ℕ → Prop) : Prop :=
  ∀ H : Finset ℕ, H.card = k → Admissible H → Meets E H

theorem admissible_forms {H : Finset ℕ} {t c : ℕ}
    (adm : Admissible H) (el : eligible H t c) (p : ℕ) (hp : p.Prime) :
    ∃ j, good H p (c + wheel t * j) := by
  by_cases div : p ∣ wheel t
  · refine ⟨0,?_⟩
    simp only [mul_zero,add_zero]
    intro h mh eq
    exact hp.ne_one (((el.2 h mh).coprime_dvd_left eq).eq_one_of_dvd div)
  obtain ⟨a,avoid⟩ := choose_start adm hp
  obtain ⟨b,left,right⟩ := Nat.chineseRemainder (hp.coprime_iff_not_dvd.mpr div).symm c a
  have le : c ≤ b := by
    have l := Nat.mod_le b (wheel t)
    change b % wheel t = c % wheel t at left
    rwa [left,Nat.mod_eq_of_lt el.1] at l
  obtain ⟨j,rfl⟩ := (Nat.modEq_iff_exists_eq_add le).mp left.symm
  refine ⟨j,fun h mem dv => avoid h mem ?_⟩
  exact Nat.modEq_zero_iff_dvd.mp ((right.add_right h).symm.trans dv.modEq_zero_nat)

theorem fixed {k : ℕ} (src : Linear k) : MeetsAll k After := by
  intro H card adm
  obtain ⟨M,hM⟩ := deadline (range (H.sup id + 1))
  let S := H.image (fun x => 1*x+M)
  have size : S.card = k := by
    rw [show S = H.image (fun x => x+M) by simp [S]]
    rw [card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h),card]
  have ad : Admissible S := affine (fun p hp => Or.inr (adm p hp))
  have lo : ∀ i ∈ S, M ≤ i := by
    intro i hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    omega
  let D := S.sup id
  let t := tagPrime D D
  have up : ∀ i ∈ S, i ≤ D := fun _ v => le_sup (f := id) v
  obtain ⟨c,el,tag⟩ := simultaneous_tags ad up t le_rfl
  have pos : 0 < wheel t := lt_of_le_of_lt (Nat.zero_le c) el.1
  obtain ⟨j,b,many⟩ := src S size _ c pos (admissible_forms ad el) (t+2)
  have filled := tag (c + wheel t * j) (Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl c)).symm
  have le := Nat.le_mul_of_pos_left j pos
  have upper : tagPrime D D + 2 < c + wheel t * j := by change t+2 < _; omega
  obtain ⟨i,mi,l,ml,lt,a,u,v,z⟩ := first_gap lo up filled (by omega) (by omega) many
  obtain ⟨x,hx,rfl⟩ := mem_image.mp mi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp ml
  have by' : y ≤ H.sup id := le_sup (f := id) hy
  have after := hM _ _ _ u v z (mem_range.mpr (by omega))
  exact ⟨x,hx,y,hy,by omega,by convert after using 1; omega⟩

theorem dilate {k : ℕ} {E : ℕ → Prop} {n q : ℕ} {P : Finset ℕ} (src : MeetsAll k E)
    (pos : 0 < q) (w : Wins k P n)
    (all : ∀ p ∈ range (k+1), Nat.Prime p → p ∣ q ∨ p ∈ P) :
    Star (fun x => E (q*x)) n := by
  intro S hs
  obtain ⟨H,sub,c,hp⟩ := w S hs
  have ok : ∀ p : ℕ, p.Prime → p ∣ q ∨ misses H p := by
    intro p pr
    by_cases b : p < k+1
    · exact (all p (mem_range.mpr b) pr).imp_right (hp p)
    exact Or.inr (misses_large (by omega))
  have size : (H.image (fun x => q*x+0)).card = k := by
    rw [card_image_of_injective _ (by
      intro a b e
      simpa using Nat.eq_of_mul_eq_mul_left pos (Nat.add_right_cancel e)),c]
  obtain ⟨x,hx,y,hy,l,r⟩ := src _ size (affine ok)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  simp only [add_zero] at l r
  exact ⟨i,sub hi,j,sub hj,lt_of_mul_lt_mul_left l (Nat.zero_le _),by simpa only [Nat.mul_sub] using r⟩

theorem scales {E : ℕ → Prop} (src : MeetsAll 50 E) :
    Star E 291 ∧ Star (fun d => E (2*d)) 146 ∧ Star (fun d => E (6*d)) 98 := by
  refine ⟨?_, dilate src (by decide) Weighted50.state32766 (by decide +kernel),
    dilate src (by decide) Weighted50.state32764 (by decide +kernel)⟩
  intro S h
  obtain ⟨H,u,c,r⟩ := Weighted50.select S h
  exact (src H c r).enlarge u

theorem all_counts {E : ℕ → Prop} (src : MeetsAll 50 E) :
    (∀ L, L/290 ≤ Tally E 0 L ∧ L/145 ≤ Tally (fun d => E (2*d)) 0 L ∧
      L/97 ≤ Tally (fun d => E (6*d)) 0 L) ∧
    (∃ D, ∀ b L, L-D ≤ 290 * Tally E b L) ∧
    (∃ D, ∀ b L, L-D ≤ 145 * Tally (fun d => E (2*d)) b L) ∧
    (∃ D, ∀ b L, L-D ≤ 97 * Tally (fun d => E (6*d)) b L) := by
  obtain ⟨a,b,c⟩ := scales src
  exact ⟨fun L => ⟨lower_count a L,lower_count b L,lower_count c L⟩,
    uniform a, uniform b, uniform c⟩

theorem million (src : Linear 50) : 3448 ≤ Tally After 0 1000000 :=
  ((all_counts (fixed src)).1 1000000).1

#print axioms fixed
#print axioms all_counts
#print axioms million
end
end PrimeWindows.Gap.Extract.Counts

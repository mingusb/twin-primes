module
public import OneProgression

@[expose] public section


/-! A test for any argument based solely on which admissible patterns a
set of differences meets. The test set here is not a set of prime gaps. -/
namespace PrimeWindows.Gap.Extract.Barrier
open Finset Progression
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

def multiples (d : ℕ) := 210 ∣ d

theorem tally (L : ℕ) : Tally multiples 0 L = L / 210 := by
  classical
  unfold Tally
  rw [zero_add]
  have eq : (Ioc 0 L).filter multiples =
      (Ioc 0 (L/210)).image (fun x : ℕ => 210*x) := by
    ext d
    simp only [mem_filter, mem_image, mem_Ioc, multiples]
    constructor
    · rintro ⟨⟨u,h⟩,m,rfl⟩
      exact ⟨m,by omega,rfl⟩
    · rintro ⟨m,⟨a,b⟩,rfl⟩
      exact ⟨by omega,dvd_mul_right _ _⟩
  rw [eq,card_image_of_injective _ (fun x y h => by change 210*x = 210*y at h; omega), Nat.card_Ioc, Nat.sub_zero]

theorem obstruct {H : Finset ℕ} (adm : Admissible H) (avoid : ¬ Meets multiples H) :
    H.card ≤ 48 := by
  obtain ⟨c,⟨_,ok⟩,_⟩ := OneProgression.available adm 7
  have hw : wheel 7 = 210 := by decide +kernel
  rw [hw] at ok
  let R := (range 210).filter (fun d => d.Coprime 210)
  have size : R.card = 48 := by decide +kernel
  rw [← size]
  apply card_le_card_of_injOn (fun h => (c+h)%210)
  · intro h hh
    have t : Nat.gcd ((c+h)%210) 210 = 1 := by
      rw [← Nat.gcd_rec 210 (c+h), Nat.gcd_comm]
      exact ok h hh
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by norm_num)),t⟩
  · intro x hx y hy eq
    change (c+x)%210=(c+y)%210 at eq
    by_contra h
    apply avoid
    rcases lt_or_gt_of_ne h with a|a
    · exact ⟨x,hx,y,hy,a,by unfold multiples;omega⟩
    · exact ⟨y,hy,x,hx,a,by unfold multiples;omega⟩

theorem all_large (k : ℕ) (large : 48 < k) : Counts.MeetsAll k multiples := by
  intro H count adm
  by_contra h
  exact large.not_ge (count ▸ obstruct adm h)

theorem ceiling {k t : ℕ} (size : 48 < k)
    (rule : ∀ E : ℕ → Prop, Counts.MeetsAll k E → t ≤ Tally E 0 1000000) :
    t ≤ 4761 := by
  have cut := rule multiples (all_large k size)
  rw [tally] at cut
  exact cut

theorem no_transfer :
    ¬ (∀ E : ℕ → Prop, Counts.MeetsAll 50 E → 5596 ≤ Tally E 0 1000000) := by
  intro assume_all
  have want := ceiling (by decide) assume_all
  omega


end
end PrimeWindows.Gap.Extract.Barrier

import Gap156

/-! The 34-site threshold is geometrically sharp. Checking the six
primes through 13 suffices. Only test missing residues other than zero
after moving the leftmost site to the origin. -/
namespace PrimeWindows.Gap
open Finset

def fits33 : List ℕ → List ℕ → Bool
  | [], U => decide (U.length ≤ 33)
  | p :: ps, U => decide (U.length ≤ 33) || (List.range p).all fun r =>
      r == 0 || fits33 ps (U.filter fun i => i % p != r)

theorem fits33_sound {H : Finset ℕ} {b : ℕ} (adm : Admissible H)
    (mem : b ∈ H) (base : ∀ h ∈ H, b ≤ h)
    {ps U : List ℕ} (pr : ∀ p ∈ ps, Nat.Prime p)
    (inside : ∀ h ∈ H, h-b ∈ U) (ok : fits33 ps U = true) :
    H.card ≤ 33 := by
  have size (V : List ℕ) (sub : ∀ h ∈ H, h-b ∈ V) : H.card ≤ V.length := by
    have inj : Set.InjOn (fun h : ℕ => h-b) H := by
      intro x hx y hy e
      have ax := base x hx
      have ay := base y hy
      dsimp at e
      omega
    have cover : H.image (fun h => h-b) ⊆ V.toFinset := by
      intro z hz
      obtain ⟨x,m,rfl⟩ := mem_image.mp hz
      exact List.mem_toFinset.mpr (sub x m)
    rw [←card_image_of_injOn inj]
    exact (card_le_card cover).trans (List.toFinset_card_le _)
  induction ps generalizing U with
  | nil => exact (size U inside).trans (of_decide_eq_true ok)
  | cons p ps ih =>
    rw [fits33,Bool.or_eq_true] at ok
    rcases ok with done|step
    · exact (size U inside).trans (of_decide_eq_true done)
    have hp := pr p (List.mem_cons_self ..)
    obtain ⟨r,lt,skip⟩ := adm p hp
    let j := (p-b%p+r)%p
    have key (h : ℕ) (mh : h ∈ H) : (h-b)%p ≠ j := by
      intro eq
      have e : h-b ≡ p-b%p+r [MOD p] := eq
      have a := e.add_left b
      rw [Nat.add_sub_of_le (base h mh)] at a
      have f : b+(p-b%p+r) ≡ r [MOD p] := by
        have em : b ≡ b%p [MOD p] := Nat.mod_mod _ _ |>.symm
        refine (em.add_right _).trans ?_
        rw [←Nat.add_assoc,Nat.add_sub_of_le (Nat.mod_lt b hp.pos).le]
        exact (Nat.modulus_modEq_zero.add_right r).trans (by rw [zero_add])
      have res : h % p = r % p := a.trans f
      exact skip h mh (res.trans (Nat.mod_eq_of_lt lt))
    have nz : j ≠ 0 := by
      have h := key b mem
      rw [Nat.sub_self,Nat.zero_mod] at h
      exact h.symm
    have st := List.all_eq_true.mp step j (List.mem_range.mpr (Nat.mod_lt _ hp.pos))
    rw [Bool.or_eq_true] at st
    refine ih (fun q m => pr q (List.mem_cons_of_mem _ m)) ?_
      (st.resolve_left (by simp [nz]))
    exact fun h mh => List.mem_filter.mpr ⟨inside h mh, by simpa using key h mh⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem fits33_check : fits33 [2,3,5,7,11,13] (List.range 156) = true := by
  decide +kernel

theorem width34 {H : Finset ℕ} (adm : Admissible H) (many : 34 ≤ H.card) :
    ∃ i ∈ H, ∃ j ∈ H, 156 ≤ j-i := by
  by_contra! short
  have nz := card_pos.mp (show 0 < H.card by omega)
  have m := H.min'_mem nz
  have bound := fits33_sound (ps := [2,3,5,7,11,13]) (U := List.range 156) adm m (fun _ h => H.min'_le _ h) (by decide +kernel)
    (fun j hj => List.mem_range.mpr (short _ m j hj)) fits33_check
  omega

theorem no_fit154 {H : Finset ℕ} (adm : Admissible H)
    (short : ∀ i ∈ H, ∀ j ∈ H, j-i ≤ 154) : H.card ≤ 33 := by
  by_contra! large
  obtain ⟨i,hi,j,hj,m⟩ := width34 adm large
  exact absurd (short i hi j hj) (by omega)

#print axioms fits33_check
#print axioms width34
#print axioms no_fit154
end PrimeWindows.Gap

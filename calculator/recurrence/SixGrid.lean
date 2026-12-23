import Certified

/-!
The multiple-of-six benchmark with the unconditional 50-shift input.
The upper certificate is a finite pattern. The lower certificate tests all
possible missing residues after translating the smallest element to zero.
The optimality statement concerns deductions from MeetsAll alone.
See Ahmad, 2612.03963v1, Theorem 3, and the 34-shift test in GapNarrow.
-/
namespace PrimeWindows.Gap.SixGrid
open Finset Extract
set_option maxRecDepth 8192

def marks : Finset ℕ :=
  [0,2,3,5,7,8,10,13,14,15,17,19,22,23,24,27,28,29,30,33,34,35,40,44,45,47,
   48,49,50,52,54,55,57,58,59,62,63,65,68,69,70,72,73,78,79,80,82,83,84,85].toFinset.image (6*·)

set_option maxHeartbeats 12500000 in
theorem data : marks.card = 50 ∧ Admissible marks ∧
    ∀ i ∈ marks, i ≤ 510 ∧ 6 ∣ i :=
  ⟨by decide +kernel, lift_check _ (by decide +kernel), by decide +kernel⟩

theorem cover {E : ℕ → Prop} (hit : Counts.MeetsAll 50 E) {a : ℕ} (pos : 0 < a) :
    ∃ j ∈ Icc 1 85, E (a*(6*j)) := by
  obtain ⟨card,adm,loc⟩ := data
  have size : (marks.image (fun x => a*x+0)).card = 50 := by
    rw [card_image_of_injective _ (by
      intro b c e
      exact Nat.eq_of_mul_eq_mul_left pos (Nat.add_right_cancel e)),card]
  obtain ⟨x,hx,y,hy,l,r⟩ := hit _ size (affine (fun p hp => Or.inr (adm p hp)))
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  simp only [add_zero] at l r
  have lt := lt_of_mul_lt_mul_left l (Nat.zero_le _)
  obtain ⟨lim,dj⟩ := loc j hj
  obtain ⟨k,e⟩ := Nat.dvd_sub dj (loc i hi).2
  exact ⟨k,mem_Icc.mpr ⟨by omega,by omega⟩,by rw [← e,Nat.mul_sub]; exact r⟩

theorem after (a : ℕ) (pos : 0 < a) :
    ∃ j ∈ Icc 1 85, After (a*(6*j)) := cover hits50 pos

#print axioms after

def fits49 : List ℕ → List ℕ → Bool
  | [], U => decide (U.length ≤ 49)
  | p :: ps, U => decide (U.length ≤ 49) || (List.range p).all fun r =>
      r == 0 || fits49 ps (U.filter fun i => i % p != r)

theorem fits49_sound {H : Finset ℕ} {b : ℕ} (adm : Admissible H)
    (mem : b ∈ H) (base : ∀ h ∈ H, b ≤ h)
    {ps U : List ℕ} (pr : ∀ p ∈ ps, Nat.Prime p)
    (inside : ∀ h ∈ H, h-b ∈ U) (ok : fits49 ps U = true) :
    H.card ≤ 49 := by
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
    rw [fits49,Bool.or_eq_true] at ok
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

/-- Split the first two moduli before asking the kernel to reduce the
closed branches. This bounds the working set of each reduction. -/
private theorem branch (p : ℕ) (ps U : List ℕ)
    (all : ∀ r : ℕ, 0 < r → r < p → fits49 ps (U.filter fun i => i % p != r) = true) :
    fits49 (p :: ps) U = true := by
  rw [fits49,Bool.or_eq_true]
  refine Or.inr (List.all_eq_true.mpr ?_)
  intro r hr
  rw [Bool.or_eq_true]
  by_cases h : r = 0
  · exact Or.inl (by simp [h])
  exact Or.inr (all r (by omega) (List.mem_range.mp hr))

set_option maxHeartbeats 200000000 in
theorem ruled_out : fits49 [5,7,11,13,17,19] ((List.range 85).map (6*·)) = true := by
  apply branch
  intro i ip il
  apply branch
  intro j jp jl
  interval_cases i <;> interval_cases j <;> decide +kernel

theorem least {H : Finset ℕ} (a : Admissible H) (h : 50 ≤ H.card)
    (d : ∀ i ∈ H, ∀ j ∈ H, 6 ∣ j-i) :
    ∃ i ∈ H, ∃ j ∈ H, 510 ≤ j-i := by
  by_contra! short
  have ne := card_pos.mp (show 0 < H.card by omega)
  have lo := H.min'_mem ne
  have ub := fits49_sound (ps := [5,7,11,13,17,19]) (U := (List.range 85).map (6*·))
    a lo (fun _ hi => H.min'_le _ hi) (by decide +kernel) (fun j hj => by
      obtain ⟨k,e⟩ := d _ lo j hj
      have z := short _ lo j hj
      exact List.mem_map.mpr ⟨k,List.mem_range.mpr (by omega),e.symm⟩) ruled_out
  omega

/-- A model for the difference-set property, not a model for primes. -/
def outside (d : ℕ) := ¬ 6 ∣ d ∨ 510 ≤ d

theorem obstruction : Counts.MeetsAll 50 outside := by
  intro H c a
  by_contra b
  have div : ∀ i ∈ H, ∀ j ∈ H, 6 ∣ j-i := by
    intro i hi j hj
    by_cases h : i < j
    · by_contra t
      exact b ⟨i,hi,j,hj,h,Or.inl t⟩
    simp [Nat.sub_eq_zero_of_le (le_of_not_gt h)]
  obtain ⟨i,hi,j,hj,m⟩ := least a c.ge div
  exact b ⟨i,hi,j,hj,by omega,Or.inr m⟩

theorem sharp (n : ℕ) :
    (∀ E : ℕ → Prop, Counts.MeetsAll 50 E → ∀ a : ℕ, 0 < a →
      ∃ j ∈ Icc 1 n, E (a*(6*j))) ↔ 85 ≤ n := by
  constructor
  · intro rule
    obtain ⟨j,h,g⟩ := rule outside obstruction 1 (by decide)
    obtain ⟨_,b⟩ := mem_Icc.mp h
    rw [one_mul] at g
    have y := g.resolve_left (not_not.mpr (dvd_mul_right 6 j))
    omega
  · intro h E input a ha
    obtain ⟨j,hj,q⟩ := cover input ha
    obtain ⟨l,r⟩ := mem_Icc.mp hj
    exact ⟨j,mem_Icc.mpr ⟨l,r.trans h⟩,q⟩

#print axioms least
#print axioms sharp
end PrimeWindows.Gap.SixGrid

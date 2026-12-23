module
public import GapGuardMass

@[expose] public section


/-! Sieve the 34 marked integers and one other site. The other site
costs one additional excluded residue except at a collision. -/
namespace PrimeWindows.Gap.Guard
open Flanks Finset Classical ShiftTest.Facts.Sieve
noncomputable section

def deny (H : Finset ℕ) (j : ℤ) : Mask :=
  fun p => insert (-(j : ZMod p)) (H.image fun a : ℕ => -(a : ZMod p))

def wall (P : Finset ℕ) := ∏ p ∈ P, (1 - 1/(p:ℝ))^35
variable {H P : Finset ℕ} {D R Z M L p : ℕ} {j : ℤ}

theorem size_deny (size : H.card = 34) (small : ∀ a ∈ H, a ≤ D) (hi : D < p) :
    ((deny H j p).card = 34 ∧ collision H j p) ∨
    ((deny H j p).card = 35 ∧ ¬collision H j p) := by
  let V := H.image fun a : ℕ => -(a : ZMod p)
  have c : V.card = 34 := by
    apply Eq.trans _ size
    apply card_image_of_injOn
    intro a ha b hb k
    exact ((ZMod.natCast_eq_natCast_iff a b p).mp (neg_inj.mp k)).eq_of_lt_of_lt
      ((small a ha).trans_lt hi) ((small b hb).trans_lt hi)
  have e : -(j : ZMod p) ∈ V ↔ collision H j p := by
    unfold V collision delta
    rw [mem_image]
    simp only [neg_inj,← Int.natCast_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.cast_sub,Int.cast_natCast,sub_eq_zero]
    exact exists_congr fun a => and_congr_right fun _ => eq_comm
  change ((insert (-(j : ZMod p)) V).card = 34 ∧ _) ∨
    ((insert (-(j : ZMod p)) V).card = 35 ∧ _)
  by_cases h : -(j : ZMod p) ∈ V
  · exact Or.inl ⟨by rw [insert_eq_of_mem h,c],e.mp h⟩
  exact Or.inr ⟨by rw [card_insert_of_notMem h,c],mt e.mpr h⟩

theorem allowed {n k : ℕ} (clr : Clear H Z n) (pr : k.Prime) (late : Z < k)
    (at_j : (k:ℤ) = n+j) (primes : ∀ p ∈ P, Nat.Prime p) (limit : ∀ p ∈ P, p ≤ Z) :
    eligible (deny H j) P n := by
  intro p m no
  rcases mem_insert.mp no with e|e
  · have f : (k:ZMod p) = 0 := by
      have t := congrArg (fun u : ℤ => (u:ZMod p)) at_j
      simp only [Int.cast_natCast,Int.cast_add] at t
      rw [t,e,neg_add_cancel]
    have a := (Nat.dvd_prime pr).mp ((ZMod.natCast_eq_zero_iff ..).mp f)
    exact a.elim (primes p m).ne_one (fun eq => (lt_irrefl p) (((limit p m).trans_lt late).trans_eq eq.symm))
  obtain ⟨a,ha,k'⟩ := mem_image.mp e
  apply clr a ha p (primes p m) (limit p m)
  rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,←k',neg_add_cancel]

theorem one_local (size : H.card = 34) (small : ∀ a ∈ H, a ≤ D)
    (hi : D < p) (big : 140 < p) (j : ℤ) :
    1 ≤ (1+odds (deny H j) p) * ((1-1/(p:ℝ))^35 *
      (if collision H j p then fee p else 1)) := by
  have l : (140:ℝ) < p := by exact_mod_cast big
  have u : (0:ℝ) < p := by linarith
  have r : (0:ℝ) < p-35 := by linarith
  have v : (0:ℝ) < p-34 := by linarith
  have a := one_add_mul_le_pow (show (-2:ℝ) ≤ -(1/p:ℝ) from by
    have t : 1/(p:ℝ) < 1 := (div_lt_one u).mpr (by linarith)
    linarith) 35
  norm_num only [Nat.cast_ofNat,mul_neg,←sub_eq_add_neg] at a
  have id : (1+odds (deny H j) p) * (if collision H j p then fee p else 1) =
      (p:ℝ)/(p-35) := by
    rcases size_deny (j:=j) size small hi with ⟨c,e⟩|⟨c,e⟩
    · rw [ite_eq_left e,odds,c,fee]; push_cast; field_simp; ring
    rw [ite_eq_right e,odds,c]; push_cast; field_simp; ring
  rw [mul_comm ((1-1/(p:ℝ))^35),←mul_assoc,id]
  exact le_trans (by field_simp; linarith) (mul_le_mul_of_nonneg_left a (by positivity))

theorem extra {G : Finset ℕ}
    (size : H.card = 34) (small : ∀ a ∈ H, a ≤ D)
    (primes : ∀ p ∈ P, Nat.Prime p) (high : ∀ p ∈ P, D < p)
    (big : ∀ p ∈ P, 140 < p) (limit : ∀ p ∈ P, p ≤ Z)
    (z : 1 < Z) (cut : Z^280 ≤ M) (sub : G ⊆ range L)
    (good : ∀ n ∈ G, Clear H Z n ∧ ∃ k : ℕ, k.Prime ∧ Z < k ∧ (k:ℤ) = n+j) :
    (G.card:ℝ) ≤ 2*L * (wall P * factor H P j) + 4*(M:ℝ)^4 := by
  have c (p) (m : p ∈ P) : (deny H j p).card ≤ 35 := by
    rcases size_deny (j:=j) size small (high p m) with ⟨eq,_⟩|⟨eq,_⟩ <;> omega
  have safe : Safe (deny H j) P :=
    ⟨fun p m => ⟨primes p m,by have := big p m; omega,Nat.coprime_one_left _⟩,
       fun p m => by have := c p m; have := big p m; omega⟩
  have ok (n) (m : n ∈ G) : eligible (deny H j) P n := by
    obtain ⟨cl,k,v,b,e⟩ := good n m
    exact allowed cl v b e primes limit
  have u := upper safe z limit c cut sub ok
  have l : 1 ≤ full (deny H j) P * (wall P * factor H P j) := by
    unfold full wall factor
    rw [←prod_mul_distrib,←prod_mul_distrib]
    exact one_le_prod₀ fun p hp => one_local size small (high p hp) (big p hp) j
  apply u.trans
  apply add_le_add_left
  have pos : 0 < full (deny H j) P := zero_lt_one.trans_le (unit safe)
  rw [div_le_iff₀ pos,mul_assoc,mul_comm _ (full _ _)]
  exact le_mul_of_one_le_right (by positivity) l

#print axioms extra
end
end PrimeWindows.Gap.Guard

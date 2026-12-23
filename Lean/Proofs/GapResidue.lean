module
public import GapMany
public import Mathlib.NumberTheory.PrimeCounting

@[expose] public section


/-! Lift a prescribed start modulo one prime to the primorial used
for pre-sieving. The allowed residues for all the other primes follow
from admissibility. -/
namespace PrimeWindows.Gap.Progression
open Finset Classical
noncomputable section

def wheel (t : ℕ) := ∏ q ∈ Nat.primesLE t, q

def good (H : Finset ℕ) (p c : ℕ) : Prop := ∀ h ∈ H, ¬ p ∣ c+h

theorem choose_start {H : Finset ℕ} (adm : Admissible H) {p : ℕ} (hp : p.Prime) :
    ∃ a, good H p a := by
  obtain ⟨r,l,b⟩ := adm p hp
  refine ⟨p-r,fun h m eq => ?_⟩
  have same : p-r+h ≡ p-r+r [MOD p] := by
    rw [Nat.sub_add_cancel l.le]
    exact eq.modEq_zero_nat.trans Nat.modulus_modEq_zero.symm
  have res : h % p = r % p := Nat.ModEq.add_left_cancel' _ same
  exact b h m (res.trans (Nat.mod_eq_of_lt l))

theorem simultaneous (b : ℕ → ℕ) (S : Finset ℕ)
    (pr : ∀ q ∈ S, Nat.Prime q) :
    ∃ c < ∏ q ∈ S, q, ∀ q ∈ S, c ≡ b q [MOD q] := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | @insert p s ne ih =>
    have ps : ∀ q ∈ s, Nat.Prime q := fun q m => pr q (mem_insert_of_mem m)
    have hp := pr p (mem_insert_self _ _)
    have co : p.Coprime (∏ q ∈ s, q) :=
      Nat.coprime_prod_right_iff.mpr fun q m => (Nat.coprime_primes hp (ps q m)).mpr
        (by intro e; subst q; exact ne m)
    have nz : (∏ q ∈ s, q) ≠ 0 := prod_ne_zero_iff.mpr fun q m => (ps q m).ne_zero
    obtain ⟨c,_,h⟩ := ih ps
    let z := Nat.chineseRemainder co (b p) c
    rw [prod_insert ne]
    refine ⟨z.val, Nat.chineseRemainder_lt_mul co _ _ hp.ne_zero nz, ?_⟩
    intro q mq
    rcases mem_insert.mp mq with rfl|m
    · exact z.property.1
    · exact (z.property.2.of_dvd (dvd_prod_of_mem (fun i => i) m)).trans (h q m)

theorem lift {H : Finset ℕ} (adm : Admissible H) {p a t : ℕ}
    (hp : p.Prime) (tag : good H p a) (inside : p ≤ t) :
    ∃ c < wheel t, c ≡ a [MOD p] ∧ ∀ h ∈ H, (c+h).Coprime (wheel t) := by
  let S := Nat.primesLE t
  have pr (q : ℕ) (m : q ∈ S) := (Nat.mem_primesLE.mp m).2
  have pick (q : ℕ) : ∃ b, (q = p → b = a) ∧ (q.Prime → good H q b) := by
    by_cases h : q = p
    · exact ⟨a,fun _ => rfl,by subst q; exact fun _ => tag⟩
    by_cases hq : q.Prime
    · obtain ⟨z,v⟩ := choose_start adm hq
      exact ⟨z,fun eq => (h eq).elim,fun _ => v⟩
    exact ⟨0,fun eq => (h eq).elim,fun e => (hq e).elim⟩
  choose b e ok using pick
  obtain ⟨z,less,hz⟩ := simultaneous b S pr
  have mem : p ∈ S := Nat.mem_primesLE.mpr ⟨inside,hp⟩
  refine ⟨z,less,?_,?_⟩
  · rw [←e p rfl]
    exact hz p mem
  intro h mh
  apply Nat.coprime_prod_right_iff.mpr
  intro q mq
  apply Nat.Coprime.symm
  apply (pr q mq).coprime_iff_not_dvd.mpr
  intro div
  have modq : z ≡ b q [MOD q] := hz q mq
  exact ok q (pr q mq) h mh
    (Nat.modEq_zero_iff_dvd.mp ((modq.add_right h).symm.trans div.modEq_zero_nat))

theorem respects {n c p a t : ℕ} (hp : p.Prime) (inside : p ≤ t)
    (h : n ≡ c [MOD wheel t]) (e : c ≡ a [MOD p]) : n ≡ a [MOD p] := by
  have dv : p ∣ wheel t := dvd_prod_of_mem (fun i => i) (Nat.mem_primesLE.mpr ⟨inside,hp⟩)
  exact (h.of_dvd dv).trans e

#print axioms choose_start
#print axioms lift
#print axioms respects

end
end PrimeWindows.Gap.Progression

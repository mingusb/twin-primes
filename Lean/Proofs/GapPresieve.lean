module
public import GapLocalScore

@[expose] public section


/-! Use the auxiliary-prime construction of Banks, Freiberg and
Turnage-Butterbaugh inside a primorial score. Each unmarked site
gets a distinct prime larger than every offset in the window. -/
namespace PrimeWindows.Gap.Progression
open Finset Classical
noncomputable section

def tagPrime (D i : ℕ) := Nat.nth Nat.Prime (D+1+i)

theorem tag_prime (D i : ℕ) : (tagPrime D i).Prime := Nat.prime_nth_prime _

theorem tag_large (D i : ℕ) : D < tagPrime D i := by
  exact lt_of_lt_of_le (by omega : D < D+1+i)
    ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le _)

theorem tag_mono (D : ℕ) : StrictMono (tagPrime D) :=
  fun _ _ h => Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.add_lt_add_left h _)

def Filled (H : Finset ℕ) (D n : ℕ) : Prop :=
  ∀ i ≤ D, i ∉ H → tagPrime D i ∣ n+i

theorem pick_tags {D : ℕ} {H : Finset ℕ} (adm : Admissible H)
    (fits : ∀ h ∈ H, h ≤ D) (q : ℕ) :
    ∃ r, (q.Prime → good H q r) ∧
      ∀ i ≤ D, i ∉ H → tagPrime D i = q → q ∣ r+i := by
  by_cases active : ∃ i ≤ D, i ∉ H ∧ tagPrime D i = q
  · obtain ⟨i,hi,miss,eq⟩ := active
    have big : D < q := eq ▸ tag_large D i
    refine ⟨q-i,fun _ h a dv => ?_,fun j _ _ e => ?_⟩
    · have same : q-i+h ≡ q-i+i [MOD q] := by
        rw [Nat.sub_add_cancel (by omega : i ≤ q)]
        exact dv.modEq_zero_nat.trans Nat.modulus_modEq_zero.symm
      have he : h%q = i%q := Nat.ModEq.add_left_cancel' _ same
      rw [Nat.mod_eq_of_lt ((fits h a).trans_lt big),Nat.mod_eq_of_lt (hi.trans_lt big)] at he
      exact miss (he ▸ a)
    · have same := (tag_mono D).injective (e.trans eq.symm)
      rw [same,Nat.sub_add_cancel (hi.trans big.le)]
  have skip (i : ℕ) (hi : i ≤ D) (m : i ∉ H) (eq : tagPrime D i = q) :
      False := active ⟨i,hi,m,eq⟩
  by_cases pr : q.Prime
  · obtain ⟨z,hz⟩ := choose_start adm pr
    exact ⟨z,fun _ => hz, fun i l a e => (skip i l a e).elim⟩
  exact ⟨0,fun x => (pr x).elim,fun i l a e => (skip i l a e).elim⟩

theorem simultaneous_tags {D : ℕ} {H : Finset ℕ} (adm : Admissible H)
    (fits : ∀ h ∈ H, h ≤ D) (t : ℕ) (ht : tagPrime D D ≤ t) :
    ∃ c, eligible H t c ∧ ∀ n, n ≡ c [MOD wheel t] → Filled H D n := by
  let S := Nat.primesLE t
  have pr (q : ℕ) (m : q ∈ S) := (Nat.mem_primesLE.mp m).2
  choose b ok tag using pick_tags adm fits
  obtain ⟨c,lt,hc⟩ := simultaneous b S pr
  refine ⟨c,⟨lt,?_⟩,?_⟩
  · intro h mh
    apply Nat.coprime_prod_right_iff.mpr
    intro q mq
    apply Nat.Coprime.symm
    apply (pr q mq).coprime_iff_not_dvd.mpr
    intro dv
    exact ok q (pr q mq) h mh
      (Nat.modEq_zero_iff_dvd.mp (((hc q mq).add_right h).symm.trans dv.modEq_zero_nat))
  intro n hn i hi m
  have le := ((tag_mono D).monotone hi).trans ht
  have hp := tag_prime D i
  have mem : tagPrime D i ∈ S := Nat.mem_primesLE.mpr ⟨le,hp⟩
  exact Nat.modEq_zero_iff_dvd.mp (((respects hp le hn (hc _ mem)).add_right i).trans
    (tag _ i hi m rfl).modEq_zero_nat)

theorem Filled.inside {H : Finset ℕ} {D n i : ℕ} (f : Filled H D n)
    (large : tagPrime D D < n) (l : i ≤ D) (p : (n+i).Prime) : i ∈ H := by
  by_contra m
  have pr := tag_prime D i
  have lt := ((tag_mono D).monotone l).trans_lt large
  rcases (Nat.dvd_prime p).mp (f i l m) with e | e
  · exact pr.ne_one e
  omega

#print axioms simultaneous_tags
#print axioms Filled.inside


end
end PrimeWindows.Gap.Progression

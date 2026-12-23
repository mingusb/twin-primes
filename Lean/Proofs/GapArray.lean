module
public import GapSieveLoop

@[expose] public section


/-! Simultaneous congruences plus forced composite positions. The
modulus is squarefree and fixed while the prime interval moves. -/
namespace PrimeWindows.Gap.Progression.Right
open Finset Classical
open JointCRT Extract ShiftTest Bands
noncomputable section

theorem many_residues {D : ℕ} {H : Finset ℕ} (adm : Admissible H)
    (fits : ∀ h ∈ H, h ≤ D) {Q : Finset ℕ} {a : ℕ} (primesQ : ∀ p ∈ Q, Nat.Prime p) (le : ∀ p ∈ Q, p ≤ D)
    (r : ∀ p ∈ Q, good H p a) (t : ℕ) (ht : tagPrime D D ≤ t) :
    ∃ c, eligible H t c ∧ ∀ n, n ≡ c [MOD wheel t] → Filled H D n ∧ n ≡ a [MOD modulus Q] := by
  let S := Nat.primesLE t
  have pr (q : ℕ) (m : q ∈ S) := (Nat.mem_primesLE.mp m).2
  have pick (q : ℕ) : ∃ b, (q.Prime → good H q b) ∧ (q ∈ Q → b = a) ∧
      ∀ i ≤ D, i ∉ H → tagPrime D i = q → q ∣ b+i := by
    by_cases c : q ∈ Q
    · have low := le q c
      refine ⟨a,fun _ => r _ c,fun _ => rfl,fun i _ _ e => ?_⟩
      have s := tag_large D i
      omega
    obtain ⟨b,ok,v⟩ := pick_tags adm fits q
    exact ⟨b,ok,fun e => (c e).elim,v⟩
  choose b ok atp tag using pick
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
  intro n hn
  refine ⟨?_,?_⟩
  swap
  · apply JointCRT.merge primesQ
    intro p m
    have lt := tag_large D D
    have v := (le p m).trans (lt.le.trans ht)
    rw [← atp p m]
    exact respects (primesQ p m) v hn (hc p (Nat.mem_primesLE.mpr ⟨v,primesQ _ m⟩))
  intro i hi m
  have le := ((tag_mono D).monotone hi).trans ht
  have pi := tag_prime D i
  have mem : tagPrime D i ∈ S := Nat.mem_primesLE.mpr ⟨le,pi⟩
  exact Nat.modEq_zero_iff_dvd.mp (((respects pi le hn (hc _ mem)).add_right i).trans
    (tag _ i hi m rfl).modEq_zero_nat)

theorem choose_block (src : LocalScores) {H : Finset ℕ} {D m : ℕ}
    (card : H.card = 34) (adm : Admissible H) (fits : ∀ h ∈ H, h ≤ D) {Q : Finset ℕ} {a : ℕ}
    (primesQ : ∀ p ∈ Q, Nat.Prime p) (le : ∀ p ∈ Q, p ≤ D) (r : ∀ p ∈ Q, good H p a) (hm : 0 < m) :
    ∃ x₀, ∀ x ≥ x₀, ∃ n, interval m x n ∧ Filled H D n ∧ n ≡ a [MOD modulus Q] ∧
      tagPrime D D < n ∧ 1 < (hits H n).card := by
  have all (t : ℕ) : ∃ c, tagPrime D D ≤ t →
      eligible H t c ∧ ∀ n, n ≡ c [MOD wheel t] → Filled H D n ∧ n ≡ a [MOD modulus Q] := by
    by_cases h : tagPrime D D ≤ t
    · obtain ⟨c,hc⟩ := many_residues adm fits primesQ le r t h
      exact ⟨c, fun _ => hc⟩
    exact ⟨0, fun e => (h e).elim⟩
  choose f hf using all
  obtain ⟨k,b⟩ := src H card adm m hm (tagPrime D D) f (fun t h => (hf t h).1)
  refine ⟨max k (tagPrime D D),fun x hx => ?_⟩
  obtain ⟨t,l,⟨z⟩⟩ := b x (by omega)
  obtain ⟨n,hn,many⟩ := z.multiple
  obtain ⟨win,res⟩ := z.keep n hn
  exact ⟨n,win,((hf t l).2 n res).1,((hf t l).2 n res).2,lt_of_le_of_lt (by omega) win.1,many⟩

#print axioms choose_block

end
end PrimeWindows.Gap.Progression.Right

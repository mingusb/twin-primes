module
public import GapPresieveDensity
public import GapEndpoint154

@[expose] public section


/-! Enforce a whole squarefree system of congruences in one application
of the weighted estimate. Separate choices for the same pattern are
compatible. Choices for distinct patterns need a new check. -/
namespace PrimeWindows.Gap.Progression
open Finset Classical
noncomputable section

namespace JointCRT
open Bare

def modulus (Q : Finset ℕ) := ∏ p ∈ Q, p

theorem all_good {H : Finset ℕ} (adm : Admissible H)
    {Q : Finset ℕ} {a : ℕ → ℕ} (ok : ∀ q ∈ Q, good H q (a q))
    {t : ℕ} (inc : Q ⊆ Nat.primesLE t) :
    ∃ c, eligible H t c ∧ ∀ q ∈ Q, c ≡ a q [MOD q] := by
  let S := Nat.primesLE t
  have pr (q : ℕ) (m : q ∈ S) := (Nat.mem_primesLE.mp m).2
  have pick (q : ℕ) : ∃ b, (q ∈ Q → b = a q) ∧ (q.Prime → good H q b) := by
    by_cases h : q ∈ Q
    · exact ⟨a q,fun _ => rfl,fun _ => ok q h⟩
    by_cases hq : q.Prime
    · obtain ⟨z,v⟩ := choose_start adm hq
      exact ⟨z,fun m => (h m).elim,fun _ => v⟩
    exact ⟨0,fun m => (h m).elim,fun e => (hq e).elim⟩
  choose b e goodb using pick
  obtain ⟨z,less,hz⟩ := simultaneous b S pr
  refine ⟨z,⟨less,?_⟩,fun q m => ?_⟩
  · intro h mh
    apply Nat.coprime_prod_right_iff.mpr
    intro q mq
    apply Nat.Coprime.symm
    apply (pr q mq).coprime_iff_not_dvd.mpr
    intro div
    have modq : z ≡ b q [MOD q] := hz q mq
    exact goodb q (pr q mq) h mh
      (Nat.modEq_zero_iff_dvd.mp ((modq.add_right h).symm.trans div.modEq_zero_nat))
  rw [←e q m]
  exact hz _ (inc m)

theorem realize (src : LocalScores) (no : ¬RecursWithin 154) {H Q : Finset ℕ}
    (fit : Fit H) {m : ℕ} (pos : 0 < m) (pr : ∀ q ∈ Q, Nat.Prime q)
    (a : ℕ → ℕ) (ok : ∀ q ∈ Q, good H q (a q)) :
    ∃ k, ∀ x ≥ k, ∃ n ∈ starts m x, ∀ q ∈ Q, n ≡ a q [MOD q] := by
  let y := Q.sup id
  have all (t : ℕ) : ∃ c, y ≤ t → eligible H t c ∧ ∀ q ∈ Q, c ≡ a q [MOD q] := by
    by_cases l : y ≤ t
    · have incl : Q ⊆ Nat.primesLE t := fun q h =>
        Nat.mem_primesLE.mpr ⟨le_trans (le_sup (f := id) h) l,pr _ h⟩
      obtain ⟨c,v⟩ := all_good fit.2.1 ok incl
      exact ⟨c,fun _ => v⟩
    exact ⟨0,fun e => (l e).elim⟩
  choose f hf using all
  obtain ⟨k,b⟩ := src H fit.1 fit.2.1 m pos y f (fun t h => (hf t h).1)
  obtain ⟨d,apart⟩ := separation no
  refine ⟨max k d,fun x hx => ?_⟩
  obtain ⟨t,l,⟨z⟩⟩ := b x (by omega)
  obtain ⟨n,hn,two⟩ := z.multiple
  obtain ⟨win,res⟩ := z.keep n hn
  have left := win.1
  have right := (Nat.le_mul_of_pos_left _ pos).trans_lt win.2
  refine ⟨n,mem_filter.mpr ⟨mem_Ioc.mpr ⟨left,by omega⟩,win,
    endpoints fit apart (by omega) two⟩,fun q h => ?_⟩
  exact respects (pr q h) ((le_sup (f := id) h).trans l) res ((hf t l).2 q h)

#print axioms all_good
#print axioms realize
end JointCRT

end
end PrimeWindows.Gap.Progression

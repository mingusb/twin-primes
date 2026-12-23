module
public import GapTrianglePrice

@[expose] public section


/-! Impose an extra residue at a small prime while excluding every
unmarked site by distinct larger primes. -/
namespace PrimeWindows.Gap.Progression
open Finset Classical
noncomputable section

theorem simultaneous_residues {D : ℕ} {H : Finset ℕ} (adm : Admissible H)
    (fits : ∀ h ∈ H, h ≤ D) {p a : ℕ} (hp : p.Prime) (le : p ≤ D)
    (r : good H p a) (t : ℕ) (ht : tagPrime D D ≤ t) :
    ∃ c, eligible H t c ∧ ∀ n, n ≡ c [MOD wheel t] → Filled H D n ∧ n ≡ a [MOD p] := by
  let S := Nat.primesLE t
  have pr (q : ℕ) (m : q ∈ S) := (Nat.mem_primesLE.mp m).2
  have pick (q : ℕ) : ∃ b, (q.Prime → good H q b) ∧ (q = p → b = a) ∧
      ∀ i ≤ D, i ∉ H → tagPrime D i = q → q ∣ b+i := by
    by_cases c : q = p
    · subst q
      refine ⟨a,fun _ => r,fun _ => rfl,fun i _ _ e => ?_⟩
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
  · have lt := tag_large D D
    have v : p ≤ t := by omega
    rw [← atp p rfl]
    exact respects hp v hn (hc p (Nat.mem_primesLE.mpr ⟨v,hp⟩))
  intro i hi m
  have le := ((tag_mono D).monotone hi).trans ht
  have pi := tag_prime D i
  have mem : tagPrime D i ∈ S := Nat.mem_primesLE.mpr ⟨le,pi⟩
  exact Nat.modEq_zero_iff_dvd.mp (((respects pi le hn (hc _ mem)).add_right i).trans
    (tag _ i hi m rfl).modEq_zero_nat)

theorem select_assigned (src : LocalScores) {H : Finset ℕ} {D m : ℕ}
    (card : H.card = 34) (adm : Admissible H) (fits : ∀ h ∈ H, h ≤ D) {p a : ℕ}
    (hp : p.Prime) (le : p ≤ D) (r : good H p a) (hm : 0 < m) :
    ∃ x₀, ∀ x ≥ x₀, ∃ n, interval m x n ∧ Filled H D n ∧ n ≡ a [MOD p] ∧
      tagPrime D D < n ∧ 1 < (hits H n).card := by
  have all (t : ℕ) : ∃ c, tagPrime D D ≤ t →
      eligible H t c ∧ ∀ n, n ≡ c [MOD wheel t] → Filled H D n ∧ n ≡ a [MOD p] := by
    by_cases h : tagPrime D D ≤ t
    · obtain ⟨c,hc⟩ := simultaneous_residues adm fits hp le r t h
      exact ⟨c, fun _ => hc⟩
    exact ⟨0, fun e => (h e).elim⟩
  choose f hf using all
  obtain ⟨k,b⟩ := src H card adm m hm (tagPrime D D) f (fun t h => (hf t h).1)
  refine ⟨max k (tagPrime D D),fun x hx => ?_⟩
  obtain ⟨t,l,⟨z⟩⟩ := b x (by omega)
  obtain ⟨n,hn,many⟩ := z.multiple
  obtain ⟨win,res⟩ := z.keep n hn
  exact ⟨n,win,((hf t l).2 n res).1,((hf t l).2 n res).2,lt_of_le_of_lt (by omega) win.1,many⟩

theorem right_residue (src : LocalScores) {H : Finset ℕ} {D m : ℕ}
    (card : H.card = 34) (adm : Admissible H) (fits : ∀ h ∈ H, h ≤ D) {p a : ℕ}
    (hp : p.Prime) (le : p ≤ D) (r : good H p a) (hm : 0 < m) :
    ∃ x₀, ∀ x ≥ x₀, ∃ n, interval m x n ∧ n ≡ a [MOD p] ∧
      ∃ i ∈ H, ∃ j ∈ H, i < j ∧ Consecutive (n+i) (n+j) := by
  obtain ⟨k,hk⟩ := select_assigned src card adm fits hp le r hm
  refine ⟨k,fun x hx => ?_⟩
  obtain ⟨n,win,f,res,big,many⟩ := hk x hx
  obtain ⟨i,mi,j,mj,lt,p,q⟩ := two_hits many
  obtain ⟨r,rj,g⟩ := shorten p q (by omega)
  have a := g.2.2.1
  have h := fits j mj
  have pos : n+(r-n) = r := by omega
  have inside := f.inside big (by omega : r-n ≤ D) (pos.symm ▸ g.2.1 : Nat.Prime (n+(r-n)))
  exact ⟨n,win,res,i,mi,r-n,inside,by omega,by rwa [pos]⟩

#print axioms right_residue

end
end PrimeWindows.Gap.Progression

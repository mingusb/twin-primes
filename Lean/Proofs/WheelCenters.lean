module
public import BrunCenters

@[expose] public section


/-! A wheel is used only after proving both neighbours are too large
to equal any of its moduli. It need not test the primality of a row. -/
namespace PrimeWindows.Brun
open Finset

variable {a b : ℕ}

theorem interval (a b : ℕ) : Inside (centers a b) a b :=
  fun _ h => mem_Ico.mp (mem_filter.mp h).1

theorem limits : ∀ p ∈ primes, 2 < p ∧ p ≤ 400 := by
  unfold primes
  decide +kernel

theorem valid_wheel (h : 402 ≤ a) : Safe (centers a b) := by
  intro x hx
  obtain ⟨i,l,r⟩ := mem_filter.mp hx
  have xb := (mem_Ico.mp i).1
  have miss {n d : ℕ} (prime : n.Prime) (high : 400 < n)
      (dl : 1 < d) (dh : d ≤ 400) : ¬d ∣ n := by
    intro k
    rcases prime.eq_one_or_self_of_dvd d k with e|e <;> omega
  have avoid (d : ℕ) (dl : 1 < d) (dh : d ≤ 400) :
      ¬d ∣ x-1 ∧ ¬d ∣ x+1 :=
    ⟨miss l (by omega) dl dh,miss r (by omega) dl dh⟩
  constructor
  · have g := avoid 2 (by decide) (by decide)
    have t := avoid 3 (by decide) (by decide)
    have e : 2 ∣ x := by omega
    have y : 3 ∣ x := by
      have m := Nat.mod_add_div x 3
      have n := Nat.mod_lt x (by decide : 0 < 3)
      have v : x%3 = 0 ∨ x%3 = 1 ∨ x%3 = 2 := by omega
      rcases v with v | v | v
      · exact Nat.dvd_of_mod_eq_zero v
      · exact absurd (show 3 ∣ x-1 from ⟨x/3,by omega⟩) t.1
      · exact absurd (show 3 ∣ x+1 from ⟨x/3+1,by omega⟩) t.2
    rw [Nat.modEq_zero_iff_dvd]
    exact (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd e y
  · intro p hp
    obtain ⟨lo,hi⟩ := limits p hp
    obtain ⟨u,v⟩ := avoid p (by omega) hi
    constructor
    · intro e
      exact u ((Nat.modEq_iff_dvd' (show 1 ≤ x by omega)).mp e.symm)
    · intro e
      have q := e.add_right 1
      rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at q
      exact v (Nat.modEq_zero_iff_dvd.mp
        (q.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p))))

def lines (ks : List ℕ) := ks.map pick
def radial (ks : List ℕ) (n : ℕ) := best (lines ks) n

theorem location (ks : List ℕ) (ha : 402 ≤ a) :
    Enclosed (centers a b) a b (radial ks (centers a b).card) := by
  apply combined (interval a b)
  intro h hh
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hh
  exact bound (valid_wheel ha) (certified k)

#print axioms location

end PrimeWindows.Brun

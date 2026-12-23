module
public import GapIndexCost

@[expose] public section


/-! Finite inclusion and exclusion along a whole progression.
The recursion uses only integer arithmetic. Its bound applies to all
first terms, without enumerating their residues. -/
namespace PrimeWindows.Gap.Progression.Right
open Finset Classical
open JointCRT Extract ShiftTest Bands
noncomputable section

def countBox : List ℕ → ℕ → ℕ × ℕ
  | [],n => (n,n)
  | p::ps,n =>
    if n ≤ 1 then (0,n) else
    let v := countBox ps n
    (v.1 - (countBox ps ((n-1)/p+1)).2, v.2 - (countBox ps (n/p)).1)

theorem split_count (p : ℕ) (L : List ℕ) (a d n : ℕ) :
    (removed L a d n p).card + (survivors (p::L) a d n).card = (survivors L a d n).card := by
  have z : survivors (p::L) a d n =
      (survivors L a d n).filter fun i => ¬p ∣ a+d*i := by
    ext i
    simp [survivors,and_comm,and_left_comm]
  rw [z]
  exact card_filter_add_card_filter_not ..

theorem countBox_sound (L : List ℕ) (a d n : ℕ) (ne : L.Nodup)
    (pr : ∀ p ∈ L, Nat.Prime p ∧ Nat.Coprime p d) :
    (countBox L n).1 ≤ (survivors L a d n).card ∧
    (survivors L a d n).card ≤ (countBox L n).2 := by
  induction L generalizing a d n with
  | nil => simp [survivors,countBox]
  | cons p L ih =>
    rw [countBox]
    split
    · exact ⟨Nat.zero_le _,(card_filter_le ..).trans_eq (card_range _)⟩
    obtain ⟨np,nl⟩ := List.nodup_cons.mp ne
    obtain ⟨pp,co⟩ := pr p (List.mem_cons_self ..)
    have lo (q) (m : q ∈ L) := pr q (List.mem_cons_of_mem _ m)
    have other (q) (m : q ∈ L) : Nat.Prime q ∧ Nat.Coprime q (d*p) := by
      obtain ⟨u,v⟩ := lo q m
      have diff : q ≠ p := fun h => np (h ▸ m)
      exact ⟨u,v.mul_right ((Nat.coprime_primes u pp).mpr diff)⟩
    obtain ⟨b,sm,big⟩ := cost_band a pp.pos co L n
    obtain ⟨l,r⟩ := ih a d n nl lo
    have x := (ih b (d*p) (n/p) nl other).1.trans sm
    have y := big.trans (ih b (d*p) ((n-1)/p+1) nl other).2
    have w := split_count p L a d n
    dsimp only
    omega

def movable : List ℕ := [73,31,29,23,19,17,11,7,5]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 8192 in
theorem evaluated : countBox movable 6409 = (3084,3199) := by decide +kernel

theorem keep (a : ℕ) : 3084 ≤ (survivors movable a 156 6409).card := by
  have u := countBox_sound movable a 156 6409 (by decide +kernel) (by decide +kernel)
  rw [evaluated] at u
  exact u.1

#print axioms keep

end
end PrimeWindows.Gap.Progression.Right

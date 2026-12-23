module
public import GapOccupied

@[expose] public section


/-! The label of the chosen pair can be recovered from its size and
its right prime. The preceding primes are distinct as well. -/
namespace PrimeWindows.Gap.Progression.Right
open Finset Classical
open JointCRT Extract ShiftTest Bands
noncomputable section
open Multi Benchmark

abbrev Code := (Σ _a : ℕ, ℕ)

def Covered (x M : ℕ) (c : Code) := ∃ z, Located x M c.1 c.2 z

theorem recover {x M : ℕ} {z : Event} {i j : Code}
    (a : i.1 < modulus mods) (b : j.1 < modulus mods)
    (f : Located x M i.1 i.2 z) (g : Located x M j.1 j.2 z) : i = j := by
  obtain ⟨r,i⟩ := i
  obtain ⟨s,j⟩ := j
  obtain ⟨_,l,u,m,_⟩ := f
  obtain ⟨_,v,w,k,_⟩ := g
  change tip i-154 ≤ z.2 at l
  change tip j-154 ≤ z.2 at v
  change z.2 ≤ tip i at u
  change z.2 ≤ tip j at w
  have e : i=j := by unfold tip at l u v w;omega
  subst j
  have h : r%modulus mods=s%modulus mods := Nat.ModEq.add_right_cancel' (tip i) (m.symm.trans k)
  rw [Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b] at h
  change r = s at h
  rw [h]

theorem start_unique {z w : Event} {x : ℕ} (a : z ∈ longer 1 x 1000000)
    (b : w ∈ longer 1 x 1000000) (p : z.1 = w.1) : z = w := by
  have g := (facts (mem_filter.mp (mem_filter.mp a).1).1).2.2
  have h := (facts (mem_filter.mp (mem_filter.mp b).1).1).2.2
  rw [p] at g
  exact Prod.ext p (Nat.add_left_cancel (unique_next g h))

theorem pair_price {E : Finset Code} (fit : ∀ i ∈ E, i.1 < modulus mods)
    {x M : ℕ} (ok : ∀ i ∈ E, Covered x M i) :
    E.card ≤ (longer 1 x 1000000).card ∧
    (near M x).card + E.card ≤ (primes x).card := by
  unfold Covered at ok
  choose! f h using ok
  have inside (i) (hi : i ∈ E) := (h _ hi).1
  have inj : Set.InjOn f (E : Set Code) := by
    intro i hi j hj u
    apply recover (fit i hi) (fit j hj) (h i hi)
    rw [u]
    exact h j hj
  constructor
  · exact card_le_card_of_injOn f inside inj
  have prev (i) (hi : i ∈ E) :
      ∃ r ∈ primes x \ near M x, Consecutive r (f i).1 := by
    obtain ⟨r,hr,g,t⟩ := (h i hi).2.2.2.2
    refine ⟨r,mem_sdiff.mpr ⟨mem_filter.mpr ⟨hr,g.1⟩,?_⟩,g⟩
    intro t'
    obtain ⟨_,_,z,l,u,v⟩ := mem_filter.mp t'
    exact g.2.2.2 z l (by omega) v
  choose! r w using prev
  have rinj : Set.InjOn r (E : Set Code) := by
    intro i hi j hj e
    have p := (w i hi).2
    rw [e] at p
    exact inj hi hj (start_unique (inside i hi) (inside j hj) (unique_next p (w j hj).2))
  have v : E.card ≤ (primes x \ near M x).card :=
    card_le_card_of_injOn r (fun i hi => (w i hi).1) rinj
  have sub : near M x ⊆ primes x := by
    intro n hn
    obtain ⟨m,r,_⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨m,r⟩
  rw [card_sdiff_of_subset sub] at v
  have := card_le_card sub
  omega

#print axioms pair_price

end
end PrimeWindows.Gap.Progression.Right

module
public import GapLocale

@[expose] public section


/-! Count each prime that precedes an isolated pair only once.
This tightens a different input to the price test from the
right-end residue argument, so their deductions add. -/
namespace PrimeWindows.Gap.Progression.Bands
open Finset Classical Multi SieveKit ShiftTransfer ShiftTest Benchmark
noncomputable section

open Extract Pool
variable {x M L : ℕ}

theorem unique_next {a b c : ℕ} (g : Consecutive a b) (h : Consecutive a c) : b = c := by
  rcases lt_trichotomy b c with l|l|l
  · exact (h.2.2.2 b g.2.2.1 l g.2.1).elim
  · exact l
  exact (g.2.2.2 c h.2.2.1 l h.2.1).elim

theorem vacancies (M x L : ℕ) :
    (near M x).card + Tally (WitnessAt M x) 0 L ≤ (primes x).card := by
  let T := (Ioc 0 (0+L)).filter (WitnessAt M x)
  have sub : near M x ⊆ primes x := by
    intro n hn
    obtain ⟨m,r,_⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨m,r⟩
  have key : ∀ d ∈ T, ∃ a ∈ primes x \ near M x, ∃ p q,
      Consecutive a p ∧ Consecutive p q ∧ q-p = d := by
    intro d hd
    obtain ⟨a,ha,p,_,q,g,h,t,e⟩ := (mem_filter.mp hd).2
    refine ⟨a,mem_sdiff.mpr ⟨mem_filter.mpr ⟨ha,g.1⟩,?_⟩,p,q,g,h,e⟩
    intro q'
    obtain ⟨_,_,r,l,b,z⟩ := mem_filter.mp q'
    exact g.2.2.2 r l (by omega) z
  choose! f h using key
  have inj : Set.InjOn f (T : Set ℕ) := by
    intro i hi j hj b
    obtain ⟨p,q,g,r,u⟩ := (h i hi).2
    obtain ⟨s,t,l,y,v⟩ := (h j hj).2
    rw [b] at g
    obtain rfl := unique_next g l
    obtain rfl := unique_next r y
    omega
  have b := card_le_card (show T.image f ⊆ primes x \ near M x by
    intro y hy
    obtain ⟨i,m,rfl⟩ := mem_image.mp hy
    exact (h i m).1)
  rw [card_image_of_injOn inj,card_sdiff_of_subset sub] at b
  have c := card_le_card sub
  change (near M x).card + T.card ≤ _
  omega

def extraCap {N : ℕ} (reserve : N ≤ Tally (WitnessAt M x) 0 L)
    (p : Bounds ((primes x).card:ℝ)) : Bounds ((near M x).card:ℝ) :=
  ⟨0,p.hi - N,Nat.cast_nonneg _,by
    have l := (Nat.add_le_add_left reserve _).trans (vacancies M x L)
    exact le_sub_iff_add_le.mpr (le_trans (by exact_mod_cast l) p.upper)⟩

structure Linked (x : ℕ) : Prop extends Joint x where
  far : 5555 ≤ Tally (WitnessAt 1000000 x) 0 1000000

theorem linked (src : LocalScores) (no : ¬RecursWithin 154) :
    ∃ k, ∀ x ≥ k, Linked x := by
  obtain ⟨a,h⟩ := joint src no
  obtain ⟨b,v⟩ := local_density src 1000000 1000000
  exact ⟨a+b,fun x hx => ⟨h x (by omega),v x (by omega)⟩⟩

def chain (l : Linked x) (v : Table x) (a : FiniteFeeds x) (c : Option (Feeds x))
    (p : Bounds ((primes x).card:ℝ)) (t : Bounds ((near 1000000 x).card:ℝ)) : Table x :=
  merge l.toJoint v a c (t.merge (extraCap l.far p))

theorem chain_bound (l : Linked x) (v : Table x) (a : FiniteFeeds x) (c : Option (Feeds x))
    (p : Bounds ((primes x).card:ℝ)) (t : Bounds ((near 1000000 x).card:ℝ)) :
    (chain l v a c p t).Retains v ∧
    (chain l v a c p t).nearby.hi ≤ min (t.hi-249955) (p.hi-255510) := by
  obtain ⟨r,h⟩ := updated l.toJoint v a c (t.merge (extraCap l.far p))
  refine ⟨r,h.trans ?_⟩
  change min t.hi (p.hi - (↑(5555:ℕ):ℝ)) - 249955 ≤ _
  apply le_min
  · gcongr; exact min_le_left ..
  have m := min_le_right t.hi (p.hi - (↑(5555:ℕ):ℝ))
  rw [show ((5555:ℕ):ℝ) = 5555 by norm_num] at m ⊢
  linarith only [m]

theorem cost_link (l : Linked x) {s : Finset ℕ} (sub : s ⊆ band x) {a : ℕ}
    (modulo : ∀ n ∈ s, n%14640915779490 = a) {B : ℝ} {f : ℕ → ℝ} (nn : 0 ≤ B)
    (cap : ∀ n ∈ s, f n ≤ B) (large : 3 ≤ x) (v : Table x)
    (p : Bounds ((primes x).card:ℝ)) (t : Bounds ((near 1000000 x).card:ℝ)) :
    charge s f ≤ B * (min (t.hi-325230) (p.hi-330785) - v.twins.lo) := by
  have q := one_full_class l.toJoint sub modulo nn cap large v (t.merge (extraCap l.far p))
  refine q.trans (mul_le_mul_of_nonneg_left ?_ nn)
  change min t.hi (p.hi - (↑(5555:ℕ):ℝ)) - v.twins.lo - 325230 ≤ _
  have a := min_le_left t.hi (p.hi - (↑(5555:ℕ):ℝ))
  have b := min_le_right t.hi (p.hi - (↑(5555:ℕ):ℝ))
  rw [show ((5555:ℕ):ℝ) = 5555 by norm_num] at a b ⊢
  rw [le_sub_iff_add_le]
  exact le_min (by linarith only [a]) (by linarith only [b])

theorem chain154 (src : LocalScores) {H : Finset ℕ} (fit : Fit H)
    (supply : ∀ k, ∃ x ≥ k, Linked x →
      (∃ v : Table x, 0 < v.twins.lo) ∨
      ∃ (s : Bare.Trial H) (u : ℝ), Renewal.Supports s u ∧ Accept x s u) :
    RecursWithin 154 := by
  by_contra no
  obtain ⟨a,ha⟩ := linked src no
  apply no
  apply direct154 src fit
  intro k
  obtain ⟨x,l,t⟩ := supply (a+k)
  exact ⟨x,by omega,fun _ => t (ha x (by omega))⟩

#print axioms cost_link
#print axioms chain154

end
end PrimeWindows.Gap.Progression.Bands

module
public import GapEndAssembly

@[expose] public section


/-! Push the lower count for larger gaps backwards into the upper
count at distance 156. Then feed it to the twin count and reciprocal
sum reconciliation before pricing the weighted pairs. -/
namespace PrimeWindows.Gap.Progression.Bands
open Finset Classical Multi SieveKit ShiftTransfer ShiftTest Benchmark
noncomputable section

variable {x m D N : ℕ}

theorem separate (le : 156 ≤ D) :
    (near 156 x).card + (longer m x D).card ≤ (near D x).card := by
  have mon : near 156 x ⊆ near D x := by
    intro n h
    obtain ⟨a,p,q,i,j,v⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨a,p,q,i,by omega,v⟩
  have sub : (longer m x D).image Prod.fst ⊆ near D x \ near 156 x := by
    intro n hn
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hn
    have l := (longer_facts hz).1
    obtain ⟨a,r,g⟩ := facts (mem_filter.mp (mem_filter.mp hz).1).1
    have u := (mem_Icc.mp r).2
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨a,g.1,_,g.2.2.1,Nat.add_le_add_left u _,g.2.1⟩,?_⟩
    intro e
    obtain ⟨_,_,q,i,j,v⟩ := mem_filter.mp e
    exact g.2.2.2 q i (by omega) v
  have inj : Set.InjOn Prod.fst (↑(longer m x D) : Set Event) := by
    intro u hu v hv
    exact unique (mem_filter.mp (mem_filter.mp hu).1).1 (mem_filter.mp (mem_filter.mp hv).1).1
  have count := card_le_card sub
  rw [card_image_of_injOn inj,card_sdiff_of_subset mon] at count
  have u := card_le_card mon
  omega

def capped (le : 156 ≤ D) (lengths : N ≤ (longer m x D).card)
    (top : Bounds ((near D x).card:ℝ)) : Bounds ((near 156 x).card:ℝ) :=
  ⟨0,top.hi - N,Nat.cast_nonneg _,by
    have l := (Nat.add_le_add_left lengths _).trans (separate le)
    exact le_sub_iff_add_le.mpr (le_trans (by exact_mod_cast l) top.upper)⟩

def combine (v : Table x) (le : 156 ≤ D) (long : N ≤ (longer m x D).card)
    (top : Bounds ((near D x).card:ℝ)) : Table x :=
  Table.link {v with nearby := v.nearby.merge (capped le long top)} []

theorem feeds (v : Table x) (le : 156 ≤ D) (long : N ≤ (longer m x D).card)
    (top : Bounds ((near D x).card:ℝ)) :
    (combine v le long top).Retains v ∧
    (combine v le long top).nearby.hi ≤ top.hi-N := by
  let y := {v with nearby := v.nearby.merge (capped le long top)}
  have g := Table.retain_link y []
  refine ⟨g.comp ⟨⟨le_rfl,le_rfl⟩,Table.retain_merge _ _,⟨le_rfl,le_rfl⟩⟩,?_⟩
  exact g.2.1.2.trans (min_le_right ..)

theorem all_costs (v : Table x) (le : 156 ≤ D) (long : N ≤ (longer m x D).card)
    (top : Bounds ((near D x).card:ℝ)) {A : Finset ℕ} (f : ℕ → ℝ)
    (sub : A ⊆ band x) {c : ℝ} (nn : 0 ≤ c) :
    ((combine v le long top).cost f sub c nn).value ≤ (v.cost f sub c nn).value := by
  have q := (feeds v le long top).1
  exact tightening (s := A) (b := f) nn q.2.1 q.1

theorem residual {p a t : ℕ} (pos : 0 < m) (le : 156 ≤ D) {s : Finset ℕ} (sub : s ⊆ band x)
    (modulo : ∀ n ∈ s, n%p = a) {M : ℝ} {f : ℕ → ℝ} (nn : 0 ≤ M)
    (cap : ∀ n ∈ s, f n ≤ M) (long : N ≤ (longer m x D).card)
    (cls : t ≤ ((starts m x).image (fun n => n%p)).card)
    (large : 3 ≤ x) (v : Table x) (top : Bounds ((near D x).card:ℝ)) :
    charge s f ≤ M * (top.hi - v.twins.lo - (N + ((t-1:ℕ):ℝ))) := by
  have h := card_le_card (Ledger.from_marks (m := m) (x := x) (p := p)
    pos (le_refl 156) (Subset.refl ((starts m x).image (fun n => n%p))))
  rw [card_disjSum] at h
  have enough := (cls.trans (Nat.le_add_right _ _)).trans h
  have b := Ledger.by_one_class le_rfl sub modulo nn cap enough large v (capped le long top)
  unfold capped at b
  simpa only [sub_sub,add_comm,add_left_comm,add_assoc] using b

#print axioms separate
#print axioms feeds
#print axioms all_costs
#print axioms residual

end
end PrimeWindows.Gap.Progression.Bands

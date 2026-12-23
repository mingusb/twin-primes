module
public import GapGuardWidth
public import GapSixWidth

@[expose] public section


/-! A stronger notion of preceding gap. A fixed gap follows a gap
longer than floor(c log x) at least b*x/log^34 x times along an
unbounded sequence of dyadic intervals. -/
namespace PrimeWindows.Gap.Flanks
open Bare Guard Finset Classical Progression Extract
noncomputable section
variable {H : Finset ℕ} {n D R x : ℕ}

def before (d x R : ℕ) := (Ioc x (2*x)).filter fun p =>
  ∃ a, Consecutive a p ∧ Consecutive p (p+d) ∧ R < p-a

def Follows (d : ℕ) : Prop :=
  ∃ c > (0:ℝ), ∃ b > (0:ℝ), ∀ B, ∃ x : ℕ, B < x ∧
    AtRate b x (before d x ⌊c * Real.log x⌋₊).card

theorem first (quiet : Quiet H D R n) (late : 2+R < n)
    (two : 1 < (hits H n).card) (small : ∀ a ∈ H, a ≤ D) :
    ∃ i ∈ H, ∃ j ∈ H, i < j ∧ ∃ a, Consecutive a (n+i) ∧
      Consecutive (n+i) (n+j) ∧ R < n+i-a := by
  obtain ⟨u,hu,v,hv,b,p,q⟩ := two_hits two
  have ne : (hits H n).Nonempty := ⟨u,mem_filter.mpr ⟨hu,p⟩⟩
  let i := (hits H n).min' ne
  have mi : i ∈ hits H n := min'_mem _ _
  obtain ⟨m,r⟩ := mem_filter.mp mi
  have s : i ≤ u := min'_le _ _ (mem_filter.mpr ⟨hu,p⟩)
  have high := small v hv
  obtain ⟨a,lt,z⟩ := previous (by omega : 2 < n-R) (by omega : n-R ≤ n+i) r (by
    intro t g h w
    obtain ⟨k,hk,rfl⟩ := quiet t w (by omega) (by omega)
    have l : i ≤ k := min'_le _ _ (mem_filter.mpr ⟨hk,w⟩)
    omega)
  obtain ⟨y,ub,g⟩ := shorten r q (by omega)
  have l := g.2.2.1
  obtain ⟨k,hk,rfl⟩ := quiet y g.2.1 (by omega) (by omega)
  exact ⟨i,m,k,hk,by omega,a,z,g,by omega⟩

def pairs (H : Finset ℕ) := (H ×ˢ H).filter fun b => b.1 < b.2

/-- Each hit in the chosen pair determines the translation from its
start. Multiplicity is bounded by the number of possible index pairs. -/
theorem counting {T : Finset ℕ} (small : ∀ a ∈ H, a ≤ D)
    (h : ∀ n ∈ T, x < n ∧ n+D ≤ 2*x ∧ 2+R < n ∧
      1 < (hits H n).card ∧ Quiet H D R n) :
    T.card ≤ ∑ b ∈ pairs H, (before (b.2-b.1) x R).card := by
  let f := fun b : ℕ × ℕ => (before (b.2-b.1) x R).image fun p => p-b.1
  have sub : T ⊆ (pairs H).biUnion f := by
    intro n m
    obtain ⟨l,u,late,two,q⟩ := h n m
    obtain ⟨i,hi,j,hj,b,a,p,g,v⟩ := first q late two small
    have up := small i hi
    refine mem_biUnion.mpr ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,b⟩,
      mem_image.mpr ⟨n+i,?_,Nat.add_sub_cancel ..⟩⟩
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,a,p,by
      simpa only [show n+i+(j-i)=n+j by omega] using g,v⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))

theorem choose {T : Finset ℕ} {b : ℝ} (size : H.card = 34)
    (small : ∀ a ∈ H, a ≤ D)
    (h : ∀ n ∈ T, x < n ∧ n+D ≤ 2*x ∧ 2+R < n ∧
      1 < (hits H n).card ∧ Quiet H D R n)
    (rate : AtRate b x T.card) (p : 0 < b) (l : 0 < x) :
    ∃ w ∈ pairs H, AtRate (b/1156) x (before (w.2-w.1) x R).card := by
  let f := fun w : ℕ × ℕ => (before (w.2-w.1) x R).card
  have k := counting small h
  have ne : (pairs H).Nonempty := by
    by_contra e
    rw [not_nonempty_iff_eq_empty.mp e,sum_empty] at k
    have q := rate.mono k
    unfold AtRate at q
    rw [Nat.cast_zero,zero_mul] at q
    exact (mul_pos p (by exact_mod_cast l : (0:ℝ)<x)).not_ge q
  obtain ⟨w,m,maxi⟩ := exists_max_image _ f ne
  have cnt : (pairs H).card ≤ 1156 :=
    (card_le_card (show pairs H ⊆ H ×ˢ H from filter_subset _ _)).trans
      (by rw [card_product,size])
  have u : T.card ≤ 1156 * f w := by
    have t := sum_le_sum maxi
    rw [sum_const,smul_eq_mul] at t
    exact k.trans (t.trans (Nat.mul_le_mul_right _ cnt))
  have v := rate.mono u
  refine ⟨w,m,?_⟩
  change AtRate (b/1156) x (f w)
  unfold AtRate at v ⊢
  push_cast at v
  linarith only [v]

theorem infinite_choice {α : Type} (s : Finset α) (r : α → ℕ → Prop)
    (h : ∀ B : ℕ, ∃ x > B, ∃ w ∈ s, r w x) :
    ∃ w ∈ s, ∀ B : ℕ, ∃ x > B, r w x := by
  induction s using Finset.induction_on with
  | empty => obtain ⟨_,_,w,m,_⟩ := h 0; exact (notMem_empty w m).elim
  | @insert w s _ ih =>
    by_cases u : ∀ B : ℕ, ∃ x > B, r w x
    · exact ⟨w,mem_insert_self ..,u⟩
    push Not at u
    obtain ⟨t,stop⟩ := u
    obtain ⟨a,m,y⟩ := ih (by
      intro B
      obtain ⟨x,j,b,k,v⟩ := h (B+t)
      refine ⟨x,by omega,b,?_,v⟩
      rcases mem_insert.mp k with eq|hs
      · subst b
        exact (stop x (by omega) v).elim
      exact hs)
    exact ⟨a,mem_insert_of_mem m,y⟩

#print axioms first
#print axioms choose
end
end PrimeWindows.Gap.Flanks

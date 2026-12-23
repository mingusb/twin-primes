module
public import FactTarget

@[expose] public section


/-! All labels and all measurements are parameters. A profile records the
entire list of outcomes, in order. The overlap is the best possible weighted
classification error with access only to that profile. For two nonempty
populations, choose u = #B and v = #A. Dividing the overlap by #A * #B
then gives one minus the total variation distance. -/
namespace ShiftTest.Facts
open Finset Classical
noncomputable section

abbrev Reading := ℕ → ℕ

def profile (fs : List Reading) (p : ℕ) : List ℕ := fs.map fun f => f (p+2)

def mass (fs : List Reading) (A : Finset ℕ) (key : List ℕ) :=
  (A.filter fun p => profile fs p = key).card

def keys (fs : List Reading) (A B : Finset ℕ) := (A ∪ B).image (profile fs)

def overlap (fs : List Reading) (A B : Finset ℕ) (u v : ℕ) :=
  ∑ k ∈ keys fs A B, min (u * mass fs A k) (v * mass fs B k)

def tally (fs : List Reading) (A : Finset ℕ) (test : List ℕ → Prop) :=
  (A.filter fun p => test (profile fs p)).card

def loss (fs : List Reading) (A B : Finset ℕ) (u v : ℕ)
    (accept : List ℕ → Prop) :=
  u * tally fs A (fun k => ¬ accept k) + v * tally fs B accept

def optimal (fs : List Reading) (A B : Finset ℕ) (u v : ℕ) (k : List ℕ) : Prop :=
  v * mass fs B k ≤ u * mass fs A k

private theorem group_mass (fs : List Reading) (A K : Finset ℕ) (h : A ⊆ K)
    (test : List ℕ → Prop) :
    tally fs A test =
      ∑ k ∈ K.image (profile fs), if test k then mass fs A k else 0 := by
  have g : ∀ p ∈ A, profile fs p ∈ K.image (profile fs) :=
    fun p hp => mem_image_of_mem _ (h hp)
  have e := sum_fiberwise_of_maps_to g (fun p => if test (profile fs p) then 1 else (0:ℕ))
  have f : ∀ k, (∑ p ∈ A with profile fs p = k,
        if test (profile fs p) then 1 else (0:ℕ)) =
      if test k then mass fs A k else 0 := by
    intro k
    rw [sum_congr rfl (g:=fun _ => if test k then 1 else 0)
      (fun i hi => by rw [(mem_filter.mp hi).2])]
    by_cases a : test k <;> simp [a,mass]
  simp only [f] at e
  rw [e]
  simp [tally]

theorem loss_by_key (fs : List Reading) (A B : Finset ℕ) (u v : ℕ)
    (accept : List ℕ → Prop) :
    loss fs A B u v accept = ∑ k ∈ keys fs A B,
      if accept k then v * mass fs B k else u * mass fs A k := by
  unfold loss keys
  rw [group_mass fs A (A ∪ B) subset_union_left (fun k => ¬ accept k),
    group_mass fs B (A ∪ B) subset_union_right accept,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  by_cases e : accept k <;> simp [e]

theorem overlap_le_loss (fs : List Reading) (A B : Finset ℕ) (u v : ℕ)
    (accept : List ℕ → Prop) : overlap fs A B u v ≤ loss fs A B u v accept := by
  rw [loss_by_key]
  apply sum_le_sum
  intro k _
  split
  · exact min_le_right .. 
  · exact min_le_left ..

theorem minimum_loss (fs : List Reading) (A B : Finset ℕ) (u v : ℕ) :
    loss fs A B u v (optimal fs A B u v) = overlap fs A B u v := by
  rw [loss_by_key]
  apply sum_congr rfl
  intro k _
  by_cases h : optimal fs A B u v k
  · rw [ite_eq_left h, min_eq_right (show v * mass fs B k ≤ u * mass fs A k from h)]
  · rw [ite_eq_right h, min_eq_left (le_of_not_ge (show ¬ v * mass fs B k ≤ u * mass fs A k from h))]

theorem more_facts (fs extra : List Reading) (A B : Finset ℕ) (u v : ℕ) :
    overlap (fs ++ extra) A B u v ≤ overlap fs A B u v := by
  apply (overlap_le_loss _ _ _ _ _
    (fun k => optimal fs A B u v (k.take fs.length))).trans
  have step (p : ℕ) : (profile (fs ++ extra) p).take fs.length = profile fs p := by
    rw [profile,List.map_append,← List.length_map (f:=fun f : Reading => f (p+2)) (as:=fs),
      List.take_left]
    rfl
  conv_rhs => rw [← minimum_loss]
  simp only [loss,tally, step, le_refl]

theorem no_double_count (fs : List Reading) (f : Reading) (h : f ∈ fs)
    (A B : Finset ℕ) (u v : ℕ) :
    overlap (fs ++ [f]) A B u v = overlap fs A B u v := by
  apply le_antisymm (more_facts ..)
  obtain ⟨l,r,eq⟩ := List.append_of_mem h
  let extend := fun k : List ℕ => k ++ [k[l.length]?.getD 0]
  have inv (p : ℕ) : extend (profile fs p) = profile (fs ++ [f]) p := by
    simp [extend,profile,eq]
  apply (overlap_le_loss _ _ _ _ _ (fun k =>
    optimal (fs ++ [f]) A B u v (extend k))).trans
  conv_rhs => rw [← minimum_loss]
  simp only [loss,tally,inv,le_refl]

#print axioms minimum_loss
#print axioms more_facts
#print axioms no_double_count
end
end ShiftTest.Facts

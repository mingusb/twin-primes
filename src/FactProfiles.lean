import FactExact

/-! The three codes agree with the rule table. 0 = abstain, 1 = yes,
2 = no. The decoder gets only the observed codes. -/
namespace ShiftTest.Facts
open Classical Finset
noncomputable section

def cutRead (n : ℕ) : ℕ := if closeFactors n then 1 else 2
def squareRead (n : ℕ) : ℕ := if n.sqrt^2 = n then 1 else 2
def baseRead (a n : ℕ) : ℕ :=
  if n ∣ a then 0 else if a^(n-1) ≡ 1 [MOD n] then 1 else 2

def readings (bases : List ℕ) : List Reading :=
  cutRead :: squareRead :: bases.map baseRead

def decode : List ℕ → Prop
  | 1 :: 2 :: values => 2 ∉ values
  | _ => False

theorem observed (bases : List ℕ) (p : ℕ) :
    decode (profile (readings bases) p) ↔ keep bases (p+2) := by
  have noTwo : ∀ l : List ℕ,
      2 ∉ (l.map baseRead).map (fun f => f (p+2)) ↔ passesList l (p+2) := by
    intro l
    induction l with
    | nil => simp [passesList]
    | cons a rest ih =>
      rw [List.map_cons,List.map_cons,List.mem_cons,not_or,ih]
      have h : (¬ 2 = baseRead a (p+2)) ↔ passesBase a (p+2) := by
        unfold baseRead passesBase
        split_ifs <;> simp_all only [not_false_eq_true] <;> norm_num
      simp only [h,passesList,List.mem_cons,or_imp,forall_and,forall_eq]
  rw [profile,readings,List.map_cons,List.map_cons,keep,← noTwo]
  by_cases c : closeFactors (p+2) <;> by_cases s : (p+2).sqrt^2 = p+2 <;>
    simp [cutRead,squareRead,c,s,decode]

def truePairs (X : ℕ) := (band X).filter Twins
def otherPairs (X : ℕ) := (looseRows X).filter fun p => ¬ (p+2).Prime

private theorem tally_zero {fs : List Reading} {A : Finset ℕ} {f : List ℕ → Prop}
    (h : ∀ p ∈ A, ¬ f (profile fs p)) : tally fs A f = 0 := by
  rw [tally,card_eq_zero,eq_empty_iff_forall_notMem]
  intro p hp
  obtain ⟨mem,yes⟩ := mem_filter.mp hp
  exact h p mem yes

theorem exact_loss {X : ℕ} {bases : List ℕ} (ok : largeEnough X bases) (u v : ℕ) :
    loss (readings bases) (truePairs X) (otherPairs X) u v decode = 0 := by
  have A : tally (readings bases) (truePairs X) (fun k => ¬ decode k) = 0 := by
    apply tally_zero
    intro p a no
    exact no ((observed bases p).mpr (keep_prime (mem_filter.mp a).2.2 _))
  have B : tally (readings bases) (otherPairs X) decode = 0 := by
    apply tally_zero
    intro p a yes
    obtain ⟨w,comp⟩ := mem_filter.mp a
    have lim := (inside.mp (mem_filter.mp (mem_filter.mp w).1).1).2
    exact comp ((exact_test ok (by omega) (by omega)).mp ((observed bases p).mp yes))
  simp [loss,A,B]

theorem exact_overlap {X : ℕ} {bases : List ℕ} (ok : largeEnough X bases)
    (extra : List Reading) (u v : ℕ) :
    overlap (readings bases ++ extra) (truePairs X) (otherPairs X) u v = 0 := by
  have h := (more_facts (readings bases) extra (truePairs X) (otherPairs X) u v).trans
    (overlap_le_loss _ _ _ _ _ decode)
  rw [exact_loss ok] at h
  exact Nat.eq_zero_of_le_zero h

theorem any_size (X : ℕ) (extra : List Reading) (u v : ℕ) :
    overlap (readings (primeList (root X)) ++ extra) (truePairs X) (otherPairs X) u v = 0 :=
  exact_overlap (root_large X) extra u v

#print axioms observed
#print axioms exact_loss
#print axioms exact_overlap
#print axioms any_size
end
end ShiftTest.Facts

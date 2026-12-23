import Gap156

/-! If short gaps eventually stop, every sufficiently late pair of primes
less than twice the next possible distance apart must be consecutive.
A finite family of admissible tuples therefore gives simultaneous tests
on a single set of recurring gaps. -/
namespace PrimeWindows.Gap
open Finset Classical
noncomputable section

def OftenGap (d : ℕ) : Prop :=
  ∀ B, ∃ p > B, ∃ q, Consecutive p q ∧ q - p = d

def spectrum (D : ℕ) : Finset ℕ :=
  (Icc 156 D).filter OftenGap

theorem recurrence_cutoff (s : Finset ℕ) :
    ∃ B, ∀ p q, B < p → Consecutive p q → q-p ∈ s → OftenGap (q-p) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert d s _ ih =>
    obtain ⟨a,ha⟩ := ih
    by_cases hd : OftenGap d
    · refine ⟨a, fun p q hp h hm => ?_⟩
      rcases mem_insert.mp hm with r|r
      · exact r.symm ▸ hd
      exact ha p q hp h r
    · unfold OftenGap at hd
      push Not at hd
      obtain ⟨b,hb⟩ := hd
      refine ⟨max a b, fun p q hp h hm => ?_⟩
      rcases mem_insert.mp hm with r|r
      · exact (hb p (by omega) q h r).elim
      exact ha p q (by omega) h r

theorem separation (no : ¬ RecursWithin 154) :
    ∃ B, ∀ p q, B < p → p < q → p.Prime → q.Prime → 156 ≤ q-p := by
  unfold RecursWithin at no
  push Not at no
  obtain ⟨b,hb⟩ := no
  refine ⟨max b 2, fun p q hp lt a c => ?_⟩
  obtain ⟨r,rq,h⟩ := shorten a c lt
  have jump := hb p (by omega) r h
  have ap := a.eq_two_or_odd
  have cp := c.eq_two_or_odd
  omega

theorem late_pairs {D : ℕ} (small : D < 312) (no : ¬ RecursWithin 154) :
    ∃ B, ∀ p q, B < p → p < q → p.Prime → q.Prime → q-p ≤ D →
      Consecutive p q ∧ q-p ∈ spectrum D := by
  obtain ⟨b,hb⟩ := separation no
  obtain ⟨a,ha⟩ := recurrence_cutoff (Icc 156 D)
  refine ⟨max a b, fun p q hp lt h k len => ?_⟩
  have gap : Consecutive p q := by
    refine ⟨h,k,lt,fun r i j pr => ?_⟩
    have e := hb p r (by omega) i h pr
    have f := hb r q (by omega) j pr k
    omega
  have m := mem_Icc.mpr (And.intro (hb p q (by omega) lt h k) len)
  exact ⟨gap,mem_filter.mpr ⟨m,ha p q (by omega) gap m⟩⟩

def Explains (g : Finset ℕ) (r : List ℕ) := ∃ d ∈ r, d ∈ g

def Witness (D : ℕ) (r : List ℕ) : Prop :=
  ∃ s : Finset ℕ, s.card = 34 ∧ Admissible s ∧
    (∀ i ∈ s, ∀ j ∈ s, 156 ≤ j-i → j-i ≤ D ∧ j-i ∈ r)

theorem explains_of_witness {D : ℕ} (small : D < 312) {r : List ℕ}
    (h : Witness D r) (input : DHL 34) (no : ¬ RecursWithin 154) :
    Explains (spectrum D) r := by
  obtain ⟨s,n,a,diffs⟩ := h
  obtain ⟨b,hb⟩ := separation no
  obtain ⟨a',ha'⟩ := late_pairs small no
  obtain ⟨t,ht,i,hi,j,hj,lt,p,q⟩ := input s n a (max b a')
  have low := hb (t+i) (t+j) (by omega) (by omega) p q
  obtain ⟨high,inside⟩ := diffs i hi j hj (by omega)
  have pair := ha' (t+i) (t+j) (by omega) (by omega) p q (by omega)
  exact ⟨j-i,inside,by rw [show j-i = t+j-(t+i) by omega]; exact pair.2⟩

end

/-- A positive answer excludes every set of at most k recurring gap sizes.
Pick any hit in the first row and delete every row it already explains. -/
def rulesOut : ℕ → List (List ℕ) → Bool
  | _, [] => false
  | 0, _ :: _ => true
  | k+1, r :: rs => r.all fun d => rulesOut k (rs.filter fun a => !(a.contains d))

theorem rulesOut_sound {k : ℕ} {rows : List (List ℕ)} {g : Finset ℕ}
    (test : rulesOut k rows = true) (valid : ∀ r ∈ rows, Explains g r) :
    k < g.card := by
  induction k generalizing rows g with
  | zero =>
    cases rows with
    | nil => simp [rulesOut] at test
    | cons r rs =>
      obtain ⟨d,_,hd⟩ := valid r (by simp)
      exact Finset.card_pos.mpr ⟨d,hd⟩
  | succ k ih =>
    cases rows with
    | nil => simp [rulesOut] at test
    | cons r rs =>
      obtain ⟨d,hr,hd⟩ := valid r (by simp)
      rw [rulesOut,List.all_eq_true] at test
      have step : k < (g.erase d).card := by
        apply ih (test d hr)
        intro a ha
        obtain ⟨ar,out⟩ := List.mem_filter.mp ha
        obtain ⟨e,he,hg⟩ := valid a (by simp [ar])
        refine ⟨e,he,mem_erase.mpr ⟨?_,hg⟩⟩
        rintro rfl
        simp [he] at out
      have same := card_erase_add_one hd
      omega

theorem spectrum_test {k D : ℕ} (small : D < 312) {rows : List (List ℕ)}
    (cert : ∀ r ∈ rows, Witness D r) (test : rulesOut k rows = true)
    (input : DHL 34) : RecursWithin 154 ∨ k < (spectrum D).card := by
  by_cases h : RecursWithin 154
  · exact .inl h
  exact .inr (rulesOut_sound test fun r hr => explains_of_witness small (cert r hr) input h)

#print axioms recurrence_cutoff
#print axioms separation
#print axioms late_pairs
#print axioms explains_of_witness
#print axioms rulesOut_sound
#print axioms spectrum_test
end PrimeWindows.Gap

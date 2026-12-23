import GapShared

/-! A single test for an arbitrary finite family of translated tuples.
Each index has its own ordinary and signed weight. All costs for the
same pair are combined before the variable-distance bound is applied. -/
namespace PrimeWindows.Gap.Multi
open Finset Classical SieveKit ShiftTransfer ShiftTest Benchmark
noncomputable section

variable {ι : Type*} {x : ℕ}

def primesAt (s : Finset ℕ) := s.filter Nat.Prime
def loss (s : Finset ℕ) (t w : ℝ) (z : Event) :=
  if z.1 ∈ s ∧ z.1+z.2 ∈ s then max 0 (2*t-w) else 0
def due (s : Finset ℕ) (t w : ℝ) :=
  t*(primesAt s).card - if primesAt s = ∅ then 0 else w

theorem spaced (big : 3 ≤ x) (bad : ¬Close x)
    {p q : ℕ} (large : x < p) (lt : p < q) (a : p.Prime) (b : q.Prime) : 156 ≤ q-p := by
  obtain ⟨r,hr,h⟩ := shorten a b lt
  have m : 154 < r-p := lt_of_not_ge fun h' => bad ⟨p,large,r,h,h'⟩
  have u := a.eq_two_or_odd
  have v := b.eq_two_or_odd
  omega

theorem extreme_pair (big : 3 ≤ x) (bad : ¬Close x) {s : Finset ℕ}
    (sub : s ⊆ band x) (narrow : ∀ p ∈ s, ∀ q ∈ s, q-p < 312)
    (many : 1 < (primesAt s).card) :
    ∃ p ∈ s, ∃ q ∈ s, 156 ≤ q-p ∧ Consecutive p q ∧ (primesAt s).card = 2 := by
  let a := primesAt s
  have ha : a.Nonempty := card_pos.mp (by omega : 0 < (primesAt s).card)
  let p := a.min' ha
  let q := a.max' ha
  have pa : p ∈ a := min'_mem _ _
  have qa : q ∈ a := max'_mem _ _
  obtain ⟨ps,pp⟩ := mem_filter.mp pa
  obtain ⟨qs,qp⟩ := mem_filter.mp qa
  have st := (inside.mp (sub ps)).1
  have ends : ∀ r ∈ a, p ≤ r ∧ r ≤ q :=
    fun r h => ⟨min'_le _ r h,le_max' _ r h⟩
  have lt : p < q := by
    obtain ⟨i,h,j,g,ne⟩ := one_lt_card.mp many
    have i' := ends i h
    have j' := ends j g
    omega
  have close : Consecutive p q := by
    refine ⟨pp,qp,lt,fun r l u prime => ?_⟩
    have h := spaced big bad st l pp prime
    have k := spaced big bad (st.trans l) u prime qp
    have n := narrow p ps q qs
    omega
  have subset : a ⊆ {p,q} := by
    intro i h
    have b := ends i h
    simp only [mem_insert,mem_singleton]
    by_contra! fail
    exact close.2.2.2 i (by omega) (by omega) (mem_filter.mp h).2
  exact ⟨p,ps,q,qs,spaced big bad st lt pp qp,close,
    le_antisymm ((card_le_card subset).trans card_le_two) many⟩

theorem per_site {s ds : Finset ℕ} {w t : ℝ}
    (big : 3 ≤ x) (bad : ¬Close x) (sub : s ⊆ band x)
    (narrow : ∀ p ∈ s, ∀ q ∈ s, q-p < 312)
    (all : ∀ p ∈ s, ∀ q ∈ s, 156 ≤ q-p → q-p ∈ ds)
    (minor : t ≤ w) :
    due s t w ≤ ∑ z ∈ events x ds, loss s t w z := by
  have nn : ∀ z ∈ events x ds, 0 ≤ loss s t w z := by
    intro z _
    unfold loss
    split
    · exact le_max_left ..
    exact le_rfl
  by_cases m : 1 < (primesAt s).card
  · obtain ⟨p,hp,q,hq,d,c,num⟩ := extreme_pair big bad sub narrow m
    have eq : p+(q-p) = q := by omega
    have key : (p,q-p) ∈ events x ds := mem_filter.mpr
      ⟨mem_product.mpr ⟨sub hp,all p hp q hq d⟩,by simpa [realGap,eq] using c⟩
    have ne : primesAt s ≠ ∅ := by intro e; simp [e] at num
    apply le_trans _ (single_le_sum nn key)
    simp [due,ne,num,loss,eq,hp,hq,mul_comm t (2:ℝ)]
  apply le_trans _ (sum_nonneg nn)
  by_cases emp : primesAt s = ∅
  · simp [due,emp]
  have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr emp)
  have eq : (primesAt s).card = 1 := by omega
  simpa [due,emp,eq] using sub_nonpos.mpr minor

theorem many154 {ds : Finset ℕ}
    (s : Finset ι) (marks : ι → Finset ℕ) (w t : ι → ℝ)
    (big : 3 ≤ x) (sub : ∀ i ∈ s, marks i ⊆ band x)
    (narrow : ∀ i ∈ s, ∀ p ∈ marks i, ∀ q ∈ marks i, q-p < 312)
    (all : ∀ i ∈ s, ∀ p ∈ marks i, ∀ q ∈ marks i, 156 ≤ q-p → q-p ∈ ds)
    (minor : ∀ i ∈ s, t i ≤ w i) (a : Allowance x ds) (ts : List Screen)
    (enough : ∀ p ∈ band x, ∀ d ∈ ds, allowed ts p → allowed ts (p+d) →
      ∑ i ∈ s, loss (marks i) (t i) (w i) (p,d) ≤ a.price (p,d))
    (pass : a.limit < ∑ i ∈ s, due (marks i) (t i) (w i)) :
    Close x := by
  by_contra h
  have est := cover (fun z => ∑ i ∈ s, loss (marks i) (t i) (w i) z) a ts big enough
  rw [sum_comm] at est
  exact pass.not_ge ((sum_le_sum (fun i m => per_site (ds:=ds) big h (sub i m)
    (narrow i m) (all i m) (minor i m))).trans est)

#print axioms spaced
#print axioms extreme_pair
#print axioms per_site
#print axioms many154
end
end PrimeWindows.Gap.Multi

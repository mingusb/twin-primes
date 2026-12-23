import GapJointPrice

/-! Demand all the short-pattern tests on a single interval before
making a comparison. Price overlaps together in GapJointPrice. -/
namespace PrimeWindows.Gap.Progression.Pool
open Finset Classical Multi SieveKit ShiftTransfer ShiftTest Benchmark SingleBase
noncomputable section

open Smooth
def catalogue : List (Finset ℕ) :=
  [set31,set37,set41,set43,set47,set53,set59,set61,set67,set71,set73]

theorem compiled : ∀ H ∈ catalogue, ∃ r b, b ≤ 1000000 ∧ Shape r b H := by
  intro H h
  simp only [catalogue,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,_,by decide,marks31⟩
  · exact ⟨_,_,by decide,marks37⟩
  · exact ⟨_,_,by decide,marks41⟩
  · exact ⟨_,_,by decide,marks43⟩
  · exact ⟨_,_,by decide,marks47⟩
  · exact ⟨_,_,by decide,marks53⟩
  · exact ⟨_,_,by decide,marks59⟩
  · exact ⟨_,_,by decide,marks61⟩
  · exact ⟨_,_,by decide,marks67⟩
  · exact ⟨_,_,by decide,marks71⟩
  · exact ⟨_,_,by decide,marks73⟩

theorem combine_marks (src : LocalScores) (no : ¬RecursWithin 154)
    {rows : List (Finset ℕ)}
    (ok : ∀ H ∈ rows, ∃ r b, b ≤ 1000000 ∧ Shape r b H) :
    ∃ k, ∀ x ≥ k, ∀ H ∈ rows, Required H x 1000000 := by
  induction rows with
  | nil => exact ⟨0, by simp⟩
  | cons r rs ih =>
    obtain ⟨_,_,le,s⟩ := ok r (by simp)
    obtain ⟨a,ha⟩ := must_meet src no s le
    obtain ⟨b,hb⟩ := ih (fun q h => ok q (List.mem_cons_of_mem _ h))
    refine ⟨a+b,fun x hx v hv => ?_⟩
    rcases List.mem_cons.mp hv with rfl|w
    · exact ha x (by omega)
    exact hb x (by omega) v w

structure Necessary (x : ℕ) : Prop where
  fixed : 16121 ≤ ((inWindow 1 x 1000000).image (label 200560490130)).card
  short : 14356 ≤ ((inWindow 1 x 1000000).image (label 73)).card
  mixed : 15105 ≤ ((inWindow 1 x 1000000).image (label 2192190)).card
  sizes : 14286 ≤ (seen 1 x 1000000).card
  marks : ∀ H ∈ catalogue, Required H x 1000000

theorem together (src : LocalScores) (no : ¬RecursWithin 154) :
    ∃ k, ∀ x ≥ k, Necessary x := by
  obtain ⟨a,ha⟩ := Ledger.joint31 src no (by decide : 0 < 1)
  obtain ⟨b,hb⟩ := Ledger.bare73 src no (by decide : 0 < 1)
  obtain ⟨c,hc⟩ := Ledger.joint73 src no (by decide : 0 < 1)
  obtain ⟨d,hd⟩ := Mesh.observed src no (by decide : 0 < 1) (by decide : 208 ≤ 1000000)
  obtain ⟨e,he⟩ := combine_marks src no compiled
  rw [Mesh.million] at hd
  exact ⟨a+b+c+d+e,fun x h => ⟨ha x (by omega),hb x (by omega),hc x (by omega),
    hd x (by omega),he x (by omega)⟩⟩

def Necessary.price {x : ℕ} (r : Necessary x) (A B C : Finset Label)
    (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (f : Finset ℕ → ℝ) (positive : ∀ H ∈ catalogue, 0 ≤ f H) :
    List (Claim x 1000000) :=
  Claim.labels A r.fixed a ha :: Claim.labels B r.short b hb ::
    Claim.labels C r.mixed c hc ::
    catalogue.attach.map (fun z => Claim.pattern (r.marks _ z.2) (f z.val) (positive _ z.2))

#print axioms compiled
#print axioms together
#print axioms Necessary.price

end
end PrimeWindows.Gap.Progression.Pool

module
public import FactUpdate
public import DistributionGuard
public import SieveWeights
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fintype.Basic

@[expose] public section


namespace FactFlow
open Finset

abbrev Profile := Fin 5 → ℚ
def err (x y : Profile) := DistributionGuard.loss univ x y

structure Report where
  lo : ℚ
  hi : ℚ
  estimate : ℚ
  freq : Profile

structure Offer where
  lo : ℚ
  hi : ℚ
  freq : Profile
  rows : Finset ℕ
  vertex : ℕ → Profile

def Sound (t : ℚ) (s : Report) := s.lo ≤ t ∧ t ≤ s.hi

def Valid (t : ℚ) (p : Profile) (b : Offer) : Prop :=
  (b.lo ≤ t ∧ t ≤ b.hi) ∧ ∃ w : ℕ → ℚ, (∑ j ∈ b.rows, w j) = 1 ∧
    (∀ j ∈ b.rows, 0 ≤ w j) ∧
    ∀ i ∈ univ, p i = ∑ j ∈ b.rows, w j * b.vertex j i

def update (s : Report) (b : Offer) : Report :=
  let l := SieveWeights.retain id s.lo b.lo
  let u := min s.hi b.hi
  ⟨l, u, FactUpdate.clip s.estimate (l,u), if ∀ j ∈ b.rows, err b.freq (b.vertex j) ≤ err s.freq (b.vertex j)
    then b.freq else s.freq⟩

def Better (t : ℚ) (p : Profile) (s r : Report) : Prop :=
  Sound t r ∧ s.lo ≤ r.lo ∧ r.hi ≤ s.hi ∧
  |r.estimate - t| ≤ |s.estimate - t| ∧ err r.freq p ≤ err s.freq p

theorem step {s : Report} {t : ℚ} {p : Profile} {b : Offer}
    (start : Sound t s) (cert : Valid t p b) : Better t p s (update s b) := by
  obtain ⟨⟨bl,bu⟩,w,one,pos,mix⟩ := cert
  have e : SieveWeights.retain id s.lo b.lo = max s.lo b.lo :=
    SieveWeights.retain_score id s.lo b.lo
  have h : Sound t (update s b) := by
    exact ⟨e.trans_le (max_le start.1 bl), le_min start.2 bu⟩
  refine ⟨h, (le_max_left _ _).trans_eq e.symm, min_le_left _ _,
    FactUpdate.safe s.estimate t ((update s b).lo,(update s b).hi) h, ?_⟩
  dsimp only [update]
  split
  · exact DistributionGuard.safe univ b.rows s.freq b.freq p b.vertex w one pos mix ‹_›
  · exact le_rfl

def run (s : Report) (bs : List Offer) := bs.foldl update s

theorem batch {t : ℚ} {p : Profile} {s : Report} {bs : List Offer}
    (start : Sound t s) (ok : ∀ b ∈ bs, Valid t p b) : Better t p s (run s bs) := by
  induction bs generalizing s with
  | nil => exact ⟨start, le_rfl, le_rfl, le_rfl, le_rfl⟩
  | cons b bs ih =>
    obtain ⟨h,l,u,a,d⟩ := step start (ok b List.mem_cons_self)
    obtain ⟨h',l',u',a',d'⟩ := ih h (fun c hc => ok c (List.mem_cons_of_mem b hc))
    exact ⟨h', l.trans l', u'.trans u, a'.trans a, d'.trans d⟩

#print axioms batch
end FactFlow

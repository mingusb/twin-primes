module
public import GapTablePass
public import GapAssembly
public import GapFriable31
public import GapFriable47
public import GapFriable73

@[expose] public section


/-! Stack lower requirements on the same consecutive-gap events.
Prices add at overlaps, even if the same pair meets every requirement. -/
namespace PrimeWindows.Gap.Progression.Pool
open Finset Classical Multi SieveKit ShiftTransfer ShiftTest Benchmark SingleBase
noncomputable section

variable {x D : ℕ}
structure Claim (x D : ℕ) where
  due : Event → ℝ
  floor : ℝ
  sound : floor ≤ ∑ z ∈ events x (Icc 156 D), due z

namespace Claim

def zero : Claim x D := ⟨fun _ => 0,0,by simp⟩

def plus (a b : Claim x D) : Claim x D where
  due z := a.due z + b.due z
  floor := a.floor + b.floor
  sound := by rw [sum_add_distrib]; exact add_le_add a.sound b.sound

def stack (cs : List (Claim x D)) := cs.foldr plus zero

def labels {p m N : ℕ} (a : Finset Label)
    (enough : N ≤ ((inWindow m x D).image (label p)).card) (c : ℝ) (hc : 0 ≤ c) :
    Claim x D := ⟨reserve p a c,((N-a.card:ℕ):ℝ)*c,Ledger.reserved a hc enough⟩

def group (P : Event → Prop) (seen : ∃ z ∈ events x (Icc 156 D), P z)
    (c : ℝ) (hc : 0 ≤ c) : Claim x D where
  due z := if P z then c else 0
  floor := c
  sound := by
    obtain ⟨z,hz,h⟩ := seen
    apply le_trans _ (single_le_sum (f := fun y => if P y then c else 0)
      (fun _ _ => by split <;> simp [hc]) hz)
    simp [h]

end Claim

def Menu (H : Finset ℕ) (d : ℕ) : Prop := ∃ i ∈ H, ∃ j ∈ H, i < j ∧ j-i = d

/-- Contains every long difference of this one pattern. All patterns
are tested on the very same dyadic intervals as the counts. -/
def Required (H : Finset ℕ) (x D : ℕ) :=
  ∃ z ∈ events x (Icc 156 D), Menu H z.2

theorem must_meet (src : LocalScores) (no : ¬RecursWithin 154)
    {H : Finset ℕ} {r b : ℕ} (c : Smooth.Shape r b H) (limit : b ≤ D) :
    ∃ k, ∀ x ≥ k, Required H x D := by
  obtain ⟨k,hk⟩ := tagged_pair src c.size c.misses c.range (by decide : 0 < 2*1)
  obtain ⟨t,ht⟩ := separation no
  refine ⟨k+t+2*b,fun x hx => ?_⟩
  obtain ⟨n,w,i,hi,j,hj,l,g⟩ := hk x (by omega)
  obtain ⟨lo,up⟩ := delay w (c.range _ hi) (by omega)
  have m := ht _ _ (by omega) g.2.2.1 g.1 g.2.1
  have a := c.range _ hj
  change 1*(n+i-x) < x at up
  refine ⟨(n+i,j-i),mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_Ioc.mpr (by dsimp;omega),mem_Icc.mpr (by dsimp;omega)⟩,?_⟩,
    i,hi,j,hj,l,rfl⟩
  change Consecutive (n+i) (n+i+(j-i))
  rwa [show n+i+(j-i)=n+j by omega]

def Claim.pattern {H : Finset ℕ} (seen : Required H x D)
    (c : ℝ) (hc : 0 ≤ c) : Claim x D :=
  Claim.group (fun z => Menu H z.2) seen c hc

theorem pattern31 : ∀ i ∈ Smooth.set31, ∀ j ∈ Smooth.set31, j-i ≠ 156 := by
  decide +kernel

theorem avoids156 {z : Event} (h : Menu Smooth.set31 z.2) : z.2 ≠ 156 := by
  obtain ⟨i,hi,j,hj,_,e⟩ := h
  exact e ▸ pattern31 i hi j hj

#print axioms Claim.stack
#print axioms must_meet
#print axioms pattern31
#print axioms avoids156

end
end PrimeWindows.Gap.Progression.Pool

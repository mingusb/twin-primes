module
public import GapTwoCover

@[expose] public section


/-! One compact group of 33 marks and a movable final mark.
A bit in a row is the index of a possible distance in the block. -/
namespace PrimeWindows.Gap.Progression
open Finset Classical
noncomputable section

namespace Mesh

def row (b n M : ℕ) : List ℕ :=
  ((range n).filter fun i => M.testBit i = true).toList.map (fun i => b + 2*i)

def Stencil (E : Exceptions) (M : ℕ) : Prop :=
  ∀ x, 0 < x → x%2 = 0 → ¬Blocked x E → Witness (x+154) (row x 78 M)

theorem mark_check (E : Exceptions) (U : Finset ℕ) (d : ℕ)
    (card : U.card = 33)
    (check : ∀ p ∈ range 35, Nat.Prime p →
      ∃ r ∈ range p, (∀ u ∈ U, u%p ≠ r) ∧
        ((∃ s ∈ range p, s ≠ r ∧ ∀ u ∈ U, u%p ≠ s) ∨
         (∀ v ∈ range p, (v+d)%p = r → (p = 2 ∧ v = 1) ∨ (p,v) ∈ E))) :
    ∀ x, x%2 = 0 → ¬Blocked x E → Admissible (insert (x+d) U) := by
  intro x even free
  apply lift_check
  intro p m hp
  have ub : (insert (x+d) U).card ≤ U.card+1 := card_insert_le ..
  have pm := mem_range.mp m
  obtain ⟨r,hr,miss,alt⟩ := check p (mem_range.mpr (by omega)) hp
  by_cases bad : (x+d)%p = r
  · rcases alt with ⟨s,hs,ne,skip⟩|all
    · refine ⟨s,hs,?_⟩
      intro u hu
      rcases mem_insert.mp hu with h|h
      · rw [h,bad]
        exact ne.symm
      exact skip u h
    have e : (x%p+d)%p = r := by rwa [Nat.mod_add_mod]
    rcases all (x%p) (mem_range.mpr (Nat.mod_lt _ hp.pos)) e with ⟨a,b⟩|em
    · rw [a,even] at b
      contradiction
    exact (free ⟨(p,x%p),em,rfl⟩).elim
  refine ⟨r,hr,fun u hu => ?_⟩
  rcases mem_insert.mp hu with h|h
  · rwa [h]
  exact miss u h


theorem make_stencil (E : Exceptions) (U : Finset ℕ) (d : ℕ)
    (low : d ≤ 154) (card : U.card = 33) (fits : ∀ u ∈ U, u ≤ d)
    (check : ∀ p ∈ range 35, Nat.Prime p →
      ∃ r ∈ range p, (∀ u ∈ U, u%p ≠ r) ∧
        ((∃ s ∈ range p, s ≠ r ∧ ∀ u ∈ U, u%p ≠ s) ∨
         (∀ v ∈ range p, (v+d)%p = r → (p = 2 ∧ v = 1) ∨ (p,v) ∈ E)))
    {M : ℕ} (bit : ∀ u ∈ U, (d-u)%2 = 0 ∧ M.testBit ((d-u)/2) = true) :
    Stencil E M := by
  intro x pos even free
  have nz : x+d ∉ U := by
    intro h
    have l := fits _ h
    omega
  refine ⟨insert (x+d) U, by rw [card_insert_of_notMem nz,card],
    mark_check E U d card check x even free,?_⟩
  intro i mi j mj jump
  rcases mem_insert.mp mj with r|r
  · rcases mem_insert.mp mi with s|s
    · omega
    have h := fits i s
    obtain ⟨a,t⟩ := bit i s
    exact ⟨by omega,List.mem_map.mpr ⟨(d-i)/2,
      mem_toList.mpr (mem_filter.mpr ⟨mem_range.mpr (by omega),t⟩), by omega⟩⟩
  have h := fits j r
  omega

/-- The right endpoint b+208 is included. -/
def start (z : ℕ) := 44+210*z

def Safe (E : Exceptions) (k : ℕ) (G : Exceptions) : Prop :=
  ∀ e ∈ E, (210 % e.1 = 0 ∧ (44+2*k)%e.1 ≠ e.2) ∨
    (0 < e.1 ∧ ∀ v ∈ range e.1, (v+2*k)%e.1 = e.2 → (e.1,v) ∈ G)

theorem free_at {E G : Exceptions} {k : ℕ} (ok : Safe E k G)
    {z : ℕ} (free : ¬Blocked (start z) G) : ¬Blocked (start z+2*k) E := by
  rintro ⟨e,m,f⟩
  rcases ok e m with ⟨a,b⟩|⟨p,v⟩
  · apply b
    unfold start at f
    rw [show 44+210*z+2*k = 44+2*k+210*z by omega,Nat.add_mod,
      Nat.mul_mod,a,zero_mul,Nat.zero_mod,add_zero,Nat.mod_mod] at f
    exact f
  have c := v _ (mem_range.mpr (Nat.mod_lt (start z) p)) (by rwa [Nat.mod_add_mod])
  exact free ⟨_,c,rfl⟩

def Fixed (G : Exceptions) (mask : ℕ) : Prop :=
  ∀ z, ¬Blocked (start z) G → Witness (start z + 208) (row (start z) 105 mask)

theorem move {E G : Exceptions} {M k : ℕ} (ok : Stencil E M)
    (fits : k ≤ 27) (pass : Safe E k G) : Fixed G (M <<< k) := by
  intro z free
  have pos : 0 < start z := by unfold start; omega
  obtain ⟨u,h,a,w⟩ := ok (start z + 2*k) (by omega) (by unfold start; omega) (free_at pass free)
  refine ⟨u,h,a,fun i mi j mj le => ?_⟩
  obtain ⟨b,r⟩ := w i mi j mj le
  obtain ⟨t,mt,e⟩ := List.mem_map.mp r
  obtain ⟨p,c⟩ := mem_filter.mp (mem_toList.mp mt)
  have l := mem_range.mp p
  refine ⟨by omega,List.mem_map.mpr ⟨t+k,mem_toList.mpr (mem_filter.mpr
    ⟨mem_range.mpr (by omega),?_⟩),by omega⟩⟩
  simp [Nat.testBit_shiftLeft,c]

#print axioms move
end Mesh

end
end PrimeWindows.Gap.Progression

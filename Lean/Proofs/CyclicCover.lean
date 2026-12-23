module
public import ResidueCover

@[expose] public section


namespace PrimeWindows.Gap.Extract.Modular
open Finset Progression Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 2800

namespace Cyclic
variable {p : ℕ} [NeZero p]
local notation "Z" => ZMod p
def mass (A : Finset ℕ) (r : Z) := (A.filter fun a : ℕ => (a:Z)=r).card
def act (A : Finset ℕ) (f : Z → ℕ) (t : Z) := ∑ a ∈ A, f (t-a)
def ways (A D : Finset ℕ) : Z → ℕ := act A (mass D)

theorem total (A : Finset ℕ) : ∑ r : Z, mass A r = A.card := by
  simpa [mass] using sum_fiberwise A (fun n : ℕ => (n:Z)) (fun _ => (1:ℕ))

theorem reverse (f : Z → ℕ) (t : Z) : ∑ r, f (t-r) = ∑ r, f r :=
  Fintype.sum_equiv (Equiv.subLeft t) _ _ (fun _ => rfl)

theorem partition (A : Finset ℕ) (f : Z → ℕ) (t : Z) :
    act A f t = ∑ r, mass A r * f (t-r) := by
  unfold act
  rw [← sum_fiberwise A (fun n : ℕ => (n:Z))]
  refine sum_congr rfl fun r _ => ?_
  rw [mass,← smul_eq_mul,← sum_const]
  exact sum_congr rfl fun _ m => by rw [(mem_filter.mp m).2]

theorem counts (A D : Finset ℕ) : ∑ r : Z, ways A D r = A.card*D.card := by
  unfold ways act
  rw [sum_comm]
  have e (a : ℕ) : ∑ r : Z, mass D (r-(a:Z)) = D.card :=
    (Fintype.sum_equiv (Equiv.subRight (a:Z)) _ (mass D) (fun _ => rfl)).trans (total D)
  simp only [e,sum_const,smul_eq_mul]

omit [NeZero p] in
theorem commute (A B D : Finset ℕ) (r : Z) :
    act B (ways A D) r = act A (ways B D) r := by
  unfold ways act
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [sub_right_comm]

omit [NeZero p] in
theorem particles (A D : Finset ℕ) (r : Z) :
    mass (sums A D) r ≤ ways A D r := by
  let Q := (A ×ˢ D).filter fun a => (a.1:Z)+a.2=r
  have s : ((sums A D).filter fun v : ℕ => (v:Z)=r) ⊆ Q.image (fun u => u.1+u.2) := by
    intro x hx
    obtain ⟨g,e⟩ := mem_filter.mp hx
    obtain ⟨i,a,rfl⟩ := mem_image.mp g
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨a,by simpa only [Nat.cast_add] using e⟩,rfl⟩
  refine (card_le_card s).trans (card_image_le.trans (le_of_eq ?_))
  unfold Q ways act mass
  simp only [card_filter,sum_product]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp [eq_sub_iff_add_eq,add_comm]

theorem lower {A D : Finset ℕ} {N : ℕ} {r : Z}
    (h : ∀ x ∈ range (p*N), (x:Z)=r → x ∈ sums A D) : N ≤ ways A D r := by
  have t : (range N).image (fun k => p*k+r.val) ⊆ (sums A D).filter fun n : ℕ => (n:Z)=r := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    have eq : ((p*i+r.val:ℕ):Z)=r := by
      rw [Nat.cast_add,Nat.cast_mul, ZMod.natCast_self,zero_mul,zero_add,ZMod.natCast_zmod_val]
    have w : r.val < p := r.val_lt
    exact mem_filter.mpr ⟨h _ (mem_range.mpr (by
      have m := Nat.mul_le_mul_left p (show i+1 ≤ N from mem_range.mp hi)
      rw [Nat.mul_succ] at m
      omega)) eq,eq⟩
  have m := (card_le_card t).trans (particles A D r)
  rw [card_image_of_injective _ (fun i j e => Nat.eq_of_mul_eq_mul_left (NeZero.pos p) (Nat.add_right_cancel e)),card_range] at m
  exact m
end Cyclic
#print axioms Cyclic.lower

end
end PrimeWindows.Gap.Extract.Modular

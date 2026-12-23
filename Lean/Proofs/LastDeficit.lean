module
public import LastPrices

@[expose] public section


namespace PrimeWindows.Gap.Extract.Modular
open Finset Progression Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 2800

namespace Last

theorem deficit {N : ℕ} (A D : Finset ℕ) (r : Z) :
    N ≤ ways A D r + mass (range (7*N) \ sums A D) r := by
  have t : (range N).image (fun k => 7*k+r.val) ⊆ (range (7*N)).filter fun n : ℕ => (n:Z)=r := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    have eq : ((7*i+r.val:ℕ):Z)=r := by
      rw [Nat.cast_add,Nat.cast_mul, ZMod.natCast_self,zero_mul,zero_add,ZMod.natCast_zmod_val]
    have w : r.val < 7 := r.val_lt
    exact mem_filter.mpr ⟨mem_range.mpr (by
      have m := Nat.mul_le_mul_left 7 (show i+1 ≤ N from mem_range.mp hi)
      rw [Nat.mul_succ] at m
      omega),eq⟩
  let C := range (7*N) \ sums A D
  let W (X : Finset ℕ) := X.filter fun n : ℕ => (n:Z)=r
  have g : W (range (7*N)) ⊆ W (sums A D) ∪ W C := by
    intro x hx
    obtain ⟨f,e⟩ := mem_filter.mp hx
    by_cases u : x ∈ sums A D
    · exact mem_union_left _ (mem_filter.mpr ⟨u,e⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨f,u⟩,e⟩)
  have l := (card_le_card (t.trans g)).trans (card_union_le _ _)
  rw [card_image_of_injective _ (fun i j e =>
    Nat.eq_of_mul_eq_mul_left (by decide : 0<7) (Nat.add_right_cancel e)),card_range] at l
  exact l.trans (Nat.add_le_add_right (particles A D r) _)

theorem residual {A B D : Finset ℕ} {N : ℕ} (n : A.card=89)
    (ub : ∀ i, mass A i ≤ 13) (b : B.card = 78)
    (v : ∀ r, r ≠ 0 → N ≤ ways B D r)
    {t : Z} (top : mass A t = 13) :
    80*N ≤ ways B (range (7*N) \ sums A D) t + 1014*D.card := by
  have c := vacancy v top ub
  have w := sum_le_sum (s:=B) (fun i _ => deficit (N:=N) A D (t-i))
  rw [sum_const,smul_eq_mul,sum_add_distrib] at w
  change B.card*N ≤ act B (ways A D) t + ways B (range (7*N) \ sums A D) t at w
  rw [n,b] at c
  rw [b] at w
  omega

theorem two_slices {B C D : Finset ℕ} {N : ℕ} (b : B.card = 78) (z : 0 ∈ D)
    (p : ∀ i ∈ C, ∀ j ∈ C, i < j → j-i ∈ D)
    (a : ∀ x, N + mass D x ≤ 13*D.card) {t : Z} (e : N + 13 * mass D t ≤ 13*D.card) (r : Z) :
    ways B C (r+t) + ways B C r + 84*N ≤ 1092*D.card+78 := by
  have q (i : ℕ) (_ : i ∈ B) : mass C (r+t-i) + mass C (r-i) ≤ (13*D.card-N) + mass D t + 1 := by
    by_cases g : 0 < mass C (r+t-i)
    · by_cases h : 0 < mass C (r-i)
      · have w := adjacent z p g h
        rw [show r+t-i-(r-i:Z)=t by abel] at w
        specialize a (r-i-(r+t-i))
        omega
      have w := alone z p (r+t-i)
      specialize a 0
      omega
    have w := alone z p (r-i)
    specialize a 0
    omega
  have m := sum_le_sum q
  rw [sum_add_distrib,sum_const,smul_eq_mul] at m
  rw [b] at m
  unfold ways act
  omega

#print axioms residual
#print axioms two_slices

end Last

end
end PrimeWindows.Gap.Extract.Modular

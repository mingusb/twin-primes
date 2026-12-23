module
public import GapLabelTotal

@[expose] public section


/-! Slicing the interval gives arbitrarily high fixed multiplicity
using only the original local score hypothesis. -/
namespace PrimeWindows.Gap.Progression.Right
open Finset Classical JointCRT Extract ShiftTest Bands Multi Benchmark Bare
noncomputable section
attribute [local irreducible] entries classSet

def GoodAt (H : Finset ℕ) (D a n : ℕ) :=
  Filled H D n ∧ n ≡ a [MOD modulus mods] ∧ tagPrime D D < n ∧ 1 < (hits H n).card

theorem slices (src : LocalScores) (K : ℕ) {H : Finset ℕ} {D a : ℕ}
    (card : H.card = 34) (ad : Admissible H) (up : ∀ u ∈ H, u ≤ D)
    (inc' : ∀ p ∈ mods, p ≤ D) (ok : ∀ p ∈ mods, good H p a) :
    ∃ k, ∀ x ≥ k, K ≤ ((Ioc (x+x/3) (x+x/2)).filter (GoodAt H D a)).card := by
  let m := 12*(K+1)
  have mp : 0 < m := by unfold m;omega
  obtain ⟨k,w⟩ := choose_block src card ad up pr inc' ok mp
  refine ⟨k,fun x hx => ?_⟩
  let l := x/(6*(K+1))
  let b := fun i => x+x/3+i*l
  have bl : (K+1)*l ≤ x/6 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 6)]
    rw [show (K+1)*l*6 = l*(6*(K+1)) by ring]
    exact Nat.div_mul_le_self _ _
  have cap (i) (h : i < K) : b i + l ≤ x+x/2 := by
    have c := (Nat.mul_le_mul_right l (show i+1 ≤ K+1 by omega)).trans bl
    rw [Nat.add_mul,one_mul] at c
    unfold b
    omega
  have fill (i) (h : i ∈ range K) : ∃ n, b i < n ∧ n ≤ b i+l ∧ GoodAt H D a n := by
    obtain ⟨n,⟨y,z⟩,f,j,u,v⟩ := w (b i) (by unfold b;omega)
    have c := cap i (mem_range.mp h)
    have s : (n-b i)* (6*(K+1)) ≤ x := by
      rw [show m * (n-b i) = 2*((n-b i)*(6*(K+1))) by unfold m;ring] at z
      have small : b i ≤ 2*x := by
        exact le_trans (Nat.le_add_right _ l) (c.trans (by omega))
      omega
    have t : n-b i ≤ l := (Nat.le_div_iff_mul_le (by omega : 0 < 6*(K+1))).mpr s
    exact ⟨n,y,by omega,f,j,u,v⟩
  choose! f w using fill
  rw [← card_range K]
  apply card_le_card_of_injOn f
  · intro i hi
    obtain ⟨a,b1,t⟩ := w i hi
    have c := cap i (mem_range.mp hi)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by unfold b at a;omega,by omega⟩,t⟩
  · have lt (i j : ℕ) (hi : i ∈ range K) (hj : j ∈ range K) (h : i < j) : f i < f j := by
      have y := (w i hi).2.1
      have z := (w j hj).1
      have p := Nat.mul_le_mul_right l h
      rw [Nat.succ_mul] at p
      unfold b at *
      omega
    intro i hi j hj e
    exact le_antisymm (le_of_not_gt (fun t => (lt j i hj hi t).ne e.symm))
      (le_of_not_gt (fun t => (lt i j hi hj t).ne e))

#print axioms slices
end
end PrimeWindows.Gap.Progression.Right

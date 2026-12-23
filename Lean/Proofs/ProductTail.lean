module
public import ProductDictionary

@[expose] public section


/-! Counting potential composites. In an odd product of two distinct primes
the common divisor is even, so index the boxes by HALF of that divisor.
The factor of four in the area is exact. -/
namespace ShiftTest.Facts.Products
open Finset
noncomputable section

def layer (N K d : ℕ) := byGcd N K (2*d)
def region (N K D len : ℕ) := (Icc (D+1) (D+len)).biUnion (layer N K)

theorem scaled_tail (N K D len : ℕ) :
    (4*D)*(region N K D len).card ≤ K*N := by
  induction len generalizing D with
  | zero => simp [region]
  | succ len ih =>
    have inc : region N K D (len+1) ⊆ layer N K (D+1) ∪ region N K (D+1) len := by
      intro x hx
      obtain ⟨a,ha,hx⟩ := mem_biUnion.mp hx
      rw [mem_Icc] at ha
      by_cases e : a = D+1
      · subst a
        exact mem_union_left _ hx
      exact mem_union_right _ (mem_biUnion.mpr ⟨a,mem_Icc.mpr (by omega),hx⟩)
    have cnt := (card_le_card inc).trans (card_union_le _ _)
    have c : (2*(D+1))^2 * (layer N K (D+1)).card ≤ K*N := box_budget ..
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos D)
    linarith only [Nat.mul_le_mul_left ((D+1)*(4*D)) cnt,
      Nat.mul_le_mul_left D (ih (D+1)),c,Nat.zero_le ((D+1)*(layer N K (D+1)).card)]

def ready (N D K : ℕ) : Prop := N < (2*(D+1))^2 * (2^K)^2

theorem into_region {q r N D K : ℕ}
    (hq : q.Prime) (hr : r.Prime) (odd : 2 < q) (h : q < r) (m : q*r ≤ N)
    (fit : ready N D K) (big : 2*D < Nat.gcd (q-1) (r-1)) :
    q*r ∈ region N K D N := by
  have even (p : ℕ) (pr : p.Prime) (gt : 2 < p) : 2 ∣ p-1 := by
    rcases pr.eq_two_or_odd with u|u <;> omega
  obtain ⟨d,eq⟩ := Nat.dvd_gcd (even q hq odd) (even r hr (odd.trans h))
  have a : 2*d ∣ q-1 := eq ▸ Nat.gcd_dvd_left (q-1) (r-1)
  have b : 2*d ∣ r-1 := eq ▸ Nat.gcd_dvd_right (q-1) (r-1)
  have hd : 0 < 2*d := by omega
  let u := (q-1)/(2*d)
  let v := (r-1)/(2*d)
  have hu : 0 < u := Nat.div_pos (Nat.le_of_dvd (by omega) a) hd
  have hv : 0 < v := Nat.div_pos (Nat.le_of_dvd (by omega) b) hd
  have ord : u ≤ v := Nat.div_le_div_right (by omega)
  have ua : 2*d*u = q-1 := Nat.mul_div_cancel' a
  have vb : 2*d*v = r-1 := Nat.mul_div_cancel' b
  have prod : (2*d)^2*(u*v) ≤ N := calc
    _ = (2*d*u)*(2*d*v) := by ring
    _ ≤ q*r := Nat.mul_le_mul (by omega) (by omega)
    _ ≤ N := m
  have lu : u < 2^K := by
    by_contra! large
    have le : (2*(D+1))^2*(2^K)^2 ≤ (2*d)^2*(u*v) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
        (by rw [sq]; exact Nat.mul_le_mul large (large.trans ord))
    exact (show N < _ from fit).not_ge (le.trans prod)
  have qq := Nat.le_mul_of_pos_right q hr.pos
  have lim := Nat.le_of_dvd (by omega : 0 < q-1) a
  have fitbox := in_boxes hu hv ((Nat.le_div_iff_mul_le (pow_pos hd 2)).mpr
    (by rw [mul_comm]; exact prod : u*v*(2*d)^2 ≤ N)) lu
  refine mem_biUnion.mpr ⟨d,mem_Icc.mpr (by omega),mem_image.mpr ⟨(u,v),fitbox,?_⟩⟩
  change (1+2*d*u)*(1+2*d*v) = q*r
  rw [show 1+2*d*u = q by omega,show 1+2*d*v = r by omega]

#print axioms scaled_tail
#print axioms into_region
end
end ShiftTest.Facts.Products

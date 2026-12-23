import FactProductArea

/-! A fully explicit alternative to any outside estimate for two bases.
This bound is weaker asymptotically, but has no unspecified constant. -/
namespace ShiftTest.Facts
open Finset Classical
noncomputable section

def smallProducts (D : ℕ) := (small D).image (fun n => n+2)

def fits (N D K : ℕ) : Prop := N < (D+1)^2 * (2^K)^2

def budget (N D K : ℕ) := D^3 + K*N/D

theorem cover_product {q r N D K : ℕ}
    (hq : q.Prime) (hr : r.Prime) (h : q < r) (m : q*r ≤ N)
    (fit : fits N D K) (f : baseTwo (q*r)) :
    q*r ∈ smallProducts D ∪ beyond N K D N := by
  let d := Nat.gcd (q-1) (r-1)
  have a : d ∣ q-1 := Nat.gcd_dvd_left _ _
  have c : d ∣ r-1 := Nat.gcd_dvd_right _ _
  have pq := hq.one_lt
  have pr := hr.one_lt
  have qq := Nat.le_mul_of_pos_right q hr.pos
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
  by_cases low : d ≤ D
  · have z : r ∈ factorsAt d := by
      unfold d
      rw [Nat.gcd_comm]
      exact factor_at_gcd hr hq (by rwa [mul_comm])
    have t : q*r-2 ∈ small D := mem_biUnion.mpr ⟨d,mem_Icc.mpr ⟨hd,low⟩,
      mem_image.mpr ⟨(q,r),mem_product.mpr ⟨factor_at_gcd hq hr f,z⟩,rfl⟩⟩
    exact mem_union_left _ (mem_image.mpr ⟨_,t,Nat.sub_add_cancel (by omega)⟩)
  let u := (q-1)/d
  let v := (r-1)/d
  have hu : 0 < u := Nat.div_pos (Nat.le_of_dvd (by omega) a) hd
  have hv : 0 < v := Nat.div_pos (Nat.le_of_dvd (by omega) c) hd
  have ord : u ≤ v := Nat.div_le_div_right (by omega)
  have ua : d*u = q-1 := Nat.mul_div_cancel' a
  have vb : d*v = r-1 := Nat.mul_div_cancel' c
  have prod : d^2*(u*v) ≤ N := calc
    _ = (d*u)*(d*v) := by ring
    _ ≤ q*r := Nat.mul_le_mul (by omega) (by omega)
    _ ≤ N := m
  have lu : u < 2^K := by
    by_contra! large
    have le : (D+1)^2*(2^K)^2 ≤ d^2*(u*v) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
        (by rw [sq]; exact Nat.mul_le_mul large (large.trans ord))
    exact (show N < _ from fit).not_ge (le.trans prod)
  have lim := Nat.le_of_dvd (by omega : 0 < q-1) a
  have fitbox := in_boxes hu hv ((Nat.le_div_iff_mul_le (pow_pos hd 2)).mpr
    (by rw [mul_comm]; exact prod : u*v*d^2 ≤ N)) lu
  apply mem_union_right
  refine mem_biUnion.mpr ⟨d,mem_Icc.mpr (by omega),mem_image.mpr ⟨(u,v),fitbox,?_⟩⟩
  change (1+d*u)*(1+d*v) = q*r
  rw [show 1+d*u = q by omega,show 1+d*v = r by omega]

theorem unconditional_exceptions {X D K : ℕ} (hd : 0 < D)
    (fit : fits (2*X+2) D K) :
    (exceptions23 X).card ≤ budget (2*X+2) D K := by
  have sub : exceptions23 X ⊆ smallProducts D ∪ beyond (2*X+2) K D (2*X+2) := by
    intro n hn
    obtain ⟨t,q,r,hq,hr,h,m,base⟩ := mem_filter.mp hn
    subst n
    exact cover_product hq hr h (mem_Icc.mp t).2 fit base.2.1
  have small_size : (smallProducts D).card ≤ D^3 := card_image_le.trans (small_card D)
  have large_size : (beyond (2*X+2) K D (2*X+2)).card ≤ K*(2*X+2)/D := by
    rw [Nat.le_div_iff_mul_le hd,mul_comm]
    exact tail_budget ..
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add small_size large_size))

theorem verified_failure_bound {X D K : ℕ} (hx : 3 ≤ X) (hd : 0 < D)
    (fit : fits (2*X+2) D K) :
    rejected23 X ≤ failureCap X ∧
    failureCap X ≤ rejected23 X + budget (2*X+2) D K :=
  ⟨failure_upper hx,(failure_accuracy X).trans
    (Nat.add_le_add_left (unconditional_exceptions hd fit) _)⟩

#print axioms unconditional_exceptions
#print axioms verified_failure_bound
end
end ShiftTest.Facts

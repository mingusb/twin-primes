import OneCharge
import WeightedBudget

/-! Count the residues of a family of products, even when the products
are much larger than the input. They need not be distinct modulo r.
The collision bound accounts for coincidences across all r at once. -/
namespace ShiftTransfer.Menu
open Finset SieveKit ShiftTest ShiftTest.Facts Products RemainderPairs Classical
noncomputable section

def stride (W : Finset ℕ) (r : ℕ) := W.lcm fun a => orderOf (a : ZMod r)
def line (W : Finset ℕ) (M r : ℕ) :=
  (Icc 1 (M/stride W r)).image fun i => (i*stride W r+1)*r
def factors (W : Finset ℕ) (N L M : ℕ) :=
  (Icc (2^L) N).filter fun r => r.Prime ∧ 0 < stride W r ∧ stride W r ≤ M

theorem roots {W : Finset ℕ} {r : ℕ} (hr : r.Prime) (hp : 0 < stride W r) :
    (residues W r).card ≤ stride W r := by
  let : Fact r.Prime := ⟨hr⟩
  let : DecidableEq (ZMod r) := Classical.decEq _
  apply le_trans _ ((Multiset.toFinset_card_le _).trans
    (Polynomial.card_nthRoots (stride W r) (1 : ZMod r)))
  apply card_le_card_of_injOn (fun n : ℕ => (n : ZMod r))
  · intro n hn
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hn
    apply (Polynomial.mem_nthRootsFinset hp _).mpr
    have h : (a : ZMod r)^(stride W r) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (dvd_lcm ha)
    simpa using h
  · intro a ha b hb e
    obtain ⟨u,_,rfl⟩ := mem_image.mp ha
    obtain ⟨v,_,rfl⟩ := mem_image.mp hb
    exact (ZMod.natCast_eq_natCast_iff ..).mp (by simpa using e :
      (u : ZMod r) = (v : ZMod r))

def outer (N M L B : ℕ) (bs : List ℕ) :=
  (factors (words bs (2^B)) N L M).biUnion (line (words bs (2^B)) M)

theorem capture {N M L n q r : ℕ} {bs : List ℕ} (hi : n ≤ N)
    (hq : q.Prime) (hr : r.Prime) (eq : q*r = n)
    (lower : 2^L ≤ r) (upper : q ≤ M) (pa : passesList bs n) (B : ℕ) :
    n ∈ outer N M L B bs := by
  have hpos := hq.one_lt
  let W := words bs (2^B)
  have dv : stride W r ∣ q-1 := by
    apply Finset.lcm_dvd
    intro a ha
    have ha' := mem_filter.mp ha
    apply orderOf_dvd_of_pow_eq_one
    apply lower_mod hq hr
    exact products_pass hq.one_lt hr (show passesList bs (q*r) from eq.symm ▸ pa)
      (mem_Icc.mp ha'.1).1 ha'.2
  have pos := Nat.pos_of_dvd_of_pos dv (Nat.sub_pos_of_lt hpos)
  have short := Nat.le_of_dvd (Nat.sub_pos_of_lt hpos) dv
  have limit := (Nat.le_mul_of_pos_left r hq.pos).trans (eq.le.trans hi)
  have hit : r ∈ factors W N L M :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨lower,limit⟩,hr,pos,short.trans (by omega)⟩
  refine mem_biUnion.mpr ⟨r,hit,mem_image.mpr ⟨(q-1)/stride W r,mem_Icc.mpr ⟨?_,?_⟩,?_⟩⟩
  · exact Nat.div_pos short pos
  · exact Nat.div_le_div_right (by omega)
  rw [Nat.div_mul_cancel dv,Nat.sub_add_cancel (by omega),eq]

theorem priced {N M L B C : ℕ} {bs : List ℕ}
    (pos : 0 < C) (large : C ≤ (words bs (2^B)).card) :
    L*(C-M)*(outer N M L B bs).card ≤ C*B*M := by
  let W := words bs (2^B)
  refine quantitative (pos.trans_le large) large ?_ ?_ (line W M) ?_ ?_
  · intro a ha
    exact (mem_Icc.mp (mem_filter.mp ha).1).2
  · intro r hr
    exact ⟨(mem_filter.mp hr).2.1,(mem_Icc.mp (mem_filter.mp hr).1).1⟩
  · intro r hr
    obtain ⟨_,p,d,u⟩ := mem_filter.mp hr
    exact (roots p d).trans u
  intro r hr
  obtain ⟨_,p,d,_⟩ := mem_filter.mp hr
  have row : (line W M r).card ≤ M/stride W r := by
    apply card_image_le.trans
    rw [Nat.card_Icc,Nat.add_sub_cancel]
  exact (Nat.mul_le_mul (roots p d) row).trans (Nat.mul_div_le _ _)

theorem double {N M L B : ℕ} {bs : List ℕ} (pos : 0 < M)
    (large : 2*M ≤ (words bs (2^B)).card) :
    L*(outer N M L B bs).card ≤ 2*B*M := by
  have h := priced (N:=N) (M:=M) (L:=L) (Nat.mul_pos (by decide) pos) large
  rw [show 2*M-M=M by omega] at h
  apply Nat.le_of_mul_le_mul_left _ pos
  linarith only [h]

theorem contained {X b L : ℕ} {bs : List ℕ} (hx : 3 ≤ X)
    (size : 2*X+2 < (b+1)^3) (scale : (2^L)^2 ≤ X) (B : ℕ) :
    localErrors X (cheap b bs) ⊆ outer (2*X+2) (2*X+2).sqrt L B bs := by
  intro n hn
  obtain ⟨w,ok,bad⟩ := mem_filter.mp hn
  obtain ⟨lo,hi⟩ := mem_Ioc.mp w
  obtain ⟨tr,_,pa⟩ := test.mp ok
  have few := thin (by omega : 1<n) (hi.trans_lt size) bad tr
  obtain ⟨q,r,hq,hr,le,eq⟩ := (product_iff (n-2)).mpr
    (by rw [Nat.sub_add_cancel (by omega : 2 ≤ n)]; exact ⟨few,bad⟩)
  rw [Nat.sub_add_cancel (by omega : 2 ≤ n)] at eq
  have lower : 2^L ≤ r := by
    by_contra! small
    have u := Nat.mul_le_mul (le.trans small.le) small.le
    rw [eq,← sq] at u
    exact lo.not_ge (u.trans scale)
  have upper : q ≤ (2*X+2).sqrt :=
    Nat.le_sqrt.mpr ((Nat.mul_le_mul_left q le).trans (eq.le.trans hi))
  exact capture hi hq hr eq lower upper pa B

theorem general {X b L B C : ℕ} {bs : List ℕ} (hx : 3 ≤ X) (hb : 3 ≤ b)
    (size : 2*X+2 < (b+1)^3) (scale : (2^L)^2 ≤ X)
    (pos : 0 < C) (large : C ≤ (words bs (2^B)).card) :
    L*(C-(2*X+2).sqrt)*(pairCount X (cheap b bs)-T X) ≤ C*B*(2*X+2).sqrt := by
  have sub := card_le_card (contained (bs:=bs) hx size scale B)
  have f := (avoided (bs:=bs) hx hb).trans (Nat.add_le_add_left sub _)
  exact (Nat.mul_le_mul_left _ (Nat.sub_le_iff_le_add'.mpr f)).trans (priced pos large)

/-- A certificate usable with any prime-base menu, even with gaps
or repeated entries. The tested integers are screened on both sides. -/
theorem certificate {X b L B : ℕ} {bs : List ℕ} (hx : 3 ≤ X) (hb : 3 ≤ b)
    (size : 2*X+2 < (b+1)^3) (scale : (2^L)^2 ≤ X)
    (large : 2*(2*X+2).sqrt ≤ (words bs (2^B)).card) :
    L*(pairCount X (cheap b bs)-T X) ≤ 2*B*(2*X+2).sqrt := by
  have sub := card_le_card (contained (bs:=bs) hx size scale B)
  have f := (avoided (bs:=bs) hx hb).trans (Nat.add_le_add_left sub _)
  exact (Nat.mul_le_mul_left L (Nat.sub_le_iff_le_add'.mpr f)).trans
    (double (Nat.le_sqrt.mpr (by omega)) large)

#print axioms general
#print axioms certificate
end
end ShiftTransfer.Menu

module
public import FactSieveScale

@[expose] public section


/-! An upper bound for actual rejections, and even for every composite
partner in the pool. The right side uses only small primes and lengths. -/
namespace ShiftTest.Facts.Sieve
open Classical Finset
noncomputable section

def candidates (N y : ℕ) :=
  (Icc 1 N.sqrt).filter fun q => q.Prime ∧ y < q

def column (X q : ℕ) :=
  (range ((2*X+2)/q+1)).filter fun r =>
    r.Prime ∧ q ≤ r ∧ ∃ p ∈ band X, p.Prime ∧ q*r = p+2

def composites (X y : ℕ) :=
  (eligiblePool X (removeSmall y)).filter fun p => ¬ (p+2).Prime

lemma no_small {x l : ℕ} (pr : x.Prime) (lt : l < x) (gt : 2 < l) : ¬ l ∣ x := by
  intro d
  have e := pr.eq_one_or_self_of_dvd _ d
  omega

lemma excluded {q r p U : ℕ} (hq : q.Prime) (hr : r.Prime) (hp : p.Prime)
    (sum : q*r = p+2) (rp : U < r) (pp : U < p) :
    avoids q r (family U q) := by
  intro S hs l hl
  obtain ⟨pr,le,gt,ne⟩ := factors hs hl
  have nr := no_small hr (le.trans_lt rp) gt
  have np := no_small hp (le.trans_lt pp) gt
  have nq : ¬ l ∣ q := fun d => ne ((hq.eq_one_or_self_of_dvd _ d).resolve_left pr.ne_one)
  constructor
  · exact mt (ZMod.natCast_eq_zero_iff ..).mp (mt pr.dvd_mul.mp (not_or.mpr ⟨nq,nr⟩))
  intro e
  rw [sum,Nat.cast_add,Nat.cast_ofNat] at e
  apply np
  apply (ZMod.natCast_eq_zero_iff ..).mp
  exact add_right_cancel (e.trans (zero_add _).symm)

theorem column_bound {X U q : ℕ} (hu : 1 ≤ U) (lim : U^2 ≤ X) (hq : q.Prime) :
    (column X q).card * harmonic (nodes U q)^2 ≤
      (↑((2*X+2)/q+1):ℝ) + (U:ℝ)^12 := by
  apply group_bound hq hu (filter_subset ..)
  intro r hr
  obtain ⟨_,pr,le,p,mem,pp,eq⟩ := mem_filter.mp hr
  have lo := (inside.mp mem).1
  have uu : U ≤ X := (Nat.le_mul_of_pos_right U hu).trans (by rwa [← sq])
  have lt : U < r := by
    by_contra! bad
    have h := Nat.mul_le_mul (le.trans bad) bad
    rw [← sq] at h
    omega
  exact excluded hq pr pp eq lt (by omega)

theorem cover (X y : ℕ) :
    (composites X y).card ≤ ∑ q ∈ candidates (2*X+2) y, (column X q).card := by
  let A := candidates (2*X+2) y
  let B := fun q => (column X q).image (fun r => q*r-2)
  have sub : composites X y ⊆ A.biUnion B := by
    intro p h
    obtain ⟨el,np⟩ := mem_filter.mp h
    obtain ⟨ca,cut⟩ := mem_filter.mp el
    obtain ⟨pi,at2⟩ := mem_filter.mp ca
    obtain ⟨banded,pr⟩ := mem_filter.mp pi
    have hi := (inside.mp banded).2
    obtain ⟨q,r,hq,hr,le,eq⟩ := (product_iff p).mpr ⟨at2,np⟩
    have cap : q*r ≤ 2*X+2 := by omega
    have large : y < q := by
      have d : q ∣ p+2 := ⟨r,eq.symm⟩
      exact lt_of_lt_of_le cut (Nat.minFac_le_of_dvd hq.two_le d)
    have i : q ∈ A := mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hq.pos,Nat.le_sqrt.mpr ((Nat.mul_le_mul_left q le).trans cap)⟩,hq,large⟩
    have low : r ≤ (2*X+2)/q :=
      (Nat.le_div_iff_mul_le hq.pos).mpr (by rwa [mul_comm])
    have j : r ∈ column X q :=
      mem_filter.mpr ⟨mem_range.mpr (by omega),hr,le,p,banded,pr,eq⟩
    exact mem_biUnion.mpr ⟨q,i,mem_image.mpr ⟨r,j,by omega⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum (fun _ _ => card_image_le)))

lemma rejection_le {X : ℕ} (hx : 3 ≤ X) :
    rejected23 X ≤ (composites X 0).card := by
  apply card_le_card
  intro p hp
  obtain ⟨a,h⟩ := mem_filter.mp hp
  have banded := (mem_filter.mp (mem_filter.mp a).1).1
  have lo := (inside.mp banded).1
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨a,Nat.minFac_pos _⟩,
    fun pr => h (test_accepts_prime pr (by omega)).2⟩

#print axioms column_bound
#print axioms cover

def cost (N y U : ℕ) := ∑ q ∈ candidates N y, (N/q+1+U^12)

theorem uniform {X U y : ℕ} {v : ℝ} (hu : 1 ≤ U) (lim : U^2 ≤ X)
    (h : 0 ≤ v) (bound : ∀ q ∈ candidates (2*X+2) y, v ≤ harmonic (nodes U q)^2) :
    (composites X y).card * v ≤ cost (2*X+2) y U := by
  have le : ((composites X y).card:ℝ) ≤
      ↑(∑ q ∈ candidates (2*X+2) y, (column X q).card) := by exact_mod_cast cover X y
  refine (mul_le_mul_of_nonneg_right le h).trans ?_
  rw [Nat.cast_sum,sum_mul,cost,Nat.cast_sum]
  refine sum_le_sum (fun q hq => ?_)
  rw [Nat.cast_add,Nat.cast_pow]
  exact (mul_le_mul_of_nonneg_left (bound q hq) (by positivity)).trans
    (column_bound hu lim (mem_filter.mp hq).2.1)

theorem size_only_rejections {X U : ℕ} (hx : 3 ≤ X) (hu : 1 ≤ U) (lim : U^2 ≤ X) :
    rejected23 X * (H U / 3)^2 ≤ cost (2*X+2) 0 U := by
  have hn := sq_nonneg (H U / 3)
  have le : (rejected23 X:ℝ) ≤ (composites X 0).card := by exact_mod_cast rejection_le hx
  refine (mul_le_mul_of_nonneg_right le hn).trans (uniform hu lim hn ?_)
  intro q hq
  have h := harmonic_lower (mem_filter.mp hq).2.1 U
  have pos : 0 ≤ H U := harmonic_nonneg _
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

theorem size_only_cut {X U y : ℕ} (hu : 1 ≤ U) (lim : U^2 ≤ X) (le : U ≤ y) :
    (composites X y).card * harmonic (odds U)^2 ≤ cost (2*X+2) y U := by
  refine uniform hu lim (sq_nonneg _) ?_
  intro q hq
  rw [odds_eq (Or.inr (le.trans_lt (mem_filter.mp hq).2.2))]

#print axioms size_only_rejections
#print axioms size_only_cut

end
end ShiftTest.Facts.Sieve

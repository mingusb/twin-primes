module
public import FactSieveProgression

@[expose] public section


/-! Only the odd numbers r with X+2 < qr ≤ 2X+2 can contribute. -/
namespace ShiftTest.Facts.Sieve
open Classical Finset
noncomputable section

def firstOdd (X q : ℕ) := 2*(((X+2)/q+1)/2)+1
def length (X q : ℕ) := X/(2*q)+1

lemma locate {X q : ℕ} (hx : 3 ≤ X) (hq : q.Prime) :
    column X q ⊆ (range (length X q)).image (fun n => firstOdd X q+2*n) := by
  intro r hr
  obtain ⟨_,pr,le,p,mem,_,eq⟩ := mem_filter.mp hr
  obtain ⟨lo,hi⟩ := inside.mp mem
  have odd : r%2 = 1 := by
    rcases pr.eq_two_or_odd with e | e
    · subst r; omega
    exact e
  have start : (X+2)/q < r := (Nat.div_lt_iff_lt_mul hq.pos).mpr (by rw [mul_comm]; omega)
  let n := (r-firstOdd X q)/2
  have en : r = firstOdd X q + 2*n := by unfold n firstOdd; omega
  have lower : X+2 < q*firstOdd X q := by
    rw [mul_comm,← Nat.div_lt_iff_lt_mul hq.pos]
    unfold firstOdd
    omega
  have prod : n*(2*q) ≤ X := by
    have w : q*r = q*firstOdd X q + n*(2*q) := by rw [en]; ring
    omega
  have good := (Nat.le_div_iff_mul_le (show 0 < 2*q from Nat.mul_pos (by decide) hq.pos)).mpr prod
  exact mem_image.mpr ⟨n,mem_range.mpr (by unfold length; omega),en.symm⟩

theorem window {X U q : ℕ} (hx : 3 ≤ X) (hu : 1 ≤ U) (lim : U^2 ≤ X) (hq : q.Prime) :
    (column X q).card * mass (family U q)^2 ≤
      length X q * mass (family U q) + error U := by
  apply sieve_prog hq (locate hx hq)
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

lemma unit_mass {U q : ℕ} (hu : 1 ≤ U) (hq : q.Prime) :
    1 ≤ mass (family U q) := by
  have i : 1 ∈ nodes U q := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hu⟩,
    Nat.prime_two.not_dvd_one,hq.not_dvd_one⟩
  have one : 1 ≤ harmonic (nodes U q) := by
    simpa only [Nat.cast_one,div_one,harmonic] using single_le_sum
      (f:=fun x : ℕ => 1/(x:ℝ)) (fun _ _ => by positivity) i
  exact (one_le_pow₀ one).trans (mass_lower hq U)

theorem window_simple {X U q : ℕ} (hx : 3 ≤ X) (hu : 1 ≤ U) (lim : U^2 ≤ X) (hq : q.Prime) :
    (column X q).card * harmonic (nodes U q)^2 ≤ (length X q:ℝ) + error U := by
  have e := window hx hu lim hq
  have hw := unit_mass hu hq
  have err : 0 ≤ error U := by unfold error; positivity
  refine (mul_le_mul_of_nonneg_left (mass_lower hq U) (by positivity :
    (0:ℝ) ≤ (column X q).card)).trans ?_
  apply le_of_mul_le_mul_right _ (show 0 < mass (family U q) by linarith)
  rw [mul_assoc,← sq,add_mul]
  exact e.trans (add_le_add_right (le_mul_of_one_le_right err hw) _)

#print axioms window
#print axioms window_simple

def costOdd (X y U : ℕ) := ∑ q ∈ candidates (2*X+2) y, ((length X q:ℝ) + error U)

theorem narrow {X U y : ℕ} {v : ℝ} (hx : 3 ≤ X) (hu : 1 ≤ U) (lim : U^2 ≤ X)
    (h : 0 ≤ v) (bound : ∀ q ∈ candidates (2*X+2) y, v ≤ harmonic (nodes U q)^2) :
    (composites X y).card * v ≤ costOdd X y U := by
  have le : ((composites X y).card:ℝ) ≤
      ↑(∑ q ∈ candidates (2*X+2) y, (column X q).card) := by exact_mod_cast cover X y
  refine (mul_le_mul_of_nonneg_right le h).trans ?_
  rw [Nat.cast_sum,sum_mul,costOdd]
  refine sum_le_sum (fun q hq => ?_)
  exact (mul_le_mul_of_nonneg_left (bound q hq) (by positivity)).trans
    (window_simple hx hu lim (mem_filter.mp hq).2.1)

theorem narrow_rejections {X U : ℕ} (hx : 3 ≤ X) (hu : 1 ≤ U) (lim : U^2 ≤ X) :
    rejected23 X * (H U / 3)^2 ≤ costOdd X 0 U := by
  have hn := sq_nonneg (H U / 3)
  have le : (rejected23 X:ℝ) ≤ (composites X 0).card := by exact_mod_cast rejection_le hx
  refine (mul_le_mul_of_nonneg_right le hn).trans (narrow hx hu lim hn ?_)
  intro q hq
  have h := harmonic_lower (mem_filter.mp hq).2.1 U
  have pos : 0 ≤ H U := harmonic_nonneg _
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

theorem narrow_cut {X U y : ℕ} (hx : 3 ≤ X) (hu : 1 ≤ U) (lim : U^2 ≤ X) (le : U ≤ y) :
    (composites X y).card * harmonic (odds U)^2 ≤ costOdd X y U := by
  refine narrow hx hu lim (sq_nonneg _) ?_
  intro q hq
  rw [odds_eq (Or.inr (le.trans_lt (mem_filter.mp hq).2.2))]


lemma window_cost {X U y k : ℕ} (cut : 2*X+2 < (y+1)^(k+1)) :
    costOdd X y U ≤ ↑(X/2:ℕ) * (k:ℝ) + ↑(Nat.sqrt (2*X+2)) * (1+error U) := by
  let A := candidates (2*X+2) y
  have c : A.card ≤ Nat.sqrt (2*X+2) := by
    calc
      _ ≤ (Icc 1 (Nat.sqrt (2*X+2))).card := card_le_card (filter_subset ..)
      _ = _ := by rw [Nat.card_Icc,Nat.add_sub_cancel]
  have le : (∑ q ∈ A, (X/2)/q) ≤ X/2*k := by
    rw [incidence]
    calc
      _ ≤ ∑ _i ∈ range (X/2), k := sum_le_sum (fun i hi =>
         divisors_below cut (Nat.succ_pos i) ((mem_range.mp hi).trans_le (by omega)))
      _ = _ := by rw [sum_const,card_range,smul_eq_mul]
  have pos : 0 ≤ error U := by unfold error; positivity
  have eq : costOdd X y U =
      ↑(∑ q ∈ A, (X/2)/q) + ↑A.card * (1+error U) := by
    unfold costOdd length
    simp only [← Nat.div_div_eq_div_mul,Nat.cast_add,Nat.cast_one,add_assoc,
      sum_add_distrib,Nat.cast_sum,sum_const,nsmul_eq_mul,mul_add,A]
  rw [eq]
  exact add_le_add (by exact_mod_cast le)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast c) (by positivity))

#print axioms narrow_rejections
#print axioms window_cost

end
end ShiftTest.Facts.Sieve

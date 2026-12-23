import FactSieveWindow

/-! An obstruction for the particular aggregated bound. Its allowance
also covers every member of the pool, including all twins. -/
namespace ShiftTest.Facts.Sieve
open Classical Finset
noncomputable section

lemma unscaled {i L U : ℕ} {good : Finset ℕ}
    (sub : good ⊆ (range L).image (fun n => i+2*n))
    (ok : ∀ r ∈ good, avoids 1 r (family U 2)) :
    good.card * mass (family U 2)^2 ≤ L * mass (family U 2) + error U := by
  let F := family U 2
  have a : ∀ S ∈ F, admissible 1 S := by
    intro S hs l hl
    obtain ⟨pr,_,gt,_⟩ := factors hs hl
    exact ⟨pr,gt,Nat.coprime_one_left _⟩
  have le := pow_le_pow_left₀ (sum_nonneg (s:=F) (f:=charge)
    (fun _ _ => by unfold charge; positivity)) charge_sum 2
  have err : (∑ S ∈ F, charge S)^2 ≤ error U := le.trans_eq (by unfold error; ring)
  calc
    _ = ∑ _r ∈ good, (mass F)^2 := by rw [sum_const,nsmul_eq_mul]
    _ = ∑ r ∈ good, (score 1 F r)^2 :=
      sum_congr rfl (fun r hr => by rw [score_good (ok r hr)])
    _ ≤ ∑ r ∈ (range L).image (fun n => i+2*n), (score 1 F r)^2 :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)
    _ = ∑ r ∈ range L, (score 1 F (i+2*r))^2 := by
      rw [sum_image (by intro a _ b _ eq; dsimp at eq; omega)]
    _ ≤ _ := (square_prog a i L).trans (add_le_add_right err _)

def partners (X y : ℕ) :=
  (eligiblePool X (removeSmall y)).image (fun p => p+2)

lemma whole_avoids {X U y : ℕ} (lim : U ≤ X) (le : U ≤ y) :
    ∀ n ∈ partners X y, avoids 1 n (family U 2) := by
  intro n hn S hs l hl
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
  obtain ⟨a,h⟩ := mem_filter.mp hp
  obtain ⟨banded,pr⟩ := mem_filter.mp (mem_filter.mp a).1
  obtain ⟨pl,t,gt,_⟩ := factors hs hl
  have small := t.trans_lt (lim.trans_lt (inside.mp banded).1)
  have np := no_small pr small gt
  have no : ¬ l ∣ p+2 := fun d =>
    (lt_of_le_of_lt (t.trans le) (show y < (p+2).minFac from h)).not_ge
      (Nat.minFac_le_of_dvd pl.two_le d)
  rw [one_mul]
  refine ⟨mt (ZMod.natCast_eq_zero_iff ..).mp no,?_⟩
  intro e
  rw [Nat.cast_add,Nat.cast_ofNat] at e
  exact np ((ZMod.natCast_eq_zero_iff ..).mp (add_right_cancel (e.trans (zero_add _).symm)))

lemma pool_progression {X y : ℕ} (hx : 3 ≤ X) :
    partners X y ⊆ (range (X/2+1)).image (fun n => firstOdd X 1 + 2*n) := by
  intro n hn
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
  obtain ⟨a,_⟩ := mem_filter.mp hp
  obtain ⟨banded,pr⟩ := mem_filter.mp (mem_filter.mp a).1
  obtain ⟨lo,hi⟩ := inside.mp banded
  have odd := pr.eq_two_or_odd.resolve_left (by omega)
  refine mem_image.mpr ⟨(p+2-firstOdd X 1)/2,mem_range.mpr ?_,?_⟩ <;>
    simp only [firstOdd,Nat.div_one] <;> omega

def poolSize (X y : ℕ) := (eligiblePool X (removeSmall y)).card

theorem whole_pool {X U y : ℕ} (hx : 3 ≤ X) (hu : 1 ≤ U) (lim : U ≤ X) (le : U ≤ y) :
    poolSize X y * harmonic (odds U)^2 ≤ (↑(X/2+1:ℕ):ℝ) + error U := by
  have c : (partners X y).card = poolSize X y :=
    card_image_of_injOn (by intro i _ j _ h; dsimp at h; omega)
  have e := unscaled (pool_progression hx) (whole_avoids lim le)
  rw [c] at e
  have hw := unit_mass hu Nat.prime_two
  have err : 0 ≤ error U := by unfold error; positivity
  have h := mass_lower Nat.prime_two U
  rw [odds_eq (Or.inl rfl)] at h
  refine (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ poolSize X y)).trans ?_
  apply le_of_mul_le_mul_right _ (show 0 < mass (family U 2) by linarith)
  rw [mul_assoc,← sq,add_mul]
  exact e.trans (add_le_add_right (le_mul_of_one_le_right err hw) _)

#print axioms whole_pool

def allowance (X U k : ℕ) : ℝ :=
  ↑(X/2:ℕ) * (k:ℝ) + ↑(Nat.sqrt (2*X+2)) * (1+error U)

theorem aggregate_covers_all {X U y k : ℕ} (hx : 3 ≤ X) (hu : 1 ≤ U)
    (lim : U ≤ X) (le : U ≤ y) (hk : 1 ≤ k) :
    poolSize X y * harmonic (odds U)^2 ≤ allowance X U k := by
  have h := whole_pool hx hu lim le
  have k' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have m : (1:ℝ) ≤ Nat.sqrt (2*X+2) := by
    exact_mod_cast Nat.le_sqrt.mpr (by omega : 1*1 ≤ 2*X+2)
  have pos : 0 ≤ error U := by unfold error; positivity
  apply h.trans
  rw [Nat.cast_add,Nat.cast_one,add_assoc,allowance]
  exact add_le_add (le_mul_of_one_le_right (by positivity) k')
    (le_mul_of_one_le_left (by positivity) m)

theorem no_strict_surplus {X U y k : ℕ} (hx : 3 ≤ X) (hu : 1 ≤ U)
    (lim : U^2 ≤ X) (le : U ≤ y) (hk : 1 ≤ k) (cut : 2*X+2 < (y+1)^(k+1)) :
    (composites X y).card * harmonic (odds U)^2 ≤ allowance X U k ∧
    ¬ allowance X U k < poolSize X y * harmonic (odds U)^2 := by
  have u := (Nat.le_mul_of_pos_right U hu).trans (show U*U ≤ X by rwa [← sq])
  exact ⟨(narrow_cut hx hu lim le).trans (window_cost cut),
    (aggregate_covers_all hx hu u le hk).not_gt⟩

theorem pool_balance {X y : ℕ} (le : y ≤ X+2) :
    poolSize X y = T X + (composites X y).card := by
  have eq : (eligiblePool X (removeSmall y)).filter (fun p => (p+2).Prime) = truePairs X := by
    ext p
    constructor
    · intro hp
      obtain ⟨a,t⟩ := mem_filter.mp hp
      obtain ⟨m,pr⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp a).1).1
      exact mem_filter.mpr ⟨m,pr,t⟩
    intro hp
    obtain ⟨m,pr,t⟩ := mem_filter.mp hp
    have e : atMostTwo (p+2) := by
      rw [atMostTwo,ArithmeticFunction.cardFactors_apply_prime t]; decide
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨m,pr⟩,e⟩,
      safe_cut le p m t⟩,t⟩
  have count := card_filter_add_card_filter_not (s:=eligiblePool X (removeSmall y))
    (fun p => (p+2).Prime)
  rw [eq] at count
  exact count.symm

#print axioms no_strict_surplus
#print axioms pool_balance

end
end ShiftTest.Facts.Sieve

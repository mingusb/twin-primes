module
public import FactTabulation

@[expose] public section


/-! A fixed list of two bases. FixedThreshold.unconditional supplies
the ErrorEstimate used here. TightPair.earlier lowers the cutoff.
The required frequency of passes remains an open hypothesis. -/
namespace ShiftTest.Facts
open Classical Finset ArithmeticFunction Filter
noncomputable section

def twoBases (n : ℕ) : Prop :=
  n.sqrt^2 ≠ n ∧ 2^(n-1) ≡ 1 [MOD n] ∧ 3^(n-1) ≡ 1 [MOD n]

def fooled23 (n : ℕ) : Prop :=
  ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧ q*r = n ∧ twoBases n

def exceptions23 (X : ℕ) := (Icc 1 (2*X+2)).filter fooled23

def passes23 (X : ℕ) (eligible : ℕ → Prop) :=
  (primes X).filter fun p => eligible (p+2) ∧ twoBases (p+2)

def cubeCut (n : ℕ) := n < n.minFac^3
def atMostTwo (n : ℕ) := cardFactors n ≤ 2

theorem cube_implies_two {n : ℕ} (hn : 2 ≤ n) (h : cubeCut n) : atMostTwo n :=
  Nat.le_of_lt_succ (ShiftParity.countLimit (k:=3) hn h)

theorem false_positive23 {n : ℕ} (hn : 1 < n) (non : ¬ n.Prime)
    (two : atMostTwo n) (h : twoBases n) : fooled23 n := by
  have pos := cardFactors_pos_iff_one_lt.mpr hn
  have nt : cardFactors n ≠ 1 := fun e => non (cardFactors_eq_one_iff_prime.mp e)
  unfold atMostTwo at two
  obtain ⟨q,r,hq,hr,u,_,m⟩ := extract_pair hn (by omega)
  refine ⟨q,r,hq,hr,?_,m,h⟩
  rcases u.eq_or_lt with eq | lt
  · subst r
    exact False.elim (h.1 (by rw [← m,Nat.sqrt_eq,sq]))
  exact lt

theorem count23 (X : ℕ) {eligible : ℕ → Prop}
    (h : ∀ n, 2 ≤ n → eligible n → atMostTwo n) :
    (passes23 X eligible).card ≤ T X + (exceptions23 X).card := by
  let back := (exceptions23 X).image (fun n => n-2)
  have sub : passes23 X eligible ⊆ truePairs X ∪ back := by
    intro p hp
    obtain ⟨a,good,base⟩ := mem_filter.mp hp
    obtain ⟨t,pr⟩ := mem_filter.mp a
    by_cases e : (p+2).Prime
    · exact mem_union_left _ (mem_filter.mpr ⟨t,pr,e⟩)
    have lim := (inside.mp t).2
    exact mem_union_right _ (mem_image.mpr ⟨p+2,mem_filter.mpr
      ⟨mem_Icc.mpr (by omega),false_positive23 (by omega) e (h _ (by omega) good) base⟩,
      Nat.add_sub_cancel ..⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (show back.card ≤ (exceptions23 X).card from card_image_le) _))

def ErrorEstimate : Prop :=
  ∀ᶠ X : ℕ in atTop, (exceptions23 X).card^3 < X^2

def Enough (eligible : ℕ → Prop) : Prop :=
  ∀ a : ℕ, ∃ X > a, X^2 ≤ (passes23 X eligible).card^3

theorem enough_for_twins {eligible : ℕ → Prop}
    (h : ∀ n, 2 ≤ n → eligible n → atMostTwo n)
    (err : ErrorEstimate) (many : Enough eligible) :
    PaperLib.Nat.TwinPrimeConjecture := by
  obtain ⟨b,cut⟩ := eventually_atTop.1 err
  apply turn_iff.mpr
  intro a
  obtain ⟨X,hX,lower⟩ := many (max a b)
  have up := cut X (by omega)
  refine ⟨X,by omega,(exact_sign X).mpr ?_⟩
  by_contra! zero
  have v := count23 X h
  rw [Nat.eq_zero_of_le_zero zero,zero_add] at v
  exact (up.trans_le lower).not_ge (Nat.pow_le_pow_left v 3)

theorem cube_route (err : ErrorEstimate) (many : Enough cubeCut) :
    PaperLib.Nat.TwinPrimeConjecture :=
  enough_for_twins (fun _ h => cube_implies_two h) err many

theorem chen_route (err : ErrorEstimate) (many : Enough atMostTwo) :
    PaperLib.Nat.TwinPrimeConjecture :=
  enough_for_twins (fun _ _ => id) err many

#print axioms count23
#print axioms cube_route
#print axioms chen_route
end
end ShiftTest.Facts

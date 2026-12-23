module
public import ProductTail
public import TwinClosure

@[expose] public section


/-! A distribution estimate for composite partners that pass a collection
of tests. No statistical independence, sampling hypothesis or unspecified
constant is used. The remaining lower bound on the pass count is separate. -/
namespace ShiftTest.Facts.Products
open Classical Finset
noncomputable section

def passes (X : ℕ) (bs : List ℕ) := (pool23 X).filter fun p =>
  (p+2).sqrt^2 ≠ p+2 ∧ passesList bs (p+2)

def mistakes (X : ℕ) (bs : List ℕ) :=
  (passes X bs).filter fun p => ¬ (p+2).Prime

theorem balance (X : ℕ) (bs : List ℕ) :
    T X + (mistakes X bs).card = (passes X bs).card := by
  have eq : (passes X bs).filter (fun p => (p+2).Prime) = truePairs X := by
    ext p
    constructor
    · intro h
      obtain ⟨i,pr⟩ := mem_filter.mp h
      have a := mem_filter.mp (mem_filter.mp (mem_filter.mp i).1).1
      exact mem_filter.mpr ⟨a.1,a.2,pr⟩
    intro h
    obtain ⟨i,pr,tw⟩ := mem_filter.mp h
    have few : atMostTwo (p+2) := by
      rw [atMostTwo,ArithmeticFunction.cardFactors_apply_prime tw]
      decide
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_filter.mpr ⟨i,pr⟩,few⟩,(keep_prime tw bs).2⟩,tw⟩
  change (truePairs X).card + _ = _
  rw [← eq]
  exact card_filter_add_card_filter_not (s:=passes X bs) (fun p => (p+2).Prime)

theorem too_many_roots {X p D K : ℕ} {bs : List ℕ} (hx : 3 ≤ X)
    (big : 2*D < (words bs X.sqrt).card) (fit : ready (2*X+2) D K)
    (hp : p ∈ mistakes X bs) : p+2 ∈ region (2*X+2) K D (2*X+2) := by
  obtain ⟨a,non⟩ := mem_filter.mp hp
  obtain ⟨b,ns,pass⟩ := mem_filter.mp a
  obtain ⟨c,few⟩ := mem_filter.mp b
  obtain ⟨t,hpr⟩ := mem_filter.mp c
  obtain ⟨lo,hi⟩ := inside.mp t
  obtain ⟨q,r,hq,hr,h,prod⟩ := (product_iff p).mpr ⟨few,non⟩
  have odd : 2 < q := by
    rcases hq.eq_two_or_odd with e|e
    · rcases hpr.eq_two_or_odd with k|k <;> rw [e] at prod <;> omega
    have := hq.two_le
    omega
  have lt : q < r := h.lt_of_ne fun e => ns (by rw [← prod,e,Nat.sqrt_eq,sq])
  have small : X.sqrt < r := Nat.sqrt_lt.mpr
    (lt_of_lt_of_le (by omega : X < q*r) (Nat.mul_le_mul_right r h))
  rw [← prod] at pass ⊢
  exact into_region hq hr odd lt (by omega) fit (big.trans_le (force_gcd hq hr small pass))

theorem error {X D K : ℕ} {bs : List ℕ} (hx : 3 ≤ X) (hd : 0 < D)
    (big : 2*D < (words bs X.sqrt).card) (fit : ready (2*X+2) D K) :
    (mistakes X bs).card ≤ K*(2*X+2)/(4*D) := by
  have count : (mistakes X bs).card ≤ (region (2*X+2) K D (2*X+2)).card := by
    apply card_le_card_of_injOn (fun p => p+2)
    · exact fun _ h => too_many_roots hx big fit h
    · exact fun _ _ _ _ h => Nat.add_right_cancel h
  rw [Nat.le_div_iff_mul_le (by omega : 0 < 4*D),mul_comm]
  exact (Nat.mul_le_mul_left (4*D) count).trans (scaled_tail ..)

structure Certificate (X : ℕ) (bs : List ℕ) where
  D : ℕ
  K : ℕ
  positive : 0 < D
  enough : 2*D < (words bs X.sqrt).card
  fits : ready (2*X+2) D K

variable {X : ℕ} {bs : List ℕ}
def Certificate.cost (c : Certificate X bs) := c.K*(2*X+2)/(4*c.D)

theorem Certificate.limit (c : Certificate X bs) (hx : 3 ≤ X) :
    (mistakes X bs).card ≤ c.cost := error hx c.positive c.enough c.fits

def Certificate.extend (c : Certificate X bs) {more : List ℕ}
    (h : bs.toFinset ⊆ more.toFinset) : Certificate X more :=
  ⟨c.D,c.K,c.positive,c.enough.trans_le (card_le_card (words_mono le_rfl h)),c.fits⟩

def Certificate.floor (c : Certificate X bs) (hx : 3 ≤ X) : SieveKit.Floor X :=
  ⟨(passes X bs).card - c.cost,by
    have := balance X bs
    have := c.limit hx
    omega⟩

theorem close (h : ∀ B : ℕ, ∃ X > B, 3 ≤ X ∧ ∃ bs : List ℕ, ∃ c : Certificate X bs,
    c.cost < (passes X bs).card) : PaperLib.Nat.TwinPrimeConjecture := by
  apply TwinClosure.close
  intro B
  obtain ⟨X,g,hx,bs,c,room⟩ := h B
  exact ⟨X,g,TwinClosure.from_method (c.floor hx) (Nat.sub_pos_of_lt room)⟩

#print axioms balance
#print axioms error
#print axioms close
end
end ShiftTest.Facts.Products

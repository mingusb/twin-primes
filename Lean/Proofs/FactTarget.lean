module
public import FactBound

@[expose] public section


/-! A direct one-sided guarantee for any scorer using the two guards.
No assertions about the empirical distribution of the other facts are needed. -/
namespace ShiftTest.Facts
open Classical ArithmeticFunction Finset
noncomputable section

def guards (X : ℕ) := (strictRows X).filter fun p => baseTwo (p+2)

def scaleOK (X b : ℕ) : Prop := (2*X+2)^101 ≤ (b^2)^200

theorem pair_cap {n q r X b : ℕ} (hn : 1 < n) (hn' : n ≤ 2*X+2)
    (a : q = n.minFac) (mul : q*r = n) (u : closeFactors n)
    (hc : scaleOK X b) : r ≤ b^2 := by
  unfold closeFactors at u
  rw [← a] at u
  have h : n^99*r^200 ≤ n^99*(b^2)^200 := calc
    _ ≤ q^200*r^200 := Nat.mul_le_mul_right _ u
    _ = n^99*n^101 := by rw [← mul_pow,mul,← pow_add]
    _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hn' 101).trans hc)
  have hr := Nat.le_of_mul_le_mul_left h (pow_pos (by omega : 0 < n) _)
  exact (Nat.pow_le_pow_iff_left (by decide : 200 ≠ 0)).mp hr

theorem quantity {q d m : ℕ} (hq : q.Prime) (dv : d ∣ q-1) (hd : 0 < d)
    (hm : q ≤ m) : (q-1)/d ∈ Icc 1 (m/d) := by
  have p := hq.one_lt
  exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) dv) hd,
    Nat.div_le_div_right (by omega)⟩

theorem cover {q r b : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hq' : q ≤ b^2) (hr' : r ≤ b^2) (u : baseTwo (q*r)) :
    q*r-2 ∈ exceptional b := by
  let d := Nat.gcd (q-1) (r-1)
  have a : d ∣ q-1 := Nat.gcd_dvd_left _ _
  have c : d ∣ r-1 := Nat.gcd_dvd_right _ _
  have pq := hq.one_lt
  have pr := hr.one_lt
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
  by_cases k : d ≤ b
  · have z : r ∈ factorsAt d := by
      unfold d
      rw [Nat.gcd_comm]
      exact factor_at_gcd hr hq (by rwa [mul_comm])
    exact mem_union_left _ (mem_biUnion.mpr ⟨d,mem_Icc.mpr ⟨hd,k⟩,
      mem_image.mpr ⟨(q,r),mem_product.mpr ⟨factor_at_gcd hq hr u,z⟩,rfl⟩⟩)
  · have l : d ≤ q-1 := Nat.le_of_dvd (by omega) a
    apply mem_union_right
    apply mem_biUnion.mpr
    refine ⟨d,mem_Icc.mpr (by omega),mem_image.mpr
      ⟨((q-1)/d,(r-1)/d),mem_product.mpr
        ⟨quantity hq a hd hq',quantity hr c hd hr'⟩,?_⟩⟩
    dsimp
    rw [Nat.mul_div_cancel' a,Nat.mul_div_cancel' c,show 1+(q-1) = q by omega,
      show 1+(r-1) = r by omega]

theorem mistake {p X b : ℕ} (hc : scaleOK X b) (u : p ∈ guards X)
    (bad : ¬ (p+2).Prime) : p ∈ exceptional b := by
  obtain ⟨v,e⟩ := mem_filter.mp u
  obtain ⟨g,h⟩ := mem_filter.mp v
  have upper := (inside.mp (mem_filter.mp g).1).2
  have t := ShiftParity.countLimit (k:=3) (n:=p+2) (by omega)
    (close_cube (by omega) h)
  have j := cardFactors_pos_iff_one_lt.mpr (by omega : 1 < p+2)
  have k : cardFactors (p+2) ≠ 1 := fun z => bad (cardFactors_eq_one_iff_prime.mp z)
  obtain ⟨q,r,hq,hr,w,a,m⟩ := extract_pair (by omega : 2 ≤ p+2) (by omega)
  have cap := pair_cap (by omega) (by omega) a m h hc
  have v := cover hq hr (w.trans cap) cap (by rwa [m])
  rwa [m,Nat.add_sub_cancel] at v

theorem twins_pass (X : ℕ) : (band X).filter Twins ⊆ guards X := by
  intro p hp
  obtain ⟨ap,pr,pair⟩ := mem_filter.mp hp
  have h := pr.pos
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨ap,pr⟩,?_⟩,
    retains_prime (by omega) pair⟩
  rw [closeFactors,pair.minFac_eq]
  exact Nat.pow_le_pow_right (by omega) (by decide)

theorem sandwich {X b : ℕ} (hb : 0 < b) (hc : scaleOK X b) :
    T X ≤ (guards X).card ∧ (guards X).card ≤ T X + 2*b^3 := by
  have sub : guards X ⊆ (band X).filter Twins ∪ exceptional b := by
    intro p hp
    by_cases h : (p+2).Prime
    · have v := mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1
      exact mem_union_left _ (mem_filter.mpr ⟨v.1,v.2,h⟩)
    exact mem_union_right _ (mistake hc hp h)
  exact ⟨card_le_card (twins_pass X), (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left (exception_bound hb) _))⟩

theorem from_facts (winners : ℕ → Finset ℕ) (valid : ∀ X, winners X ⊆ guards X)
    (many : ∀ a : ℕ, ∃ X > a, ∃ b, 0 < b ∧ scaleOK X b ∧ 2*b^3 < (winners X).card) :
    PaperLib.Nat.TwinPrimeConjecture := by
  apply turn_iff.mpr
  intro a
  obtain ⟨X,g,b,hb,hc,h⟩ := many a
  have v := (card_le_card (valid X)).trans (sandwich hb hc).2
  exact ⟨X,g,(exact_sign X).mpr (by omega)⟩

#print axioms mistake
#print axioms twins_pass
#print axioms sandwich
#print axioms from_facts
end
end ShiftTest.Facts

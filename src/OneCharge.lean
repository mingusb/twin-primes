import TightPair
import TwoSided

/-! An error can spoil only one possible pair. For any surviving pair
above 3 the left entry is 2 modulo 3 and the right entry is 1 modulo 3. -/
namespace ShiftTransfer
open SieveKit SieveFusion Finset ShiftTest ShiftTest.Facts Fixed Classical
noncomputable section

def localErrors (X : ℕ) (s : Screen) :=
  (Ioc X (2*X+2)).filter fun n => s.keep n = true ∧ ¬n.Prime

theorem one_charge {X : ℕ} {s : Screen}
    (avoid : ∀ n, X < n → s.keep n = true → ¬3 ∣ n) :
    pairCount X s ≤ T X + (localErrors X s).card := by
  let render (n : ℕ) := if n%3 = 2 then n else n-2
  have sub : recorded X {0,2} (fun _ => s) ⊆
      (band X).filter Twins ∪ (localErrors X s).image render := by
    intro p hp
    obtain ⟨w,good⟩ := mem_filter.mp hp
    obtain ⟨lo,hi⟩ := mem_Ioc.mp w
    have g : s.keep p = true := by simpa using good 0 (by simp)
    have h : s.keep (p+2) = true := good 2 (by simp)
    have ap := avoid p lo g
    have bp := avoid (p+2) (by omega) h
    by_cases pp : p.Prime
    · by_cases qp : (p+2).Prime
      · exact mem_union_left _ (mem_filter.mpr ⟨w,pp,qp⟩)
      exact mem_union_right _ (mem_image.mpr ⟨p+2,mem_filter.mpr
        ⟨mem_Ioc.mpr (by omega),h,qp⟩,by unfold render; split <;> omega⟩)
    exact mem_union_right _ (mem_image.mpr ⟨p,mem_filter.mpr
      ⟨mem_Ioc.mpr (by omega),g,pp⟩,by unfold render; split <;> omega⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

theorem trial_avoid {d n b : ℕ} {bs : List ℕ} (hd : 1 < d) (hb : d ≤ b) (hn : d < n)
    (keep : (cheap b bs).keep n = true) : ¬d ∣ n := by
  have h := List.all_eq_true.mp (test.mp keep).1 d (List.mem_range.mpr (by omega))
  simpa [divisor,hd.ne',hn.ne] using h

theorem avoided {X b : ℕ} {bs : List ℕ} (hx : 3 ≤ X) (hb : 3 ≤ b) :
    pairCount X (cheap b bs) ≤ T X + (localErrors X (cheap b bs)).card :=
  one_charge fun _ hn => trial_avoid (by decide) hb (by omega)

theorem local_small {X b L : ℕ} (hx : 3 ≤ X) (big : 2*X+2 < (b+1)^3)
    (scale : (2^L)^2 ≤ X) : localErrors X (cheap b [2,3]) ⊆ slice L (2*X+2) := by
  intro n hn
  obtain ⟨w,ok,bad⟩ := mem_filter.mp hn
  obtain ⟨lo,hi⟩ := mem_Ioc.mp w
  have h := exceptions_subset X (exceptions big (mem_filter.mpr
    ⟨mem_Ioc.mpr ⟨hx.trans_lt lo,hi⟩,ok,bad⟩))
  obtain ⟨i,q,r,hq,lt,p,eq,dv⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨i,q,r,hq,lt,?_,p,eq,dv⟩
  by_contra! small
  have u := Nat.mul_le_mul (lt.trans small).le small.le
  rw [eq,← sq] at u
  exact lo.not_ge (u.trans scale)

theorem tight {X b L : ℕ} (hx : 128^6 ≤ 2*X+2) (big : 2*X+2 < (b+1)^3)
    (scale : (2^L)^2 ≤ X) :
    (L*(count X b - T X))^3 ≤ 14^3*(2*X+2)^2 := by
  have lo : 3 ≤ X := by omega
  have hb : 3 ≤ b := by
    by_contra! z
    have u := big.trans_le (Nat.pow_le_pow_left (by omega : b+1 ≤ 3) 3)
    omega
  have v := (avoided (bs:=[2,3]) lo hb).trans
    (Nat.add_le_add_left (card_le_card (local_small lo big scale)) _)
  have e : count X b - T X ≤ (slice L (2*X+2)).card := by unfold count; omega
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left L e) 3).trans (sliced_cube hx L)

theorem power_cutoff {X b : ℕ} (hx : 2^46 ≤ X) (big : 2*X+2 < (b+1)^3) :
    (count X b - T X)^3 < X^2 := by
  have v := tight (by omega) big (L:=23) (by omega)
  rw [mul_pow] at v
  apply Nat.lt_of_mul_lt_mul_left (a:=23^3)
  apply v.trans_lt
  have u := Nat.pow_le_pow_left (by omega : 20*(2*X+2) ≤ 41*X) 2
  rw [mul_pow,mul_pow] at u
  have p : 0 < X^2 := pow_pos (by omega) _
  linarith only [u,p]

theorem tight_gap {X b L : ℕ} (hx : 128^6 ≤ 2*X+2) (big : 2*X+2 < (b+1)^3)
    (scale : (2^L)^2 ≤ X) (many : 14^3*(2*X+2)^2 < (L*count X b)^3) :
    TwinClosure.Gap X := by
  apply (TwinClosure.gap_iff X).mpr
  by_contra! zero
  have h := tight hx big scale
  rw [Nat.eq_zero_of_le_zero zero, Nat.sub_zero] at h
  exact many.not_ge h

theorem sufficient (h : ∀ B : ℕ, ∃ X > B, ∃ b L : ℕ,
    2*X+2 < (b+1)^3 ∧ (2^L)^2 ≤ X ∧ 14^3*(2*X+2)^2 < (L*count X b)^3) :
    PaperLib.Nat.TwinPrimeConjecture := by
  apply TwinClosure.close
  intro B
  obtain ⟨X,lo,b,L,big,scale,many⟩ := h (B+128^6)
  exact ⟨X,by omega,tight_gap (by omega) big scale many⟩

#print axioms one_charge
#print axioms tight
#print axioms power_cutoff
#print axioms sufficient
end
end ShiftTransfer

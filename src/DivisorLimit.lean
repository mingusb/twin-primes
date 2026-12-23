import ResidueCount
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum

/-! A limitation of finite-search certificates, independent of the aggregate
sieve estimate. Only the q=3 column needs to be examined. -/
namespace DivisorLimit
open Finset ShiftTest ShiftTest.Facts.Sieve ResidueCount SieveKit
noncomputable section

/-- Price a menu by distinct least prime factors other than two and three.
Composite or repeated entries cannot evade the estimate. -/
def support (ds : List ℕ) : Finset ℕ :=
  ((ds.toFinset.filter (fun d => 2 ≤ d)).image Nat.minFac).filter (fun p => 5 ≤ p)

theorem support_small (ds : List ℕ) : (support ds).card ≤ ds.length :=
  (card_filter_le ..).trans (card_image_le.trans
    ((card_filter_le ..).trans (List.toFinset_card_le _)))

lemma large {ds : List ℕ} : ∀ p ∈ support ds, p.Prime ∧ 5 ≤ p := by
  intro p hp
  obtain ⟨h,ge⟩ := mem_filter.mp hp
  obtain ⟨d,hd,rfl⟩ := mem_image.mp h
  exact ⟨Nat.minFac_prime (by have := (mem_filter.mp hd).2; omega),ge⟩

lemma adm (ds : List ℕ) : admissible 3 (support ds) := by
  intro p hp
  obtain ⟨pr,h⟩ := large p hp
  exact ⟨pr,by omega,(Nat.coprime_primes Nat.prime_three pr).mpr (by omega)⟩

lemma step (ds : List ℕ) : Nat.Coprime 6 (modulus (support ds)) := by
  rw [show (6:ℕ) = 2*3 by rfl]
  exact Nat.Coprime.mul_left (odd_period (adm ds))
    (Nat.coprime_prod_right_iff.mpr (fun p hp => (adm ds p hp).2.2))

def tests (ds : List ℕ) := ds.map divisor

lemma passes {ds : List ℕ} {r : ℕ} (hr : 3 ≤ r)
    (res : r%6=1 ∨ r%6=5) (clear : free 3 (support ds) r) :
    (tests ds).all (fun t => t.keep (3*r-2)) ∧
    (tests ds).all (fun t => t.keep r) := by
  have avoid (d : ℕ) (hd : d ∈ ds) (ge : 2 ≤ d) :
      ¬ d ∣ r ∧ ¬ d ∣ 3*r-2 := by
    let p := d.minFac
    have pr : p.Prime := Nat.minFac_prime (by omega)
    have small : p ∣ d := Nat.minFac_dvd d
    suffices a : ¬ p ∣ r ∧ ¬ p ∣ 3*r-2 from
      ⟨fun e => a.1 (small.trans e),fun e => a.2 (small.trans e)⟩
    by_cases hi : 5 ≤ p
    · have mem : p ∈ support ds := mem_filter.mpr
        ⟨mem_image.mpr ⟨d,mem_filter.mpr ⟨List.mem_toFinset.mpr hd,ge⟩,rfl⟩,hi⟩
      obtain ⟨a,b⟩ := clear p mem
      refine ⟨fun e => a ((ZMod.natCast_eq_zero_iff ..).mpr (dvd_mul_of_dvd_right e 3)),?_⟩
      intro e
      have z : (↑(3*r-2) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr e
      apply b
      rw [← Nat.sub_add_cancel (by omega : 2 ≤ 3*r),Nat.cast_add,z,zero_add,Nat.cast_ofNat]
    · have t := pr.two_le
      have t' := pr.eq_two_or_odd
      have e : p = 2 ∨ p = 3 := by omega
      rcases e with e | e <;> rw [e] <;> omega
  constructor <;> apply List.all_eq_true.mpr <;> intro t ht <;>
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ht <;> simp only [divisor,decide_eq_true_eq]
  · by_cases h : 2 ≤ d
    · exact Or.inr (Or.inr (avoid d hd h).2)
    · rcases (show d=0 ∨ d=1 by omega) with e | e <;> simp [e]; omega
  · by_cases h : 2 ≤ d
    · exact Or.inr (Or.inr (avoid d hd h).1)
    · rcases (show d=0 ∨ d=1 by omega) with e | e <;> simp [e]; omega

/-- A very elementary bound for all primes in the same interval. -/
theorem prime_budget {X m : ℕ} (h : 2^m ≤ X) : m*(primes X).card ≤ 2*X := by
  have dvd : (∏ p ∈ primes X, p) ∣ (X+X).choose X := by
    refine Finset.prod_dvd_of_isRelPrime ?_ ?_
    · intro p hp q hq ne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
        (mem_filter.mp hp).2 (mem_filter.mp hq).2).mpr ne)
    · intro p hp
      obtain ⟨t,pr⟩ := mem_filter.mp hp
      obtain ⟨lo,hi⟩ := inside.mp t
      exact pr.dvd_choose_add lo lo (by omega)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_mul]
  calc
    _ = ∏ _ ∈ primes X, 2^m := (prod_const _).symm
    _ ≤ ∏ p ∈ primes X, p := prod_le_prod (fun p hp =>
      h.trans (inside.mp (mem_filter.mp hp).1).1.le)
    _ ≤ (X+X).choose X := Nat.le_of_dvd (Nat.choose_pos (by omega)) dvd
    _ ≤ 2^(2*X) := by rw [two_mul]; exact Nat.choose_le_two_pow ..


def slots (X : ℕ) := X/18-1
def first (X a : ℕ) := 6*(X/18+1)+a
def block (ds : List ℕ) (X a : ℕ) :=
  (kept 3 (support ds) (first X a) 6 (slots X)).image (fun i => first X a+6*i)

lemma block_bound (ds : List ℕ) (X a : ℕ) :
    (slots X:ℝ)*share (support ds) ≤
      ((block ds X a).card:ℝ) + 3^(support ds).card := by
  have eq : (block ds X a).card = (kept 3 (support ds) (first X a) 6 (slots X)).card :=
    card_image_of_injOn (by intro i _ j _ h; dsimp at h; omega)
  rw [eq]
  linarith only [(abs_le.mp (estimate (adm ds) (step ds) (first X a) (slots X))).1]

lemma block_data {X a r : ℕ} {ds : List ℕ} (ha : a=1 ∨ a=5) (mem : r ∈ block ds X a) :
    3 ≤ r ∧ r ≤ (2*X+2)/3 ∧ X+2 < 3*r ∧ r%6=a ∧ free 3 (support ds) r := by
  classical
  obtain ⟨i,hit,rfl⟩ := mem_image.mp mem
  obtain ⟨lo,ok⟩ := mem_filter.mp hit
  have hi := mem_range.mp lo
  unfold slots at hi
  exact ⟨by unfold first; omega,by unfold first; omega,by unfold first; omega,
    by unfold first; omega,ok⟩

abbrev screenCost (ds : List ℕ) := SieveExchange.counted (tests ds) (tests ds)

theorem third (ds : List ℕ) (X : ℕ) :
    2 * (slots X : ℝ) * share (support ds) ≤
      ((screenCost ds).amount X 3 : ℝ) + 2*3^(support ds).card := by
  classical
  let both := block ds X 1 ∪ block ds X 5
  have dis : Disjoint (block ds X 1) (block ds X 5) := by
    apply disjoint_left.mpr
    intro r l h
    have := (block_data (Or.inl rfl) l).2.2.2.1
    have := (block_data (Or.inr rfl) h).2.2.2.1
    omega
  have add : both.card = (block ds X 1).card + (block ds X 5).card :=
    card_union_of_disjoint dis
  have bound : both.card ≤ (screenCost ds).amount X 3 := by
    simp only [screenCost,SieveExchange.counted]
    apply card_le_card
    intro r hr
    have ex : ∃ a, (a=1 ∨ a=5) ∧ r ∈ block ds X a := by
      rcases mem_union.mp hr with l | h
      · exact ⟨1,Or.inl rfl,l⟩
      · exact ⟨5,Or.inr rfl,h⟩
    obtain ⟨a,ha,mem⟩ := ex
    obtain ⟨lo,hi,l,res,f⟩ := block_data ha mem
    obtain ⟨left,right⟩ := passes lo (by omega) f
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,hi⟩,l,left,Or.inr right⟩
  rw [add] at bound
  have real : ((block ds X 1).card:ℝ) + (block ds X 5).card ≤
      (screenCost ds).amount X 3 := by exact_mod_cast bound
  linarith only [real,block_bound ds X 1,block_bound ds X 5]

theorem count_lower (ds : List ℕ) (X : ℕ) :
    6*(slots X:ℝ) ≤ (2*((support ds).card:ℝ)+3) *
      ((screenCost ds).amount X 3 + 2*(3:ℝ)^(support ds).card) := by
  have d := mul_le_mul_of_nonneg_left (share_lower (s:=support ds) large)
    (show (0:ℝ) ≤ 2*slots X by positivity)
  have t := mul_le_mul_of_nonneg_left (third ds X)
    (show (0:ℝ) ≤ 2*(support ds).card + 3 by positivity)
  linarith only [t,d]

#print axioms count_lower


def exponent (k : ℕ) := 12*k+19

lemma absorbed (k : ℕ) :
    exponent k * (exponent k * 3^k + 36) ≤ 2^exponent k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have d : exponent (k+1) ≤ 2*exponent k := by unfold exponent; omega
    calc
      _ ≤ (2*exponent k) * ((2*exponent k) * 3^(k+1) + 36) :=
        Nat.mul_le_mul d (Nat.add_le_add_right (Nat.mul_le_mul_right _ d) _)
      _ ≤ 12 * (exponent k * (exponent k * 3^k + 36)) := by
        rw [pow_succ]; nlinarith
      _ ≤ 2^12 * 2^exponent k := Nat.mul_le_mul (by decide) ih
      _ = _ := by rw [← pow_add,show 12+exponent k = exponent (k+1) by unfold exponent; omega]

theorem necessary {X P u k : ℕ}
    (small : exponent k * P ≤ 2*X)
    (many : 6*slots X ≤ (2*k+3)*(u+2*3^k))
    (wins : u < P) : X < 2^exponent k := by
  by_contra! huge
  have err := (absorbed k).trans huge
  have upper : X ≤ (6*k+9)*u+(exponent k*3^k+36) := by
    have r : X ≤ 18 * slots X + 36 := by unfold slots; omega
    unfold exponent
    nlinarith only [many,r,Nat.zero_le (3^k)]
  have toobig : exponent k * X ≤ (6*k+9)*(exponent k*u)+X := by
    have w := Nat.mul_le_mul_left (exponent k) upper
    rw [Nat.mul_add,Nat.mul_left_comm (exponent k) (6*k+9)] at w
    exact w.trans (Nat.add_le_add_left err _)
  have strict := Nat.mul_lt_mul_of_pos_left ((Nat.mul_lt_mul_of_pos_left wins
    (by unfold exponent; omega : 0 < exponent k)).trans_le small)
    (by omega : 0 < 6*k+9)
  unfold exponent at toobig strict
  nlinarith only [strict,toobig]

open SieveExchange in
theorem third_obstruction {X y : ℕ} (ds : List ℕ)
    (huge : 2 ^ exponent (support ds).card ≤ X) :
    size X y ≤ (screenCost ds).amount X 3 := by
  have f : size X y ≤ (primes X).card := by
    classical
    rw [size_eq]
    exact (card_filter_le ..).trans (card_filter_le ..)
  have small := (Nat.mul_le_mul_left _ f).trans (prime_budget huge)
  by_contra! wins
  have many : 6*slots X ≤ (2*(support ds).card+3) *
      ((screenCost ds).amount X 3 + 2*3^(support ds).card) := by
    exact_mod_cast count_lower ds X
  exact huge.not_gt (necessary small many wins)

/- Any method that leaves this many possibilities at q=3 is blocked,
even if the estimates for every other factor are perfect. -/
open SieveExchange in
theorem blocked {X y : ℕ} (hx : 3 ≤ X) (hy : y ≤ 2) (ds : List ℕ)
    (huge : 2 ^ exponent (support ds).card ≤ X)
    (a : Cost) (retains : (screenCost ds).amount X 3 ≤ a.amount X 3) :
    (applyCost a hx y (by omega)).value = 0 := by
  have big : 9 ≤ 2*X+2 := by
    have pow : 2^4 ≤ X := (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 4 ≤ exponent (support ds).card by unfold exponent; omega)).trans huge
    omega
  have mem : 3 ∈ SieveExchange.factors X y :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide, Nat.le_sqrt.mpr big⟩,Nat.prime_three,by omega⟩
  have bound : a.amount X 3 ≤ SieveExchange.cost a X y :=
    single_le_sum (f:=a.amount X) (fun _ _ => Nat.zero_le _) mem
  exact Nat.sub_eq_zero_of_le ((third_obstruction ds huge).trans (retains.trans bound))

/- Divisors may be reselected from scratch at each X. -/
open SieveExchange in
theorem success_requires {X y : ℕ} (hx : 3 ≤ X) (hy : y ≤ 2)
    (ds : List ℕ) (win : 0 < (applyCost (screenCost ds) hx y (by omega)).value) :
    X < 2 ^ (12*(support ds).card + 19) :=
  lt_of_not_ge (fun big => win.ne' (blocked hx hy ds big _ le_rfl))

#print axioms blocked
#print axioms success_requires
end
end DivisorLimit

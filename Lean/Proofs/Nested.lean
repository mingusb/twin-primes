module
public import Strategy

@[expose] public section


/-!
Compare simultaneous estimates on nested populations of shifted primes.
Every cutoff u/v belongs to [1/4,1/3]. Only triples and far products can
drop out as the cutoff increases. All arithmetic decisions are integral.
-/
namespace Calculator.Nested
open ShiftTest Finset ArithmeticFunction
open Classical
noncomputable section

structure Cut where
  u : ℕ
  v : ℕ
  pos : 0 < u
  lo : v ≤ 4*u
  hi : 3*u ≤ v

def base : Cut := ⟨1,4,by decide,by decide,by decide⟩

def keep (c : Cut) (X p : ℕ) := (2*X+2)^c.u < (p+2).minFac^c.v
def rows (c : Cut) (X : ℕ) := (primes X).filter (keep c X)
def count (c : Cut) (X : ℕ) (i : ℕ) :=
  ((rows c X).filter fun p => cardFactors (p+2) = i).card
def pool (c : Cut) (X : ℕ) :=
  ((rows c X).filter fun p => cardFactors (p+2) ≠ 3).card
def close (c : Cut) (X : ℕ) :=
  ((rows c X).filter fun p => cardFactors (p+2) = 2 ∧ closeFactors (p+2)).card
def far (c : Cut) (X : ℕ) :=
  ((rows c X).filter fun p => cardFactors (p+2) = 2 ∧ ¬closeFactors (p+2)).card

def before (a b : Cut) := a.u*b.v ≤ b.u*a.v

theorem ordered {a b : Cut} (ab : before a b) (X p : ℕ) (ok : keep b X p) :
    keep a X p := by
  have av : 0 < a.v := by have := a.hi; have := a.pos; omega
  have bv : 0 < b.v := by have := b.hi; have := b.pos; omega
  unfold keep at *
  apply (Nat.pow_lt_pow_iff_left bv.ne').mp
  rw [←pow_mul,←pow_mul,mul_comm a.v]
  refine lt_of_le_of_lt (Nat.pow_le_pow_right (by omega : 0 < 2*X+2) ab) ?_
  rw [pow_mul,pow_mul]
  exact Nat.pow_lt_pow_left ok av.ne'

theorem antitone {a b : Cut} (ab : before a b) (X : ℕ) : rows b X ⊆ rows a X :=
  fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, ordered ab X p (mem_filter.mp hp).2⟩

theorem passed {c : Cut} {X p : ℕ} (hp : p ∈ rows c X) : passes X p := by
  have earlier : before base c := by simpa [before,base,mul_comm] using c.lo
  simpa [keep,base,passes] using ordered earlier X p (mem_filter.mp hp).2

theorem above {c : Cut} {X p : ℕ} (a : 2*X+2 < (p+2).minFac^3) : keep c X p := by
  have one := (Nat.minFac_prime (by omega : p+2 ≠ 1)).pos
  unfold keep
  have h := Nat.pow_lt_pow_left a c.pos.ne'
  rw [←pow_mul] at h
  exact h.trans_le (Nat.pow_le_pow_right one c.hi)

theorem keep_prime {X p : ℕ} (c : Cut) (inside : X < p) (a : (p+2).Prime) :
    keep c X p := by
  apply above
  rw [a.minFac_eq]
  exact (by nlinarith : 2*X+2 ≤ (p+2)^2).trans_lt (Nat.pow_lt_pow_right a.one_lt (by decide))

theorem keep_near {X p : ℕ} (c : Cut) (big : 5 ≤ X) (inside : X < p)
    (a : closeFactors (p+2)) : keep c X p := by
  apply above
  apply (Nat.pow_lt_pow_iff_left (by decide : (200:ℕ) ≠ 0)).mp
  calc
    (2*X+2)^200 ≤ (2*(p+2))^200 := Nat.pow_le_pow_left (by omega) _
    _ < (p+2)^97 * (p+2)^200 := by
      rw [mul_pow]
      exact Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le (by decide : (2:ℕ)^200 < 8^97)
        (Nat.pow_le_pow_left (by omega) _)) (by positivity)
    _ = ((p+2)^99)^3 := by rw [←pow_add,←pow_mul]
    _ ≤ ((p+2).minFac^200)^3 := Nat.pow_le_pow_left a 3
    _ = ((p+2).minFac^3)^200 := by rw [←pow_mul,←pow_mul]

theorem common {X : ℕ} (big : 5 ≤ X) (c : Cut) : close c X = nearCount X := by
  unfold close nearCount
  congr 1
  ext p
  simp only [rows,semiRows,mem_filter,atShift]
  constructor
  · rintro ⟨⟨v,k⟩,a,z⟩
    exact ⟨⟨v,passed (c:=c) (mem_filter.mpr ⟨v,k⟩),a⟩,z⟩
  · rintro ⟨⟨v,_,a⟩,z⟩
    exact ⟨⟨v,keep_near c big (inside.mp (mem_filter.mp v).1).1 z⟩,a,z⟩


theorem pool_mono {a b : Cut} (ab : before a b) (X : ℕ) :
    pool b X ≤ pool a X := by
  apply card_le_card
  intro p hp
  exact mem_filter.mpr ⟨antitone ab X (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩

theorem decompose (c : Cut) (X : ℕ) : pool c X + count c X 3 = (rows c X).card := by
  rw [add_comm]
  exact card_filter_add_card_filter_not (s:=rows c X) (fun p => cardFactors (p+2) = 3)

theorem one_eq (c : Cut) (X : ℕ) : count c X 1 = T X := by
  unfold count T
  congr 1
  ext p
  simp only [rows,primes,mem_filter,cardFactors_eq_one_iff_prime,Twins]
  exact ⟨fun ⟨⟨⟨a,b⟩,_⟩,d⟩ => ⟨a,b,d⟩,
    fun ⟨a,b,d⟩ => ⟨⟨⟨a,b⟩,keep_prime c (inside.mp a).1 d⟩,d⟩⟩

theorem choices {p X : ℕ} {c : Cut} (hp : p ∈ rows c X) :
    cardFactors (p+2) = 1 ∨ cardFactors (p+2) = 2 ∨ cardFactors (p+2) = 3 := by
  have hi := (inside.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
  have small := ShiftParity.countLimit (n:=p+2) (k:=4) (by omega)
      ((by omega : p+2 ≤ 2*X+2).trans_lt (passed hp))
  have pos := cardFactors_pos_iff_one_lt.mpr (by omega : 1 < p+2)
  omega

theorem split_pool {X : ℕ} (big : 5 ≤ X) (c : Cut) :
    T X + nearCount X + far c X = pool c X := by
  rw [← common big c,← one_eq c]
  have point (p : ℕ) (hp : p ∈ rows c X) :
      (if cardFactors (p+2) = 1 then 1 else 0) +
      (if cardFactors (p+2) = 2 ∧ closeFactors (p+2) then 1 else 0) +
      (if cardFactors (p+2) = 2 ∧ ¬closeFactors (p+2) then 1 else 0) =
      (if cardFactors (p+2) ≠ 3 then (1:ℕ) else 0) := by
    rcases choices hp with h|h|h <;> by_cases y : closeFactors (p+2) <;> simp [h,y]
  have s := sum_congr (s₁:=rows c X) rfl point
  simp only [sum_add_distrib,sum_boole,Nat.cast_id] at s
  exact s










#print axioms common
end
end Calculator.Nested

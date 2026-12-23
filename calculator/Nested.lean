import Strategy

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
def marked : Cut := ⟨4,15,by decide,by decide,by decide⟩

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
def moment (c : Cut) (X : ℕ) (r : ℝ) :=
  ∑ p ∈ rows c X, (-r)^cardFactors (p+2)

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

theorem triple_mono {a b : Cut} (ab : before a b) (X : ℕ) :
    count b X 3 ≤ count a X 3 := by
  apply card_le_card
  intro p hp
  exact mem_filter.mpr ⟨antitone ab X (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩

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

/-- With a common scale, the same pair population receives all the signed tests. -/
theorem identity (X : ℕ) (c : Cut) (r : ℝ) : moment c X r =
    r^2*pool c X - r^3*count c X 3 - r*(1+r)*T X := by
  rw [← one_eq c]
  have point (p : ℕ) (hp : p ∈ rows c X) :
      (-r)^cardFactors (p+2) =
      r^2*(if cardFactors (p+2) ≠ 3 then (1:ℝ) else 0) -
      r^3*(if cardFactors (p+2) = 3 then (1:ℝ) else 0) -
      r*(1+r)*(if cardFactors (p+2) = 1 then (1:ℝ) else 0) := by
    rcases choices hp with h|h|h <;> norm_num [h] <;> ring
  rw [moment,sum_congr rfl point,sum_sub_distrib,sum_sub_distrib,←mul_sum,
    ←mul_sum,←mul_sum,←sum_filter,←sum_filter,←sum_filter]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem far_transfer {a b : Cut} (ab : before a b) {X : ℕ} (big : 5 ≤ X)
    {P n f : ℝ} (floor : P ≤ pool b X) (cap : (nearCount X:ℝ) ≤ n)
    (share : (far a X:ℝ) ≤ f*pool a X) (one : f ≤ 1) :
    (1-f)*P - n ≤ T X := by
  have cross := mul_le_mul_of_nonneg_left
    (floor.trans (Nat.cast_le.mpr (pool_mono ab X))) (sub_nonneg.mpr one)
  have eq : (T X:ℝ)+nearCount X+far a X = pool a X := by exact_mod_cast split_pool big a
  linarith only [cross,eq,cap,share]

theorem parity_transfer {a b : Cut} (ab : before a b) {X : ℕ}
    {P d s : ℝ} (floor : P ≤ pool b X) (cap : (count a X 3:ℝ) ≤ d)
    (sig : moment a X 1 ≤ s*(rows a X).card) (lo : -1 ≤ s) (hi : s ≤ 1) :
    ((1-s)*P-(1+s)*d)/2 ≤ T X := by
  have cross := mul_le_mul_of_nonneg_left
    (floor.trans (Nat.cast_le.mpr (pool_mono ab X))) (sub_nonneg.mpr hi)
  rw [identity,← decompose,Nat.cast_add] at sig
  have usecap := mul_le_mul_of_nonneg_left cap (by linarith : 0 ≤ 1+s)
  linarith only [cross,sig,usecap]

theorem supply {c : Cut} {X : ℕ} {h d M : ℝ} (mass : h*M ≤ (rows c X).card)
    (triples : (count c X 3:ℝ) ≤ d*M) : (h-d)*M ≤ pool c X := by
  rw [← decompose,Nat.cast_add] at mass
  linarith

theorem moment_transfer {a b : Cut} (ab : before a b) {X : ℕ}
    {P d w r : ℝ} (floor : P ≤ pool b X) (cap : (count a X 3:ℝ) ≤ d)
    (score : moment a X r ≤ w) (pos : 0 < r) :
    (r^2*P-r^3*d-w)/(r*(1+r)) ≤ T X := by
  apply (div_le_iff₀ (by positivity : 0 < r*(1+r))).mpr
  have cross := mul_le_mul_of_nonneg_left
    (floor.trans (Nat.cast_le.mpr (pool_mono ab X))) (sq_nonneg r)
  have usecap := mul_le_mul_of_nonneg_left cap (pow_nonneg pos.le 3)
  rw [identity] at score
  linarith only [cross,score,usecap]

theorem nested_example {X : ℕ} {M : ℝ} (big : 5 ≤ X)
    (mass : 0.7079*M ≤ (rows marked X).card)
    (triples : (count marked X 3:ℝ) ≤ 0.309*M)
    (cap : (nearCount X:ℝ) ≤ 0.08001*M)
    (share : (far base X:ℝ) ≤ 0.79*pool base X) :
    0.003759*M ≤ T X := by
  have ab : before base marked := by norm_num [before,base,marked]
  have h := far_transfer ab big (supply mass triples) cap share (by norm_num)
  linarith only [h]

/-- The refined triangle model is an explicit pair of assumptions.
No result about the distribution of primes is inferred from quadrature. -/
theorem refined_example {X : ℕ} {M : ℝ} (big : 5 ≤ X)
    (mass : 0.707911174*M ≤ (rows marked X).card)
    (triples : (count marked X 3:ℝ) ≤ 0.307181752*M)
    (cap : (nearCount X:ℝ) ≤ 0.08001*M)
    (share : (far base X:ℝ) ≤ 0.8*pool base X) :
    0.0001358844*M ≤ T X := by
  have ab : before base marked := by norm_num [before,base,marked]
  have h := far_transfer ab big (supply mass triples) cap share (by norm_num)
  linarith only [h]

theorem parity_example {X : ℕ} {M : ℝ}
    (mass : 0.7079*M ≤ (rows marked X).card)
    (triples : (count marked X 3:ℝ) ≤ 0.309*M)
    (sig : moment marked X 1 ≤ 0.125*(rows marked X).card) :
    0.00070625*M ≤ T X := by
  have ab : before marked marked := le_rfl
  have h := parity_transfer ab (supply mass triples) triples sig (by norm_num) (by norm_num)
  linarith only [h]

theorem sufficient (blocks : ∀ k : ℕ, ∃ X ≥ k, 5 ≤ X ∧ ∃ M : ℝ, 0 < M ∧
    0.7079*M ≤ (rows marked X).card ∧ (count marked X 3:ℝ) ≤ 0.309*M ∧
    (((nearCount X:ℝ) ≤ 0.08001*M ∧ (far base X:ℝ) ≤ 0.79*pool base X) ∨
    moment marked X 1 ≤ 0.125*(rows marked X).card)) :
    PaperLib.Nat.TwinPrimeConjecture := by
  apply TwinSpecification.unbounded.mpr
  intro k
  obtain ⟨X,hX,big,M,mp,mass,triples,condition⟩ := blocks k
  have a : (0:ℝ) < T X := by
    rcases condition with ⟨cap,share⟩ | sig
    · exact lt_of_lt_of_le (by positivity) (nested_example big mass triples cap share)
    · exact lt_of_lt_of_le (by positivity) (parity_example mass triples sig)
  rw [← Nat.cast_zero (R:=ℝ), Nat.cast_lt, T, card_pos] at a
  obtain ⟨p,hp⟩ := a
  obtain ⟨mem,t⟩ := mem_filter.mp hp
  exact ⟨p,hX.trans_lt (inside.mp mem).1,t⟩

#print axioms refined_example
#print axioms common
#print axioms identity
#print axioms moment_transfer
#print axioms sufficient
end
end Calculator.Nested

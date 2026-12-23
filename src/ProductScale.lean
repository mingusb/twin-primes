import ProductGrowth

/-! Integer parameter selection. Put l = floor(log₂ X), m = floor(log₂ l).
No numerical evaluation of the double exponential threshold is needed. -/
namespace ShiftTest.Facts.Products
noncomputable section

def degree (s : ℕ) := 4*s+4
def depth (s : ℕ) := 2*s+1
def cutoff (s : ℕ) := 2^(2^(2*degree s))
def table (s X : ℕ) := primeList ((Nat.log 2 X)^(degree s))

private theorem fourth_le {m : ℕ} (hm : 16 ≤ m) : m^4 ≤ 2^m := by
  induction m,hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ]
    apply le_trans _ (Nat.mul_le_mul_right 2 ih)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    have h : (16+k+1)^4 + (4*k^3 + 6*k^2 + 4*k + 1) ≤ (16+k)^4 * 2 := by
      nlinarith only [Nat.zero_le (k^4),Nat.zero_le (k^3),Nat.zero_le (k^2),Nat.zero_le k]
    exact (Nat.le_add_right _ _).trans h

structure Scale (s X : ℕ) where
  m : ℕ
  t : ℕ
  K : ℕ
  mlo : 16 ≤ m
  tlo : depth s + degree s*s ≤ t
  thi : t ≤ 2^m
  bases : 2^m ≤ Nat.log 2 X
  supply : 4*(degree s*m) ≤ 2^m
  lo : 2^(2*degree s*m*t) ≤ X
  hi : X < 2^(2*degree s*m*(t+1))
  cover : X < 2^K
  overhead : 4*K ≤ 2^(2*m)

theorem scale_exists {s X : ℕ} (hs : 0 < s) (hX : cutoff s ≤ X) :
    Nonempty (Scale s X) := by
  let l := Nat.log 2 X
  let m := Nat.log 2 l
  let a := degree s
  let t := l/(2*a*m)
  have two : 1 < 2 := by decide
  have xp : 0 < X := lt_of_lt_of_le (by unfold cutoff; positivity) hX
  have ll : 2^(2*a) ≤ l := (Nat.le_log_iff_pow_le two xp.ne').mpr hX
  have lp : 0 < l := lt_of_lt_of_le (by positivity) ll
  have ml : 2*a ≤ m := (Nat.le_log_iff_pow_le two lp.ne').mpr ll
  have al : 8 ≤ a := by unfold a degree; omega
  have ml' : 16 ≤ m := by omega
  have blo : 2^m ≤ l := Nat.pow_log_le_self _ lp.ne'
  have bhi : l+1 ≤ 2^(m+1) := Nat.lt_pow_succ_log_self two l
  have dp : 2 ≤ 2*a*m :=
    le_trans (show 2 ≤ 2*a by omega) (Nat.le_mul_of_pos_right _ (by omega))
  have base : (depth s + a*s)*(2*a*m) ≤ 2^m := by
    have u : depth s + a*s ≤ a^2 := by unfold a degree depth; nlinarith
    calc
      _ ≤ m^2*(m*m) := Nat.mul_le_mul
        (u.trans (Nat.pow_le_pow_left (by omega) _)) (Nat.mul_le_mul_right _ ml)
      _ = m^4 := by ring
      _ ≤ _ := fourth_le ml'
  have lo : depth s + a*s ≤ t := (Nat.le_div_iff_mul_le (by omega)).mpr (base.trans blo)
  have hi : t ≤ 2^m := by
    have v := Nat.div_mul_le_self l (2*a*m)
    change t*(2*a*m) ≤ l at v
    rw [pow_succ] at bhi
    have w := Nat.mul_le_mul_left t dp
    omega
  have b : 4*(a*m) ≤ 2^m := by
    have u : 2 ≤ depth s + a*s := by unfold depth; omega
    rw [show 4*(a*m) = 2*(2*a*m) by ring]
    exact (Nat.mul_le_mul_right _ u).trans base
  have left : 2*a*m*t ≤ l := Nat.mul_div_le _ _
  have right : l < 2*a*m*(t+1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self t)
  have cover : X < 2^(l+1) := Nat.lt_pow_succ_log_self two X
  refine ⟨⟨m,t,l+1,ml',lo,hi,blo,b,?_,?_,cover,?_⟩⟩
  · exact (Nat.le_log_iff_pow_le two xp.ne').mp left
  · exact cover.trans_le (Nat.pow_le_pow_right (by decide) right)
  calc
    _ ≤ 4*2^(m+1) := Nat.mul_le_mul_left _ bhi
    _ = 2^(2+(m+1)) := (pow_add 2 2 (m+1)).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

variable {s X : ℕ}

def Scale.exponent (z : Scale s X) := (degree s-2)*z.m*z.t

theorem Scale.growth (z : Scale s X) :
    2^z.exponent ≤ (words (table s X) X.sqrt).card := by
  apply (many_words (show 2 ≤ degree s by unfold degree; omega)
    (by have := z.mlo; omega : 0 < z.m) z.supply z.thi z.lo).trans
  apply Finset.card_le_card
  apply words_mono le_rfl
  simp only [primeList,table,Finset.toList_toFinset]
  intro p hp
  obtain ⟨u,pr⟩ := Finset.mem_filter.mp hp
  have e : 2^(degree s*z.m) ≤ (Nat.log 2 X)^(degree s) := by
    rw [mul_comm,pow_mul]
    exact Nat.pow_le_pow_left z.bases _
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    ((Finset.mem_range.mp u).trans_le (Nat.succ_le_succ e)),pr⟩

#print axioms scale_exists
#print axioms Scale.growth
end
end ShiftTest.Facts.Products

import Surface

/-! Apply all the inequalities to the actual counts in a common interval.
The input estimates must be supplied at arbitrarily large lower endpoints. -/
namespace Calculator.Surface
open ShiftTest Finset Classical
open Calculator.Nested (Cut count pool rows far moment before split_pool decompose
  pool_mono triple_mono)

def measures (u : Input ℝ) (c : Cut) (x : ℕ) (M : ℝ) : Prop :=
  u.h*M ≤ (rows c x).card ∧ (count c x 3 : ℝ) ≤ u.d*M ∧
  (far c x : ℝ) ≤ u.f*pool c x ∧ moment c x 1 ≤ u.s*(rows c x).card ∧
  (∀ w, u.w = some w → 27*moment c x (1/3) ≤ w*M)

variable {x : ℕ} {M n : ℝ} {a b : Input ℝ} {u v : Cut}

theorem measured_row (big : 5 ≤ x) (mp : 0 < M) (g : measures a u x M) :
    row a ((T x:ℝ)/M) (nearCount x/M) (pool u x/M) (count u x 3/M) := by
  have part : (T x:ℝ)+nearCount x+far u x = pool u x := by exact_mod_cast split_pool big u
  have total : (pool u x:ℝ)+count u x 3 = (rows u x).card := by exact_mod_cast decompose u x
  obtain ⟨h,d,f,s,w⟩ := g
  refine ⟨by positivity,(div_le_iff₀ mp).mpr d,?_,?_,?_,?_,?_⟩
  · rw [←add_div,le_div_iff₀ mp,total]
    exact h
  · rw [←add_div]
    exact div_le_div_of_nonneg_right (by linarith only [part,Nat.cast_nonneg (α:=ℝ) (far u x)]) mp.le
  · rw [←add_div,←sub_div,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [part,f]) mp.le
  · rw [Nested.identity,←total] at s
    rw [←sub_div,←mul_div_assoc,←sub_div,←add_div,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [s]) mp.le
  · intro z hz
    have y := w z hz
    rw [Nested.identity] at y
    rw [←mul_div_assoc,←sub_div,←mul_div_assoc,←sub_div,div_le_iff₀ mp]
    linarith only [y]

theorem applies (big : 5 ≤ x) (mp : 0 < M) (uv : before u v)
    (ha : domain a) (hb : domain b) (A : measures a u x M) (B : measures b v x M)
    (close : (nearCount x:ℝ) ≤ n*M) :
    ∀ z ∈ forms a b n, z*M ≤ T x := by
  have h : table a b n (T x/M) :=
    ⟨nearCount x/M,pool u x/M,pool v x/M,count u x 3/M,count v x 3/M,
      by positivity,(div_le_iff₀ mp).mpr close,
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (pool_mono uv x)) mp.le,
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (triple_mono uv x)) mp.le,
      measured_row big mp A,measured_row big mp B⟩
  have hn : 0 ≤ n := nonneg_of_mul_nonneg_left
    ((Nat.cast_nonneg _).trans close) mp
  intro z hz
  exact (le_div_iff₀ mp).mp ((complete ha hb hn (by positivity)).mp h z hz)

theorem solve (blocks : ∀ k : ℕ, ∃ x ≥ k, 5 ≤ x ∧
    ∃ (M n : ℝ) (u v : Cut) (a b : Input ℝ), 0 < M ∧ before u v ∧
      domain a ∧ domain b ∧ measures a u x M ∧ measures b v x M ∧
      (nearCount x:ℝ) ≤ n*M ∧ (∃ z ∈ forms a b n, 0 < z)) :
    PaperLib.Nat.TwinPrimeConjecture := by
  apply TwinSpecification.unbounded.mpr
  intro k
  obtain ⟨x,xk,big,M,n,u,v,a,b,mp,uv,ha,hb,A,B,close,z,hz,pos⟩ := blocks k
  have yes := lt_of_lt_of_le (mul_pos pos mp) (applies big mp uv ha hb A B close z hz)
  rw [← Nat.cast_zero (R:=ℝ), Nat.cast_lt, T, card_pos] at yes
  obtain ⟨p,hp⟩ := yes
  obtain ⟨mem,t⟩ := mem_filter.mp hp
  exact ⟨p,xk.trans_lt (inside.mp mem).1,t⟩

#print axioms applies
#print axioms solve
end Calculator.Surface

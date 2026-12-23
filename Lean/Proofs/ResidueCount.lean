module
public import SieveComposition

@[expose] public section


/-! A two-sided elementary sieve on an arbitrary progression.
All moduli are odd primes coprime to the multiplier and step. -/
namespace ResidueCount
open Finset ShiftTest.Facts.Sieve
noncomputable section

def strike (p : ℕ) (x : ZMod p) : ℝ := if x = 0 ∨ x = 2 then 1 else 0

def joint (q : ℕ) (s : Finset ℕ) (r : ℕ) : ℝ :=
  ∏ p ∈ s, strike p (↑(q*r))

def free (q : ℕ) (s : Finset ℕ) (r : ℕ) : Prop :=
  ∀ p ∈ s, (↑(q*r) : ZMod p) ≠ 0 ∧ (↑(q*r) : ZMod p) ≠ 2

def share (s : Finset ℕ) : ℝ := ∏ p ∈ s, (1 - 2 / (p:ℝ))

lemma joint_period (q : ℕ) (s : Finset ℕ) (r : ℕ) :
    joint q s (modulus s+r) = joint q s r := by
  apply prod_congr rfl
  intro p hp
  have z : (↑(modulus s) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff ..).mpr (dvd_prod_of_mem (fun i => i) hp)
  rw [Nat.cast_mul,Nat.cast_add,z,zero_add,Nat.cast_mul]

lemma joint_full {q : ℕ} {s : Finset ℕ} (a : admissible q s) :
    ∑ r ∈ range (modulus s), joint q s r = (2:ℝ)^s.card := by
  rw [show (∑ r ∈ range (modulus s), joint q s r) =
    ∏ p ∈ s, localSum p (strike p) from residue_sum a strike]
  rw [← prod_const]
  apply prod_congr rfl
  intro p hp
  let : NeZero p := ⟨(a p hp).1.ne_zero⟩
  rw [to_field]
  simp only [strike, sum_two (a p hp).2.1, mul_one, mul_zero, add_zero]

lemma ends (f : ℕ → ℝ) {P : ℕ} (hp : 0 < P) (nonneg : ∀ i, 0 ≤ f i)
    (per : ∀ i, f (P+i) = f i) {v : ℝ} (hv : 0 ≤ v)
    (period : ∑ i ∈ range P, f i = P * v) (L : ℕ) :
    |(∑ i ∈ range L, f i) - L*v| ≤ P*v := by
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    by_cases h : L < P
    · have a := (sum_le_sum_of_subset_of_nonneg (f:=f) (range_mono h.le)
        (fun i _ _ => nonneg i)).trans period.le
      have b : 0 ≤ ∑ i ∈ range L, f i := sum_nonneg (fun i _ => nonneg i)
      have c : (L:ℝ)*v ≤ P*v :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h.le) hv
      exact abs_le.mpr ⟨by linarith,by linarith [show 0 ≤ (L:ℝ)*v by positivity]⟩
    have eq : P+(L-P) = L := by omega
    have t := ih (L-P) (by omega)
    conv_lhs => rw [← eq, sum_range_add, period]
    simp only [per,Nat.cast_add,add_mul,add_sub_add_left_eq_sub]
    exact t

lemma joint_error {q d : ℕ} {s : Finset ℕ} (a : admissible q s)
    (hc : d.Coprime (modulus s)) (b L : ℕ) :
    |(∑ i ∈ range L, joint q s (b+d*i)) - L * (∏ p ∈ s, 2 / (p:ℝ))| ≤ 2^s.card := by
  let P := modulus s
  let v : ℝ := ∏ p ∈ s, 2 / (p:ℝ)
  have hp : 0 < P := modulus_pos a
  have eq : (P:ℝ)*v = 2^s.card := by
    rw [show v = _ from prod_div_distrib (s:=s) (fun _ => (2:ℝ)) (fun p => (p:ℝ)),
      prod_const, show (∏ p ∈ s, (p:ℝ)) = (P:ℝ) from (Nat.cast_prod ..).symm,
      mul_div_cancel₀ _ (by positivity)]
  let f := fun i => joint q s (b+d*i)
  have full : ∑ i ∈ range P, f i = P*v :=
    (full_progression hp hc _ (joint_period q s) b).trans ((joint_full a).trans eq.symm)
  have per (i : ℕ) : f (P+i) = f i := by
    dsimp only [f]
    rw [show b+d*(P+i) = P*d+(b+d*i) by ring,
      mod_period (joint_period q s),Nat.mul_add_mod,← mod_period (joint_period q s)]
  have pos (i : ℕ) : 0 ≤ f i := prod_nonneg (by
    intro p _
    unfold strike
    split <;> norm_num)
  exact (ends f hp pos per (show 0 ≤ v from prod_nonneg (fun _ _ => by positivity))
    full L).trans eq.le


open Classical in
def kept (q : ℕ) (s : Finset ℕ) (b d L : ℕ) :=
  (range L).filter (fun i => free q s (b+d*i))

lemma expand (q : ℕ) (s : Finset ℕ) (b d L : ℕ) :
    ((kept q s b d L).card : ℝ) =
      ∑ t ∈ s.powerset, (-1:ℝ)^t.card * ∑ i ∈ range L, joint q t (b+d*i) := by
  classical
  have indicator (r : ℕ) :
      (if free q s r then (1:ℝ) else 0) =
        ∏ p ∈ s, (1 - strike p (↑(q*r))) := by
    split
    · rename_i h
      exact (prod_eq_one (fun p hp => by
        rw [strike,ite_eq_right (not_or.mpr (h p hp)),sub_zero])).symm
    · rename_i h
      unfold free at h
      push Not at h
      obtain ⟨p,hp,e⟩ := h
      refine (prod_eq_zero hp ?_).symm
      by_cases z : (↑(q*r) : ZMod p) = 0
      · simp [strike,z]
      · simp [strike,e z]
  rw [kept,← sum_boole]
  simp only [indicator,prod_sub,prod_const_one,mul_one]
  rw [sum_comm]
  simp only [joint,mul_sum]

theorem estimate {q d : ℕ} {s : Finset ℕ} (a : admissible q s)
    (hc : d.Coprime (modulus s)) (b L : ℕ) :
    |((kept q s b d L).card:ℝ) - L * share s| ≤ 3^s.card := by
  have eq : (3:ℝ)^s.card = ∑ t ∈ s.powerset, (2:ℝ)^t.card := by
    simpa only [prod_const,show (1:ℝ)+2=3 by norm_num] using
      (prod_one_add (f:=fun _ : ℕ => (2:ℝ)) s)
  rw [expand,share,prod_sub,mul_sum,← sum_sub_distrib,eq]
  apply (abs_sum_le_sum_abs ..).trans
  refine sum_le_sum (fun t ht => ?_)
  have sub := mem_powerset.mp ht
  have ad : admissible q t := fun p hp => a p (sub hp)
  have cop : d.Coprime (modulus t) := Nat.coprime_prod_right_iff.mpr
    (fun p hp => Nat.coprime_prod_right_iff.mp hc p (sub hp))
  rw [prod_const_one,mul_one,mul_left_comm (L:ℝ),← mul_sub,abs_mul,abs_pow]
  simpa using joint_error ad cop b L

lemma size_before {s : Finset ℕ} {l : ℕ}
    (h : ∀ p ∈ s, p.Prime ∧ 5 ≤ p) (top : ∀ p ∈ s, p < l)
    (hl : l.Prime) (lim : 5 ≤ l) : 2*s.card + 5 ≤ l := by
  let f := fun p : ℕ => (p-5)/2
  have odd (p : ℕ) (hp : p ∈ s) := (h p hp).1.eq_two_or_odd.resolve_left
    (by have := (h p hp).2; omega)
  have card : s.card ≤ (range ((l-5)/2)).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro p hp
      have := (h p hp).2
      have := odd p hp
      have := top p hp
      have := hl.eq_two_or_odd.resolve_left (by omega)
      simp only [SetLike.mem_coe,mem_range,f]
      omega
    · intro p hp r hr eq
      have := (h p hp).2
      have := (h r hr).2
      have := odd p hp
      have := odd r hr
      unfold f at eq
      omega
  rw [card_range] at card
  omega

/-- The odd primes starting at five are separated by at least two. -/
theorem share_lower {s : Finset ℕ} (h : ∀ p ∈ s, p.Prime ∧ 5 ≤ p) :
    3 ≤ (2*(s.card:ℝ)+3)*share s := by
  induction s using Finset.induction_on_max with
  | empty => simp [share]
  | insert l s top ih =>
    obtain ⟨hl,lim⟩ := h l (mem_insert_self ..)
    have sub : ∀ p ∈ s, p.Prime ∧ 5 ≤ p := fun p hp => h p (mem_insert_of_mem hp)
    have ge : 2*(s.card:ℝ)+5 ≤ l := by exact_mod_cast size_before sub top hl lim
    have pos : 0 < (l:ℝ) := by exact_mod_cast hl.pos
    have nn : 0 ≤ share s := prod_nonneg (fun p hp => by
      have m : (5:ℝ) ≤ p := by exact_mod_cast (sub p hp).2
      rw [sub_nonneg,div_le_iff₀ (by linarith : 0 < (p:ℝ))]
      linarith)
    have ne : l ∉ s := fun e => (top l e).false
    have bound : 2*(s.card:ℝ)+3 ≤ (2*((s.card:ℝ)+1)+3)*(1-2/(l:ℝ)) := by
      field_simp
      linarith
    rw [card_insert_of_notMem ne,Nat.cast_add,Nat.cast_one,share,prod_insert ne,← mul_assoc]
    exact (ih sub).trans (mul_le_mul_of_nonneg_right bound nn)

#print axioms estimate
#print axioms share_lower
end
end ResidueCount

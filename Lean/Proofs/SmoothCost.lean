module
public import PrimeTickets
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

@[expose] public section


/-! An elementary upper bound for numbers with no prime power
divisor exceeding Y. Charge log n to all its prime power divisors d.
Removing such a d preserves the hypothesis and costs at most log Y.
The same divisor identity, averaged up to 256 Y, prices a single step. -/
namespace SingleBase.PowerTail
open Finset ArithmeticFunction Real Classical
noncomputable section

def small (Y n : ℕ) := ∀ d : ℕ, d ∣ n → IsPrimePow d → d ≤ Y

def tail (Y k N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (fun n => Y^k < n ∧ small Y n)

theorem terms {n : ℕ} (pn : 0 < n) (Y : ℕ) :
    (∑ d ∈ Icc 1 Y, if d ∣ n then vonMangoldt d else 0) ≤ Real.log n := by
  rw [← sum_filter,← vonMangoldt_sum]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
  exact fun _ h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2,pn.ne'⟩

theorem exact_terms {n Y : ℕ} (pn : 0 < n) (h : small Y n) :
    (∑ d ∈ Icc 1 Y, if d ∣ n then vonMangoldt d else 0) = Real.log n := by
  rw [← sum_filter,← vonMangoldt_sum]
  apply sum_subset (fun _ q => Nat.mem_divisors.mpr ⟨(mem_filter.mp q).2,pn.ne'⟩)
  intro d hd outside
  have div := (Nat.mem_divisors.mp hd).1
  exact vonMangoldt_eq_zero_iff.mpr fun pp => outside (mem_filter.mpr
    ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos div pn,h d div pp⟩,div⟩)

theorem swap_terms (S : Finset ℕ) (Y : ℕ) :
    (∑ n ∈ S, ∑ d ∈ Icc 1 Y, if d ∣ n then vonMangoldt d else 0) =
      ∑ d ∈ Icc 1 Y, vonMangoldt d * ((S.filter fun n => d ∣ n).card:ℝ) := by
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

theorem average (M Y : ℕ) :
    (∑ d ∈ Icc 1 Y, vonMangoldt d * (((Icc 1 M).filter fun n => d ∣ n).card:ℝ)) ≤
      (M:ℝ)*Real.log M := by
  rw [← swap_terms]
  calc
    _ ≤ ∑ _ ∈ Icc 1 M, Real.log M := by
      apply sum_le_sum
      intro n hn
      obtain ⟨l,r⟩ := mem_Icc.mp hn
      exact (terms l Y).trans (log_le_log (by exact_mod_cast (show 0 < n from l)) (by exact_mod_cast r))
    _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]

theorem lower_count {Y d : ℕ} (hd : d ∈ Icc 1 Y) :
    255*(Y:ℝ)/d ≤ (((Icc 1 (256*Y)).filter fun n => d ∣ n).card:ℝ) := by
  obtain ⟨p,l⟩ := mem_Icc.mp hd
  have sub : (Icc 1 (256*Y/d)).card ≤ ((Icc 1 (256*Y)).filter fun n => d ∣ n).card := by
    apply card_le_card_of_injOn (fun i => i*d)
    · intro i hi
      obtain ⟨a,b⟩ := mem_Icc.mp hi
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos a p,
        (Nat.le_div_iff_mul_le p).mp b⟩,dvd_mul_left _ _⟩
    intro i _ j _ eq
    exact Nat.eq_of_mul_eq_mul_right p eq
  rw [Nat.card_Icc,Nat.add_sub_cancel] at sub
  apply le_trans _ (Nat.cast_le.mpr sub)
  apply (div_le_iff₀ (by exact_mod_cast p)).mpr
  exact_mod_cast (show 255*Y ≤ 256*Y/d*d by
    have := Nat.lt_div_mul_add (a:=256*Y) p
    omega)

theorem harmonic {Y : ℕ} (py : 0 < Y) :
    255 * (∑ d ∈ Icc 1 Y, vonMangoldt d / d) ≤ 256*Real.log ↑(256*Y:ℕ) := by
  have p : 0 < (Y:ℝ) := by exact_mod_cast py
  apply le_of_mul_le_mul_left _ p
  rw [← mul_assoc,mul_sum]
  calc
    _ ≤ ∑ d ∈ Icc 1 Y, vonMangoldt d * (((Icc 1 (256*Y)).filter fun n => d ∣ n).card:ℝ) := by
      apply sum_le_sum
      intro d hd
      rw [show (Y:ℝ)*255*(vonMangoldt d/d) = vonMangoldt d*(255*(Y:ℝ)/d) by ring]
      exact mul_le_mul_of_nonneg_left (lower_count hd) vonMangoldt_nonneg
    _ ≤ _ := (average (256*Y) Y).trans_eq (by push_cast; ring)

theorem peel {Y k N d : ℕ} (hd : d ∈ Icc 1 Y) :
    ((tail Y (k+1) N).filter fun n => d ∣ n).card ≤ (tail Y k (N/d)).card := by
  obtain ⟨dp,ds⟩ := mem_Icc.mp hd
  apply card_le_card_of_injOn (fun n => n/d)
  · intro n hn
    obtain ⟨u,div⟩ := mem_filter.mp hn
    obtain ⟨m,hi,s⟩ := mem_filter.mp u
    obtain ⟨l,r⟩ := mem_Icc.mp m
    have eq := Nat.div_mul_cancel div
    have dv := Nat.div_dvd_of_dvd div
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd l div) dp,
      Nat.div_le_div_right r⟩,?_,fun q h => s q (h.trans dv)⟩
    by_contra! low
    rw [pow_succ] at hi
    exact hi.not_ge (eq ▸ Nat.mul_le_mul low ds)
  intro n hn m hm eq
  have a := Nat.div_mul_cancel (mem_filter.mp hn).2
  have b := Nat.div_mul_cancel (mem_filter.mp hm).2
  change n/d = m/d at eq
  rw [eq,b] at a
  exact a.symm

theorem charge {Y : ℕ} (y : 0 < Y) (k N : ℕ) :
    (k+1:ℝ)*Real.log Y * ((tail Y (k+1) N).card:ℝ) ≤
      ∑ d ∈ Icc 1 Y, vonMangoldt d * ((tail Y k (N/d)).card:ℝ) := by
  have low : (k+1:ℝ)*Real.log Y * ((tail Y (k+1) N).card:ℝ) ≤
      ∑ n ∈ tail Y (k+1) N, ∑ d ∈ Icc 1 Y, if d ∣ n then vonMangoldt d else 0 := by
    rw [mul_comm ((k+1:ℝ)*Real.log Y),← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro n hn
    obtain ⟨u,hi,s⟩ := mem_filter.mp hn
    have pn := (mem_Icc.mp u).1
    rw [exact_terms pn s,← Nat.cast_succ,← log_pow]
    exact log_le_log (by positivity) (by exact_mod_cast hi.le)
  rw [swap_terms] at low
  exact low.trans (sum_le_sum (fun _ hd =>
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (peel hd)) vonMangoldt_nonneg))

theorem factorial_bound {Y : ℕ} (p : 1 < Y) {c : ℝ} (pc : 0 < c)
    (price : (∑ d ∈ Icc 1 Y, vonMangoldt d / d) ≤ c*Real.log Y) (k N : ℕ) :
    (k.factorial:ℝ)*((tail Y k N).card:ℝ) ≤ c^k*N := by
  induction k generalizing N with
  | zero =>
    simpa using (Nat.cast_le (α:=ℝ) |>.mpr (show (tail Y 0 N).card ≤ N from
      (card_le_card (filter_subset ..)).trans (by simp)))
  | succ k ih =>
    have y := log_pos (by exact_mod_cast p : (1:ℝ) < Y)
    have f := mul_le_mul_of_nonneg_left (charge (show 0 < Y by omega) k N)
      (Nat.cast_nonneg (α:=ℝ) k.factorial)
    rw [mul_sum] at f
    have h : (k.factorial:ℝ) * ((k+1:ℝ)*Real.log Y * ((tail Y (k+1) N).card:ℝ)) ≤
        (∑ d ∈ Icc 1 Y, vonMangoldt d / d) * (c^k*N) := by
      apply f.trans
      rw [sum_mul]
      apply sum_le_sum
      intro d hd
      have a : (↑(N/d:ℕ):ℝ) ≤ (N:ℝ)/d := by
        apply (le_div_iff₀' (by exact_mod_cast (show 0 < d from (mem_Icc.mp hd).1))).mpr
        exact_mod_cast Nat.mul_div_le N d
      rw [mul_left_comm]
      exact (mul_le_mul_of_nonneg_left
        ((ih (N/d)).trans (mul_le_mul_of_nonneg_left a (by positivity))) vonMangoldt_nonneg).trans_eq
          (by ring)
    apply le_of_mul_le_mul_left _ y
    rw [Nat.factorial_succ,pow_succ]
    push_cast
    exact le_trans (by ring_nf; exact le_rfl : _ ≤ (k.factorial:ℝ) *
      ((k+1:ℝ)*Real.log Y * ((tail Y (k+1) N).card:ℝ)))
      (h.trans ((mul_le_mul_of_nonneg_right price (by positivity)).trans_eq (by ring)))

theorem at182 (N : ℕ) : 2^68 * (tail (2^182) 22 N).card ≤ N := by
  have price : (∑ d ∈ Icc 1 (2^182), vonMangoldt d / d) ≤
      (21/20:ℝ)*Real.log ↑(2^182:ℕ) := by
    have h := harmonic (Nat.two_pow_pos 182)
    rw [show 256*(2:ℕ)^182 = 2^190 by decide +kernel] at h
    rw [Nat.cast_pow,Nat.cast_ofNat] at h ⊢
    rw [log_pow] at h ⊢
    rw [Nat.cast_ofNat] at h ⊢
    linarith only [h,log_pos (show (1:ℝ)<2 by norm_num)]
  have z := factorial_bound (by decide : 1 < (2:ℕ)^182) (by norm_num : (0:ℝ) < 21/20)
    price 22 N
  rw [show Nat.factorial 22 = 1124000727777607680000 by decide +kernel] at z
  rw [Nat.cast_ofNat] at z
  have a : (2:ℝ)^68 * ((tail (2^182) 22 N).card:ℝ) ≤ N := by
    apply le_of_mul_le_mul_left _ (show 0 < (21/20:ℝ)^22 by positivity)
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (by norm_num : (21/20:ℝ)^22 * 2^68 ≤ 1124000727777607680000)
      (Nat.cast_nonneg _)).trans z
  exact_mod_cast a

#print axioms harmonic
#print axioms factorial_bound
#print axioms at182
end
end SingleBase.PowerTail

import PrimeTotals
import PrimeNorm

namespace PrimeWindows.Brun.Pole.Gu
open Real Set MeasureTheory Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600


open PrimeWindows.Brun.Pole.Product

theorem advance_one {p : ℕ} (a : 8 ≤ p) (b : p < 2250000) (z : ℕ) :
    (single z p : ℝ) ≤ (z:ℝ) * atom p := by
  unfold single
  split
  next h =>
    rw [atom,ite_eq_left ⟨by omega,Product.prime h a b⟩,Nat.cast_add,mul_add,mul_one,
        ←mul_div_assoc,mul_one]
    have t : 0 < (p:ℝ) - 2 := by
      have u : (8:ℝ) ≤ p := by exact_mod_cast a
      linarith
    have g : 0 < (p:ℝ) := by linarith
    apply add_le_add_right
    rw [le_div_iff₀ (by positivity : 0 < (p:ℝ)*(p-2))]
    have w := Nat.div_mul_le_self z (p*(p-2))
    have w' := Nat.cast_le (α:=ℝ) |>.mpr w
    rwa [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 2 ≤ p),Nat.cast_ofNat] at w'
  exact le_mul_of_one_le_right (by positivity) (atom_min p)

theorem walk {s n a : ℕ} (lo : 8 ≤ s) (hi : s+n ≤ 2250000)
    (w : (a:ℝ) ≤ 10^20*prefixP s) :
    (run s a n : ℝ) ≤ 10^20*prefixP (s+n) := by
  induction n with
  | zero => exact w
  | succ k ih =>
    rw [run,←Nat.add_assoc,head_next,←mul_assoc]
    exact (advance_one (p:=s+k) (by omega) (by omega) _).trans
      (mul_le_mul_of_nonneg_right (ih (by omega)) (zero_le_one.trans (atom_min _)))

theorem forward (n : ℕ) (h : n ≤ 224) :
    (Product.advance n:ℝ) ≤ 10^20*prefixP (8+10000*n) := by
  induction n with
  | zero =>
    have l := rising (Nat.zero_le 8)
    change prefixP 0 ≤ prefixP 8 at l
    rw [show prefixP 0 = 1 by simp [prefixP]] at l
    rw [Product.advance,Nat.cast_pow,Nat.cast_ofNat]
    exact le_mul_of_one_le_right (by positivity) l
  | succ n ih =>
    rw [Product.advance,Nat.mul_succ,←Nat.add_assoc]
    exact walk (by omega) (by omega) (ih (by omega))

theorem ratio_limit : delta/1.320323669553 ≤ normal := by
  have e := forward 224 le_rfl
  rw [block224,Nat.cast_ofNat] at e
  have u := le_ciSup finite (8+10000*224)
  unfold normal delta
  apply le_trans _ (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ) ≤ 8/35))
  linarith only [e]

theorem normalization : minB ≤ normal :=
  le_trans (by norm_num [minB,C,delta]) ratio_limit

theorem twin_upper : delta/normal ≤ 1.320323669553 := by
  rw [div_le_iff₀ normal_pos, mul_comm]
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 1.320323669553)).mp ratio_limit

theorem proof_tail (lo : Lower normal) (hi : Upper normal)
    {e : ℕ → ℕ → Entry} (f : Formula normal e) (s : ∀ N, SquareSums (e N)) :
    common ≤ 0.234437090640462104 :=
  sharp_tail normalization twin_upper lo (explicit_inputs normalization hi f s)

open Running Endpoint Table19 PrimeWindows.checks
attribute [local irreducible] common brun partialSum

theorem with_product (lo : Lower normal) (hi : Upper normal)
    {e : ℕ → ℕ → Entry} (f : Formula normal e) (s : ∀ N, SquareSums (e N))
    (p : Prefix17) (x : Census (PrimeWindows.Brun.expand dFull0))
    (y : Census (PrimeWindows.Brun.expand dFull1)) :
    brun < 2.07599605616941 ∧ (Positions → brun < 2.07599605158322) := by
  have q := proof_tail lo hi f s
  have u := liability (Extra.accurate x).2 (Extra.accurate y).2
    (show highStart from p.2.trans (by norm_num)) q
  refine ⟨by linarith only [u],?_⟩
  intro v
  linarith only [tighter p v x y,q]
#print axioms twin_upper
#print axioms normalization
#print axioms with_product

end
end PrimeWindows.Brun.Pole.Gu

module
public import GapShiftCount

@[expose] public section


/-! One normalization bound works for any fixed finite set of prime
restrictions, including additional compatible residue conditions. -/
namespace PrimeWindows.Gap.Bare
open Finset Classical Progression
noncomputable section

def normalizer (p : ℕ) := (1-1/(p:ℝ))^34
def volume (P : Finset ℕ) := ∏ p ∈ P, (p:ℝ)
def allowedRatio (p : ℕ) (u : Finset ℕ) := (u.card:ℝ) / p

theorem tail_ratio {P H : Finset ℕ} {n : ℕ} (many : H.card = 34)
    (large : 34 ≤ n) (sub : P ⊆ Ioc 34 n) (pr : ∀ p ∈ P, Nat.Prime p) :
    fraction 34 34 * (∏ p ∈ P, normalizer p) ≤
      ∏ p ∈ P, allowedRatio p (choices H p) := by
  have a := uniform_product (by decide : 0 < 34) large sub
  have pos (p : ℕ) : 0 ≤ normalizer p := by unfold normalizer; positivity
  apply le_trans (mul_le_mul_of_nonneg_right a (prod_nonneg (fun i _ => pos i)))
  rw [←prod_mul_distrib]
  apply prod_le_prod₀
  · exact fun p m => mul_nonneg (local_bounds (by decide) (mem_Ioc.mp (sub m)).1).1.le (pos p)
  intro p m
  have l : (1:ℝ) < p := by exact_mod_cast (pr p m).one_lt
  have pp : 0 < (p:ℝ) := by linarith
  have nn := pow_pos (sub_pos.mpr ((div_lt_one pp).mpr l)) 34
  have b := choices_count H (pr p m)
  rw [many] at b
  have t : (p:ℝ) ≤ (choices H p).card + 34 := by exact_mod_cast b
  unfold allowedRatio localRatio normalizer
  rw [div_mul_cancel₀ _ nn.ne',le_div_iff₀ pp,sub_mul,one_mul,div_mul_cancel₀ _ pp.ne']
  norm_num
  linarith

theorem tag_ratio {S : Finset ℕ} {A : ℕ → Finset ℕ}
    (pr : ∀ p ∈ S, Nat.Prime p) (ne : ∀ p ∈ S, (A p).Nonempty) :
    (∏ p ∈ S, normalizer p) ≤ volume S * (∏ p ∈ S, allowedRatio p (A p)) := by
  unfold volume
  rw [←prod_mul_distrib]
  apply prod_le_prod₀ (fun _ _ => by unfold normalizer; positivity)
  intro p hp
  have l : (1:ℝ) < p := by exact_mod_cast (pr p hp).one_lt
  have pp : 0 < (p:ℝ) := by linarith
  have a : 0 ≤ 1-1/(p:ℝ) := sub_nonneg.mpr ((div_le_one pp).mpr l.le)
  have b : 1-1/(p:ℝ) ≤ 1 := sub_le_self _ (by positivity)
  unfold normalizer allowedRatio
  rw [mul_div_cancel₀ _ pp.ne']
  exact (pow_le_one₀ a b).trans (by exact_mod_cast (show 1 ≤ (A p).card from card_pos.mpr (ne p hp)))

theorem density {H S P : Finset ℕ} {n : ℕ} {A : ℕ → Finset ℕ} (many : H.card = 34)
    (large : 34 ≤ n) (sub : P ⊆ Ioc 34 n) (dis : Disjoint S P)
    (pr : ∀ p ∈ S ∪ P, Nat.Prime p) (ok : ∀ p ∈ S ∪ P, A p ⊆ range p)
    (ne : ∀ p ∈ S, (A p).Nonempty) (free : ∀ p ∈ P, A p = choices H p) :
    fraction 34 34 * (∏ p ∈ S ∪ P, normalizer p) ≤
      volume S * ((shifts (S ∪ P) A).card / volume (S ∪ P)) := by
  have a := tag_ratio (fun p m => pr p (mem_union_left P m)) ne
  have b := tail_ratio many large sub (fun p m => pr p (mem_union_right S m))
  have z : (∏ p ∈ P, allowedRatio p (choices H p)) = ∏ p ∈ P, allowedRatio p (A p) :=
    prod_congr rfl fun p m => by rw [free p m]
  rw [z] at b
  have small : 0 ≤ ∏ p ∈ S, normalizer p :=
    prod_nonneg fun _ _ => by unfold normalizer; positivity
  have q := mul_le_mul b a small (prod_nonneg (fun _ _ => by unfold allowedRatio; positivity))
  rw [mul_comm (∏ p ∈ P, allowedRatio p (A p)), mul_assoc (volume S), ←prod_union dis] at q
  rw [prod_union dis, mul_comm (∏ p ∈ S, normalizer p), ←mul_assoc]
  have crt : (∏ p ∈ S ∪ P, ((A p).card:ℝ)) ≤ (shifts (S ∪ P) A).card := by
    exact_mod_cast independent_choices pr ok
  unfold allowedRatio at q
  rw [prod_div_distrib] at q
  have pos (B : Finset ℕ) : 0 ≤ volume B := prod_nonneg fun _ _ => by positivity
  exact q.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right crt (pos _)) (pos _))

theorem average_weight {Q S : Finset ℕ} {A : ℕ → Finset ℕ} (pr : ∀ p ∈ Q, Nat.Prime p)
    (d : fraction 34 34 * (∏ p ∈ Q, normalizer p) ≤
      volume S * ((shifts Q A).card / volume Q))
    (count : 0 < (shifts Q A).card) {x : ℕ} (pos : 0 < x) :
    volume Q * (∏ p ∈ Q, normalizer p) / (shifts Q A).card * (logWeight x / x) ≤
      (volume S / fraction 34 34) * logWeight x / x := by
  have den : 0 < volume Q := prod_pos fun i m => Nat.cast_pos.mpr (pr i m).pos
  have cnt : (0:ℝ) < (shifts Q A).card := Nat.cast_pos.mpr count
  have f := (range_bounds (by decide : 0 < 34) (le_refl _)).1
  have np : (0:ℝ) < x := Nat.cast_pos.mpr pos
  rw [← mul_div_assoc (volume S) _ _] at d
  have w := (le_div_iff₀ den).mp d
  rw [mul_div_assoc (volume S / fraction 34 34) (logWeight x)]
  apply mul_le_mul_of_nonneg_right _ (by unfold logWeight; positivity)
  rw [div_le_div_iff₀ cnt f]
  linarith only [w]

#print axioms density
#print axioms average_weight
end
end PrimeWindows.Gap.Bare

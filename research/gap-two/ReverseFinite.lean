import ReverseAP
import Shared

/-! Decouple the size of the prime interval from the sieve parameter.
The least-divisor pairing in Strip.SurvivorRosser applies to any odd
input once its least prime factor belongs to the sieving set. -/
namespace GapTwo.Left
open Strip Strip.Survivor Finset Real Filter Classical GapTwo.Shared
noncomputable section

def pass (t n : ℕ) : Prop := (2*t+2)^3 < n.minFac^11
def pre (X t : ℕ) := (primes X).filter fun q => pass t (q-2)
def plus (X t : ℕ) := (positives X).filter (pass t)
def minus (X t : ℕ) := (negatives X).filter (pass t)

variable {t X p : ℕ} {D : Finset ℕ → ℝ}

theorem least_mem' (o : Odd p) (h : ¬keep t p) : (p+2).minFac ∈ small t := by
  have pr := Nat.minFac_prime (show p+2 ≠ 1 by omega)
  have gt : 3 ≤ (p+2).minFac := by
    have dv := Nat.minFac_dvd (p+2)
    have ne : (p+2).minFac ≠ 2 := by
      intro eq
      rw [eq] at dv
      obtain ⟨k,hk⟩ := o
      omega
    have := pr.two_le
    omega
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨gt,?_⟩,pr,le_of_not_gt h⟩
  apply (Nat.pow_le_pow_iff_left (by decide : (3:ℕ) ≠ 0)).mp
  exact (Nat.pow_le_pow_right pr.pos (by decide : 3 ≤ 11)).trans (le_of_not_gt h)

theorem row' (o : Odd p) :
    ∑ s ∈ active t D p, sign s ≤ if keep t p then 1 else 0 := by
  rw [Survivor.difference]
  split
  next h =>
    have sub : (active t D p).filter (fun s => Even s.card) ⊆ {∅} := by
      intro s hs
      have m := (mem_filter.mp hs).1
      rw [mem_singleton]
      by_contra bad
      obtain ⟨q,hq⟩ := nonempty_iff_ne_empty.mpr bad
      have a := (mem_filter.mp (part (mem_filter.mp m).1 hq)).2.2
      exact (not_le.mpr h) ((Nat.pow_le_pow_left (least m hq) 11).trans a)
    apply (sub_le_self _ (Nat.cast_nonneg _)).trans
    exact_mod_cast (card_le_card sub).trans (card_singleton _).le
  next h =>
    apply sub_nonpos.mpr
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (toggle (p+2).minFac) _ (toggle_injective _).injOn
    intro s hs
    obtain ⟨m,a⟩ := mem_filter.mp hs
    exact mem_filter.mpr (toggle_active m a (least_mem' o h))

theorem count_raw (big : 4 ≤ X) (t : ℕ) (D : Finset ℕ → ℝ) :
    ∑ s ∈ sets t D, sign s * ap X (modulus s) (2 % modulus s) ≤ ((pre X t).card:ℝ) := by
  simp only [reverse_ap (show 2 ≤ X by omega),mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm,pre,←sum_boole]
  apply sum_le_sum
  intro q hq
  obtain ⟨m,pr⟩ := mem_filter.mp hq
  have l := (mem_Ioc.mp m).1
  have o : Odd (q-4) := by
    obtain ⟨k,hk⟩ := pr.odd_of_ne_two (by omega)
    exact ⟨k-2,by omega⟩
  have a := row' (t:=t) (D:=D) o
  rw [←sum_filter]
  unfold active keep at a
  rw [show q-4+2=q-2 by omega] at a
  exact a

theorem normalized (big : 4 ≤ X) (t : ℕ) (D : Finset ℕ → ℝ) :
    density t D * (primes X).card +
      ∑ s ∈ sets t D, sign s * err X (modulus s) ≤ ((pre X t).card:ℝ) := by
  apply le_trans (le_of_eq ?_) (count_raw big t D)
  rw [density,sum_mul,←sum_add_distrib]
  apply sum_congr rfl
  intro s m
  have k := (arithmetic (s:=s) (fun _ h => prime m h)).2
  have e : mean X (modulus s) =
      (∏ q ∈ s, ((q:ℝ)-1)⁻¹) * (primes X).card := by
    rw [mean,k,Nat.cast_prod,prod_inv_distrib]
    congr 2
    apply prod_congr rfl
    intro q hq
    rw [Nat.cast_sub (prime m hq).one_le,Nat.cast_one]
  rw [err,e]
  ring

theorem trim (X t : ℕ) : (pre X t).card ≤ (plus X t).card + 2 := by
  let small := Ioc X (X+2)
  have m : small.card = 2 := by simp [small]
  have h : (pre X t).card ≤ ((plus X t).image (·+2) ∪ small).card := by
    apply card_le_card
    intro p hp
    obtain ⟨i,a⟩ := mem_filter.mp hp
    obtain ⟨b,pr⟩ := mem_filter.mp i
    obtain ⟨l,u⟩ := mem_Ioc.mp b
    by_cases k : p ≤ X+2
    · exact mem_union_right _ (mem_Ioc.mpr ⟨l,k⟩)
    have e : p-2+2 = p := by omega
    apply mem_union_left
    exact mem_image.mpr ⟨p-2,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨by omega,by omega⟩,by rwa [e]⟩,a⟩,e⟩
  exact (h.trans (card_union_le _ _)).trans (Nat.add_le_add card_image_le m.le)

#print axioms count_raw
#print axioms normalized
#print axioms trim
end
end GapTwo.Left

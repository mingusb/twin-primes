import BrunFlowSplit

namespace PrimeWindows.Brun.Running
open Finset PrimeWindows.checks Real Repair Endpoint
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

def earned (t c : ℕ) : ℝ := (t:ℝ)^2 * weight c + 2*c
def chargeAt (t a b n : ℕ) := (↑((⟨a,b,n⟩ : Row).score lanes t):ℝ)
theorem earned_sum (s : Finset ℕ) (t : ℕ) :
    ∑ c ∈ s, earned t c = (t:ℝ)^2 * (∑ c ∈ s, weight c) + 2*((∑ c ∈ s, c : ℕ):ℝ) := by
  simp [earned,sum_add_distrib,mul_sum]

theorem too_many {a t n w : ℕ} (lo : 402 ≤ a) (ht : 0<t)
    (fit : 160*n ≤ w) (h : (centers a (a+w)).card ≤ n) :
    chargeAt t a (a+w) n ≤ K*((∑ c ∈ centers a (a+w), earned t c) +
     ((n:ℝ)-(centers a (a+w)).card)*(down t a + up t (a+w))) := by
  let s := centers a (a+w)
  have m := padded h fit (a:=a) (q:=∑ i ∈ s, i) (location lanes lo)
  have z := supported (s:=s) (fun v hv => lt_of_lt_of_le (by decide)
    (positive (mem_filter.mp hv).2)) (by unfold fill;omega) (by omega) ht h m
  rw [earned_sum,← Nat.cast_sub h]
  refine (floor_price (show 0<a by omega) _ _ _).trans
    (mul_le_mul_of_nonneg_left (z.trans ?_) (Nat.cast_nonneg _))
  by_cases e : n=s.card
  · rw [show n-(centers a (a+w)).card = 0 by exact Nat.sub_eq_zero_of_le e.le]
    simp only [s, Nat.cast_zero,zero_mul,add_zero,le_refl]
  have q : 0<n := by change s.card ≤ n at h;omega
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (two_sides ht (by omega) (by unfold fill;omega) (by unfold fill;omega))
    (Nat.cast_nonneg _)) _

theorem too_few {a b t n : ℕ} (lo : 402 ≤ a) (ht : 0<t)
    (h : n ≤ (centers a b).card) :
    chargeAt t a b n + K*((((centers a b).card:ℝ)-n)*(down t b+up t a)) ≤
      (K:ℝ) * ∑ c ∈ centers a b, earned t c := by
  obtain ⟨s,sub,size⟩ := exists_subset_card_eq h
  have j : 0<a := by omega
  have w := priced (s:=s) (t:=t)
    (fun c m => lt_of_lt_of_le (by decide) (positive (mem_filter.mp (sub m)).2)) j ht
    (Sample.subset_location sub lo)
  rw [←earned_sum] at w
  have h1 : chargeAt t a b n ≤ (K:ℝ)*∑ c ∈ s, earned t c := by
    rw [←size]
    exact (floor_price j _ _ _).trans (mul_le_mul_of_nonneg_left w (Nat.cast_nonneg _))
  have h2 : (((centers a b).card:ℝ)-n)*(down t b + up t a) ≤
      ∑ c ∈ centers a b \ s, earned t c := by
    rw [←Nat.cast_sub h,←size,←card_sdiff_of_subset sub,←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro c mc
    have v := (mem_sdiff.mp mc).1
    obtain ⟨l,u⟩ := interval a b c v
    exact (around ht j l u.le).1.trans (le_real (by omega))
  have r := add_le_add h1 (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg K))
  rw [←mul_add,add_comm (∑ c ∈ s, earned t c),sum_sdiff sub] at r
  exact r
#print axioms too_few
#print axioms too_many

end
end PrimeWindows.Brun.Running

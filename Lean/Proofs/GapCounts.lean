module
public import GapSigned
public import BrunExchange
public import PartnerCredit

@[expose] public section


/-! Convert counts to weighted costs without assuming the weights are
uniform. Every statement is for one common band of starting integers. -/
namespace PrimeWindows.Gap
open Finset ShiftTest PrimeWindows.Benchmark Classical
noncomputable section

def excess (s : Finset ℕ) (b : ℕ → ℝ) (cut : ℝ) :=
  ∑ n ∈ s, max 0 (b n-cut)

theorem belongs {x n : ℕ} (inBand : n ∈ band x) (h : Consecutive n (n+156)) :
    n ∈ misses 156 x := by
  apply mem_sdiff.mpr
  constructor
  · exact mem_filter.mpr ⟨inBand,h.1,n+156,h.2.2.1,le_rfl,h.2.1⟩
  · intro h'
    exact h.2.2.2 (n+2) (by omega) (by omega) (mem_filter.mp h').2.2

theorem cap_by_count {x : ℕ} {s : Finset ℕ} (b : ℕ → ℝ)
    (sub : s ⊆ band x) (cut : ℝ) (pos : 0 ≤ cut)
    (a : Bounds ((near 156 x).card:ℝ)) (t : Window x) :
    charge s b ≤ excess s b cut + cut*(a.hi-t.lo) := by
  let u := s.filter (fun n => Consecutive n (n+156))
  have iu : u ⊆ misses 156 x := fun n hn =>
    belongs (sub (mem_filter.mp hn).1) (mem_filter.mp hn).2
  have cu : (u.card:ℝ) ≤ (misses 156 x).card := Nat.cast_le.mpr (card_le_card iu)
  have ct : (u.card:ℝ) ≤ a.hi-t.lo := by
    linarith only [cu,a.upper,t.lower,split_near (by decide : 2 ≤ 156) x]
  calc
    _ ≤ excess s b cut + (∑ n ∈ s, if Consecutive n (n+156) then cut else 0) := by
      unfold charge excess
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro n _
      unfold toll
      split
      · linarith only [le_max_right (0:ℝ) (b n-cut)]
      · simp
    _ = excess s b cut + cut*(u.card:ℝ) := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm (u.card:ℝ)]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left ct pos)

def collect {x : ℕ} (p : Populations x) (q : Populations (2*x))
    (brun : Bounds (massGain x)) (hx : 3 ≤ x) (seed : SieveKit.Floor x)
    (ms : List SieveKit.Method) (other : List (Window x)) : Window x :=
  existing (SieveKit.compete hx seed ms)
    (((fromCounts p.update.twins q.update.twins).merge (toCount brun)).includeAll other)

theorem tightening {s : Finset ℕ} {b : ℕ → ℝ} {x : ℕ} {cut : ℝ}
    {a a' : Bounds ((near 156 x).card:ℝ)} {t t' : Window x}
    (pos : 0 ≤ cut) (ha : a'.Refines a) (ht : t'.Refines t) :
    excess s b cut + cut*(a'.hi-t'.lo) ≤ excess s b cut + cut*(a.hi-t.lo) :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub ha.2 ht.1) pos)

theorem twin_direct {x k : ℕ} (w : Window x) (low : 0 < w.lo) (late : k ≤ x) :
    Close k := by
  have pos : 0 < T x := by exact_mod_cast low.trans_le w.lower
  obtain ⟨p,hp,_,a,b⟩ := (count_pos x).mp pos
  obtain ⟨q,hq,h⟩ := shorten a b (by omega)
  exact ⟨p,by omega,q,h,by omega⟩

#print axioms belongs
#print axioms cap_by_count
#print axioms tightening
#print axioms twin_direct
end
end PrimeWindows.Gap

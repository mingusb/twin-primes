module
public import FullCode

@[expose] public section


namespace PrimeWindows.Gap.Frequency
open Finset Classical Filter Bare Guard Flanks Progression Extract RootBasis
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

open Localize Erase Form Real
namespace FullRoots
variable {H : Finset ℕ} {x p : ℕ} {w z : ℕ → Site H} {i j : ℕ}

theorem plain_inj (a b : Site H) (e : plain a = plain b) : a = b := by
  cases a with
  | none => cases b <;> simp_all [RootBasis.plain]
  | some u =>
    cases b with
    | none => simp [RootBasis.plain] at e
    | some v => exact congrArg some (Subtype.ext (Option.some.inj e))

theorem route_unique {a b : Site H}
    (e : ∀ h ∈ H, plain a = some h ↔ plain b = some h) : a = b := by
  apply plain_inj
  cases a with
  | some u => exact ((e u u.property).mp rfl).symm
  | none =>
    cases b with
    | none => rfl
    | some u => exact (e u u.property).mpr rfl

theorem unique {i j : ℕ} (a : i ∈ (roots H x).labels)
    (b : j ∈ (roots H x).labels)
    (h : ∀ u ∈ H, (roots H x).atMark i u = (roots H x).atMark j u) : i=j := by
  apply read_unique (mem_range.mp (mem_filter.mp a).1) (mem_range.mp (mem_filter.mp b).1)
  intro p hp
  apply route_unique
  intro u hu
  have e : p ∈ ((roots H x).atMark i u).primeFactors ↔
      p ∈ ((roots H x).atMark j u).primeFactors := by rw [h u hu]
  simpa only [routes H x i a u hu p,routes H x j b u hu p,hp,true_and] using e

theorem prime_sum (x : ℕ) (w : ℕ → Site H) :
    log (num (occupied (allPrimes x) w)) = heightOf x w := by
  have pos : ∀ p ∈ occupied (allPrimes x) w, (p:ℝ) ≠ 0 :=
    fun p a => by exact_mod_cast (ends_rough (mem_filter.mp a).1).2.2.ne_zero
  rw [num,Nat.cast_prod,Real.log_prod pos,occupied,sum_filter]
  unfold heightOf
  exact sum_congr rfl fun p _ => by simp [heightAt]

theorem legal (h : Late x) (H : Finset ℕ) : Legal (roots H x) := by
  have form {i : ℕ} (hi : i ∈ (roots H x).labels) :
      integer (roots H x) i = num (occupied (allPrimes x) (read H x i)) :=
    number (routes H x) hi
  have prime (i : ℕ) : ∀ p ∈ occupied (allPrimes x) (read H x i), Nat.Prime p :=
    fun _ u => (ends_rough (mem_filter.mp u).1).2.2
  refine ⟨fun _ a _ b => unique a b,?_,?_,?_⟩
  · intro i a
    rw [form a]
    exact free_primes _ (prime i)
  · intro i a
    rw [form a,num,wheel,Nat.coprime_prod_left_iff]
    intro p hp
    obtain ⟨g,_,t⟩ := ends_rough (mem_filter.mp hp).1
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    obtain ⟨m,y⟩ := Nat.mem_primesLE.mp hq
    exact t.coprime_iff_not_dvd.mpr (fun f => (m.trans_lt g).not_ge (Nat.le_of_dvd y.pos f))
  · intro i a
    have g : 0 < (x:ℝ) := by exact_mod_cast h.pos
    have e : 0 < (num (occupied (allPrimes x) (read H x i)):ℝ) := by
      exact_mod_cast (show 0 < num (occupied (allPrimes x) (read H x i)) from
        Finset.prod_pos fun _ m => (prime i _ m).pos)
    rw [form a,ceiling,Real.le_rpow_iff_log_le e g,prime_sum]
    have k : Allowed x (read H x i) := (mem_filter.mp a).2
    exact (div_le_iff₀ (zero_lt_one.trans_le h.lg)).mp
      (k.1.trans (by norm_num [hiEdge]))

theorem agrees (h : Late x) (a : i ∈ (roots H x).labels) (hp : p ∈ allPrimes x) :
    RootBasis.assign (roots H x) i p = read H x i p := by
  apply route_unique
  intro u hu
  have e := (routing (legal h H) i a u hu p).symm.trans (routes H x i a u hu p)
  simpa only [hp,true_and] using e

theorem acceptable (h : Late x) (a : i ∈ (roots H x).labels) :
    Allowed x (RootBasis.assign (roots H x) i) :=
  (allowed_iff fun _ hp => agrees h a hp).mpr (mem_filter.mp a).2

theorem realize (h : Late x) (a : Allowed x w) :
    ∃ i ∈ (roots H x).labels, ∀ p ∈ allPrimes x, RootBasis.assign (roots H x) i p = w p := by
  exact ⟨_,included a,fun _ m => (agrees h (included a) m).trans (decode _ m)⟩




end FullRoots
end
end PrimeWindows.Gap.Frequency

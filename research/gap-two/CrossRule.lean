import CrossCap

namespace GapTwo.Cross
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen hiding charge depth
open GapTwo.Lift hiding charge depth target
open GapTwo.Moments
open GapTwo.Profile
open ArithmeticFunction hiding log
open scoped Topology
open GapTwo.Paired
noncomputable section

def quota (k : Row) (m : ℕ) : ℝ :=
  if k.m = m then k.cap.elim 0.34325 (fun v => splitAt m k.scale v) else 0.34325

def allowance (i k : Row) :=
  if k.index < i.index then 0.34325*generator i.m i.scale else
    Paired.frontier i.m i.scale (quota k i.m)

def certificate (R : Set Row) (y : ℝ) :=
  ∃ i ∈ R, ∃ k ∈ R, y+i.deficit < allowance i k

theorem quota_bounds {k : Row} (p : k.positive) (m : ℕ) :
    0 < quota k m ∧ quota k m ≤ 0.34325 := by
  rw [quota]
  split
  · cases h:k.cap with
    | none => norm_num
    | some b =>
      exact ⟨lt_min (by norm_num) (div_pos (mul_pos p.1 (p.2 b h)) (lead_positive p.1 m)),
        min_le_left _ _⟩
  norm_num

theorem quota_cap {k : Row} {v : ℝ} (t : v ∈ k.cap) :
    quota k k.m ≤ k.scale*v/Chen.term k.m k.scale k.m := by
  rw [quota,if_pos rfl,Option.mem_def.mp t]
  exact min_le_right _ _

theorem rescaled (m : ℕ) {a b : ℝ} (p : 0<a) (q : 0<b) (v : ℝ) :
    splitAt m b v = splitAt m a (transfer m a b v) := by
  rw [splitAt,splitAt,leading_term,leading_term,transfer,div_pow,pow_succ a,pow_succ b]
  congr 1
  field_simp

theorem simple {R : Set Row} {i : Row} {y : ℝ} (f : i ∈ R) (p : 0 < i.scale)
    (u : y+i.deficit < 0.34325*full i.m i.scale) : requires R y := by
  intro s h
  filter_upwards [common_bound h.1 i.index p u] with X j
  intro b
  have t := (b i f).1
  rw [omitted] at j
  rw [Row.m] at t
  linarith only [j,t]

theorem by_pair {R : Set Row} {i k : Row} {y : ℝ} (f : i ∈ R) (g : k ∈ R)
    (p : 0 < i.scale) (q : 0<k.scale) (u : y+i.deficit < allowance i k) :
    requires R y := by
  rw [allowance] at u
  split at u
  next t => exact upgrade f g p q t u
  rw [quota] at u
  split at u
  next t =>
    cases e:k.cap with
    | none =>
      rw [e] at u
      apply simple f p
      simpa [Paired.frontier] using u
    | some v =>
      rw [e,Option.elim_some,rescaled i.m p q,least_price _ p] at u
      intro s h
      filter_upwards [lower_count h.1 i.index p q (y:=y) (z:=i.deficit) (v:=v) u] with X j
      intro b
      have a := (b k g).2 v e
      rw [t] at a
      exact j (b i f).1 a
  apply simple f p
  simpa [Paired.frontier] using u

theorem sufficient {R : Set Row} {y : ℝ} (p : ∀ i ∈ R, Row.positive i)
    (t : certificate R y) : requires R y := by
  obtain ⟨i,f,k,g,u⟩ := t
  exact by_pair f g (p i f).1 (p k g).1 u

#print axioms quota_bounds
#print axioms quota_cap
#print axioms rescaled
#print axioms simple
#print axioms by_pair
#print axioms sufficient
end
end GapTwo.Cross

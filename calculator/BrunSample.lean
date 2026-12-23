import DirectLedger

namespace PrimeWindows.Brun.Sample
open Finset PrimeWindows.checks Real
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

/-- The points can be any subset of the twin centers. Omitted twins
are harmless. There is no condition on the number excluded. -/
abbrev Pick := Row → Finset ℕ
def Uses (f : Pick) (qs : List Row) :=
  ∀ q ∈ qs, f q ⊆ centers q.start q.stop ∧ q.count = (f q).card
def mass (f : Pick) (q : Row) := 2 * ∑ x ∈ f q, x
def sumOf (f : Pick) (qs : List Row) := (qs.map (mass f)).sum

theorem subset_location {s : Finset ℕ} {a b : ℕ} (sub : s ⊆ centers a b)
    (ha : 402 ≤ a) : Enclosed s a b (radial lanes s.card) := by
  apply combined (fun x m => interval a b x (sub m))
  intro h hh
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hh
  exact bound (s:=s) (fun x m => valid_wheel ha x (sub m)) (certified k)

theorem subset_price {f : Pick} {q : Row} {t : ℕ}
    (lo : 402 ≤ q.start) (hi : q.start ≤ q.stop) (ht : 0 < t)
    (sub : f q ⊆ centers q.start q.stop) (k : q.count = (f q).card) :
    (q.score lanes t:ℝ) ≤ (K:ℝ)*((t:ℝ)^2 *
      (partialSum q.stop-partialSum q.start) + mass f q) := by
  have pos : 0 < q.start := by omega
  have w := priced (s:=f q)
    (fun x hx => lt_of_lt_of_le (by decide) (positive (mem_filter.mp (sub hx)).2)) pos ht
    (subset_location sub lo)
  have a := (floor_price (t:=t) pos q.stop (f q).card
    (radial lanes (f q).card)).trans (mul_le_mul_of_nonneg_left w (Nat.cast_nonneg K))
  have m : ∑ x ∈ f q, weight x ≤ ∑ x ∈ centers q.start q.stop, weight x := by
    refine sum_le_sum_of_subset_of_nonneg sub (fun i h _ => ?_)
    simpa only [term,ite_eq_left (mem_filter.mp h).2] using nonneg i
  rw [Row.score,k,←add_block hi,add_sub_cancel_left,mass,Nat.cast_mul,Nat.cast_ofNat]
  exact a.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_left m (sq_nonneg _)) _) (Nat.cast_nonneg _))

theorem segment {f : Pick} {t : ℕ} (ht : 0 < t) (w a : ℕ) (ns : List ℕ)
    (big : 402 ≤ a) (use : Uses f (runRows w a ns)) :
    (score lanes t (runRows w a ns):ℝ) ≤
       (K:ℝ)*((t:ℝ)^2 *(partialSum (a+w*ns.length)-partialSum a) + sumOf f (runRows w a ns)) := by
  induction ns generalizing a with
  | nil => simp [runRows,score,sumOf]
  | cons n xs ih =>
    have j := use ⟨a,a+w,n⟩ (List.mem_cons_self ..)
    have m := subset_price big (Nat.le_add_right a w) ht j.1 j.2
    have p := ih (a+w) (by omega) (fun q h => use q (List.mem_cons_of_mem _ h))
    rw [List.length_cons,Nat.mul_succ,←Nat.add_assoc,add_right_comm]
    simp only [runRows,score,sumOf,List.map_cons,List.sum_cons,Nat.cast_add] at p ⊢
    dsimp only at m
    linarith only [m,p]

theorem payment {u v a b l h : ℕ} {s : Book} (e : Checked u v s a b l h)
    {f : Pick} (use : Uses f (expand s)) (pos : 0 < u) :
    (l:ℝ) ≤ (K:ℝ)*((u:ℝ)^2 *(partialSum b-partialSum a) + sumOf f (expand s)) := by
  induction e with
  | run eq big =>
    rw [← (paid_book (Checked.run eq big)).1]
    exact segment pos _ _ _ big use
  | join left right ih it =>
    have r := ih (fun q w => use q (List.mem_append_left _ w))
    have k := it (fun q w => use q (List.mem_append_right _ w))
    simp only [expand,sumOf,List.map_append,List.sum_append,Nat.cast_add] at r k ⊢
    linarith only [r,k]

#print axioms payment

end
end PrimeWindows.Brun.Sample

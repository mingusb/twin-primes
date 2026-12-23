module
public import StartPairs

@[expose] public section


namespace PrimeWindows.Gap.Frequency
open Finset Classical Filter Bare Guard Flanks Progression Extract RootBasis
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000


/-! The rate constant before selection can be retained up to any fixed
fraction by shrinking the (still logarithmic) exclusion window. -/
open Real
variable {H T : Finset ℕ} {D R x Z : ℕ} {K b u : ℝ}

def Starts (H T : Finset ℕ) (D Z x : ℕ) (b : ℝ) :=
  AtRate b x T.card ∧ ∀ n ∈ T, x < n ∧ n+D ≤ 2*x ∧ 1 < (hits H n).card ∧ Clear H Z n

theorem choose_start (size : H.card = 34) (small : ∀ a ∈ H, a ≤ D)
    (s : Starts H T D Z x b)
    (z : 1 < Z) (cut : max 140 D ≤ Z) (pos : 0 < K) (hx : 1 < x)
    (comp : log x ≤ K*log Z) (tail : ((Z^280:ℕ):ℝ)^4 * log x ^ 35 ≤ x)
    (p : 0 < u)
    (fixed : (D:ℝ)+1 ≤ width D K 1 u * log x)
    (near : (R:ℝ) ≤ width D K 1 u * log x) (low : Z+R ≤ x) :
    ∃ w ∈ pairs H, AtRate ((b-u)/561) x (before (w.2-w.1) x R).card := by
  let E := T.filter fun n => ¬ Quiet H D R n
  let J := T.filter (Quiet H D R)
  have m : E ⊆ T := filter_subset _ _
  have l : T ⊆ range (3*x) := by
    intro n hn
    have t := (s.2 n hn).2.1
    exact mem_range.mpr (by omega)
  have j : (E.card:ℝ) ≤ waste D R Z (Z^280) (3*x) := Guard.window size small z le_rfl l
    (fun n hn => low.trans_lt (s.2 n (m hn)).1) m
    (fun n hn => (s.2 n (m hn)).2.2.2) (fun n hn => (mem_filter.mp hn).2)
  have t := fits z cut pos hx comp (le_refl (3*x)) tail zero_lt_one p fixed near
  have k : (E.card:ℝ) * logWeight x ≤ u*x := by
    rw [one_mul,← mul_div_assoc,div_le_iff₀ (show (0:ℝ) < x by exact_mod_cast (by omega : 0 < x))] at t
    exact (mul_le_mul_of_nonneg_right j (by unfold logWeight; positivity)).trans t
  have h : AtRate (b-u) x J.card := by
    have eq : (J.card:ℝ)+E.card = T.card := by
      exact_mod_cast card_filter_add_card_filter_not (s:=T) (Quiet H D R)
    have a := s.1
    unfold AtRate at a ⊢
    rw [← eq] at a
    linarith only [k,a]
  refine best_pair size small ?_ h
  intro n hn
  obtain ⟨a,d⟩ := mem_filter.mp hn
  have v := s.2 n a
  exact ⟨v.1,v.2.1,by have := v.1; omega,v.2.2.1,d⟩
#print axioms choose_start

end
end PrimeWindows.Gap.Frequency

import BrunPadCost
import BrunWidths

namespace PrimeWindows.Brun.Repair
open Finset PrimeWindows.checks Real Sample
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

theorem payment_step {a b : ℕ} (h : a ≤ b) (n : ℕ) :
    (⟨a,b,n⟩ : Row).moment + bothPrimes a = bothPrimes b := by
  rw [add_comm,bothPrimes,bothPrimes,Row.moment,centers,sum_filter,←mul_add]
  exact congrArg (2 * ·) (sum_range_add_sum_Ico (fun x => if TwinsAt x then x else 0) h)

theorem line {a t : ℕ} (lo : 100000 ≤ a) (ht : 54*a ≤ 10*t)
    (w j : ℕ) (ns : List ℕ) (big : a ≤ j) (cut : j+w*ns.length ≤ 10*a)
    (fit : ∀ n ∈ ns, 160*n ≤ w) :
    (score lanes t (runRows w j ns):ℝ) ≤ K*((t:ℝ)^2 *
      (partialSum (j+w*ns.length)-partialSum j) +
      (↑(bothPrimes (j+w*ns.length)):ℝ) - bothPrimes j +
      (extra (runRows w j ns):ℝ)*((t:ℝ)^2*fee a)) := by
  induction ns generalizing j with
  | nil => simp [runRows,score,extra]
  | cons n ns ih =>
    rw [List.length_cons,Nat.mul_succ,←Nat.add_assoc,add_right_comm] at cut ⊢
    have s := ih (j+w) (by omega) cut (fun m f => fit m (List.mem_cons_of_mem _ f))
    have u := paid lo big ((Nat.le_add_right _ _).trans cut) (fit n (List.mem_cons_self ..)) ht
    have p : ((⟨j,j+w,n⟩ : Row).moment:ℝ) + bothPrimes j = bothPrimes (j+w) :=
      by exact_mod_cast payment_step (Nat.le_add_right j w) n
    simp only [runRows,score,extra,List.map_cons,List.sum_cons,Nat.cast_add] at s ⊢
    dsimp only at u
    linarith only [u,s,congrArg (fun z : ℝ => (K:ℝ)*z) p]

theorem subtotal {a t v j b l h : ℕ} {s : Book} (e : Checked t v s j b l h)
    (lo : 100000 ≤ a) (ht : 54*a ≤ 10*t) (big : a ≤ j) (cut : b ≤ 10*a) (fit : Room s) :
    (l:ℝ) ≤ K*((t:ℝ)^2 * (partialSum b-partialSum j) +
      (↑(bothPrimes b):ℝ) - bothPrimes j +
      (extra (expand s):ℝ)*((t:ℝ)^2*fee a)) := by
  induction e with
  | run eq large =>
    rw [← (paid_book (Checked.run eq large)).1]
    exact line lo ht _ _ _ big cut fit.2
  | @join s t a b c l h x y left right ih it =>
    have r := ih big ((span right).trans cut) fit.1
    have k := it (big.trans (span left)) cut fit.2
    simp only [expand,extra,List.map_append,List.sum_append,Nat.cast_add] at r k ⊢
    linarith only [r,k]
#print axioms subtotal

end
end PrimeWindows.Brun.Repair

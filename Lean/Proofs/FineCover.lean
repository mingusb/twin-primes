module
public import FineLog

@[expose] public section


/-! The refinement uses the very same census. Every split produces
two consecutive portions whose starting and ending points agree. -/
namespace PrimeWindows.Brun
open Finset checks Real
noncomputable section

theorem join_rows (w a : ℕ) (xs ys : List ℕ) :
    runRows w a (xs++ys) =
      runRows w a xs ++ runRows w (a+w*xs.length) ys := by
  induction xs generalizing a with
  | nil => simp [runRows]
  | cons n ns ih =>
    rw [List.cons_append,runRows,ih,runRows,List.cons_append,List.length_cons,Nat.mul_succ]
    rw [show a + w + w*ns.length = a + (w*ns.length+w) by omega]

theorem local_credit {a w : ℕ} {ns : List ℕ} (big : 402 ≤ a)
    (data : Census (runRows w a ns)) (cut : a+w*ns.length ≤ Y) :
    (tightCoupon a (a+w*ns.length) ns.sum:ℝ) ≤
      K*(paidSum (a+w*ns.length)-paidSum a) := by
  have c := census_sum a w ns data
  have d := pack big (Nat.le_add_right a (w*ns.length))
  rw [c] at d
  exact (tightCoupon_le big (Nat.le_add_right _ _) cut ns.sum).trans
    (mul_le_mul_of_nonneg_left d (Nat.cast_nonneg K))

theorem fine_rows (i w a : ℕ) (ns : List ℕ) (big : 402 ≤ a)
    (data : Census (runRows w a ns)) (cut : a+w*ns.length ≤ Y) :
    (lots i a w ns:ℝ) ≤ K*(paidSum (a+w*ns.length)-paidSum a) := by
  induction i generalizing a ns with
  | zero => rw [lots]; exact local_credit big data cut
  | succ i ih =>
    let left := ns.take 32
    let right := ns.drop 32
    let b := a+w*left.length
    have same : left++right = ns := List.take_append_drop ..
    have last : b+w*right.length = a+w*ns.length := by
      have h := congrArg List.length same
      rw [List.length_append] at h
      unfold b
      rw [← h,Nat.mul_add,Nat.add_assoc]
    have split : Census (runRows w a left ++ runRows w b right) := by
      rw [show b = a+w*left.length from rfl,← join_rows,same]
      exact data
    have one : (tightCoupon a b left.sum:ℝ) ≤ K*(paidSum b-paidSum a) :=
      local_credit big (fun q h => split q (List.mem_append_left _ h)) (by
        change b ≤ Y
        omega)
    have ba : a ≤ b := Nat.le_add_right _ _
    have two := ih b right (by omega) (fun q h => split q (List.mem_append_right _ h))
      (last.trans_le cut)
    rw [last] at two
    rw [lots,Nat.cast_add]
    exact (add_le_add one two).trans_eq (by ring)

theorem fine_paid {u v a b l h : ℕ} {s : Book} (e : Checked u v s a b l h)
    (data : Census (expand s)) (cut : b ≤ Y) :
    (reprice s:ℝ) ≤ K*(paidSum b-paidSum a) := by
  induction e with
  | @run a w l h ns ok large =>
    rw [reprice]
    split
    · exact le_trans (Nat.cast_le.mpr (Nat.zero_le _)) (fine_rows 31 w a ns large data cut)
    exact fine_rows 31 w a ns large data cut
  | @join s t a b c l h x y left right ih it =>
    have r := ih (fun q w => data q (List.mem_append_left _ w)) ((span right).trans cut)
    have k := it (fun q w => data q (List.mem_append_right _ w)) cut
    rw [reprice,Nat.cast_add]
    exact (add_le_add r k).trans_eq (by ring)

#print axioms fine_rows
#print axioms fine_paid
end
end PrimeWindows.Brun

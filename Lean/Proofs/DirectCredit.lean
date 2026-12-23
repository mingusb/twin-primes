module
public import DirectTarget

@[expose] public section


namespace PrimeWindows.Brun.Endpoint
open Finset PrimeWindows.checks Real
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

open Table19
/-- When the counts are exact, retain the full correction from the
moment calculation and replace just its overlap charge. -/
theorem block_credits {a w : ℕ} {ns : List ℕ} (big : 402 ≤ a)
    (data : Census (runRows w a ns)) (cut : a+w*ns.length ≤ Y) :
    ((directRows w a ns).2:ℝ) ≤ K*(paidSum (a+w*ns.length)-paidSum a) := by
  induction ns generalizing a with
  | nil => simp [directRows]
  | cons n t ih =>
    rw [List.length_cons,Nat.mul_succ,←Nat.add_assoc,add_right_comm] at cut ⊢
    have g : Census (runRows w a [n]) := by
      intro q z
      rw [runRows,runRows,List.mem_singleton] at z
      subst q
      exact data _ (List.mem_cons_self ..)
    have v : a+w*[n].length ≤ Y := by simpa using (show a+w ≤ Y by omega)
    have h := local_credit big g v
    have r := ih (a:=a+w) (by omega) (fun q m => data q (List.mem_cons_of_mem _ m)) cut
    simp only [List.length_singleton,mul_one,List.sum_singleton] at h
    rw [directRows]
    simp only [Nat.cast_add]
    linarith only [r,h]

theorem all_credits {u v a b l h : ℕ} {s : Book} (e : Checked u v s a b l h)
    (data : Census (expand s)) (cut : b ≤ Y) :
    ((direct s).2:ℝ) ≤ K*(paidSum b-paidSum a) := by
  induction e with
  | run _ big => exact block_credits big data cut
  | join _ v ih it =>
    have r := ih (fun q w => data q (List.mem_append_left _ w)) ((span v).trans cut)
    have k := it (fun q w => data q (List.mem_append_right _ w)) cut
    rw [direct]
    simp only [Nat.cast_add]
    exact (add_le_add r k).trans_eq (by ring)

private theorem combine {a b c d e : ℝ}
    (hp : a ≤ 1834700669442/10^12)
    (finite : b-a ≤ 0.007101059141884083884851725930)
    (credit : 242767641135786986578131721 ≤ 10^30*(c-d)) (pos : 0 ≤ d) :
    e ≤ (e-(b-c)) + 1.841558960942748296898273594209 := by
  linarith only [hp,finite,credit,pos]

theorem tighter (p : Prefix17) (m : Positions)
    (x : Census (expand dFull0)) (y : Census (expand dFull1)) :
    brun ≤ common + 1.841558960942748296898273594209 := by
  have K2 : SecondVerified dFull1 := okFull1
  have c := all_credits K2 y (show 10^19 ≤ Y from le_rfl)
  rw [endpointFull1] at c
  simp only [K,Nat.cast_pow,Nat.cast_ofNat] at c
  have h := (block_estimate okFull0 okFull1 m x y).2
  rw [common,smooth_sum.tsum_eq,smoothPart,finiteRemainder]
  exact @combine (partialSum (10^17)) (partialSum (10^19)) (paidSum (10^19))
    (paidSum (10^18)) brun p.2 h c (prefix_nonneg ((10:ℕ)^(18:ℕ)))

private theorem withSeries {b t : ℝ} (h : b ≤ t + 1.841558960942748296898273594209)
    (q : t ≤ 0.2344526767) :
    b < 2.07601163765 := by linarith only [h,q]

theorem tighter_upper (p : Prefix17) (m : Positions)
    (x : Census (expand dFull0)) (y : Census (expand dFull1))
    (t : smoothHi) : brun < 2.07601163765 :=
  @withSeries brun common (tighter p m x y) t

theorem saving (t : ℝ) :
    gu t - (t + 1.841558960942748296898273594209) =
      0.000029888730067292638656405791 ∧
    fine t - (t + 1.841558960942748296898273594209) =
      0.000000007490140838683083601940 := by
  unfold gu fine
  constructor <;> ring
#print axioms tighter
#print axioms tighter_upper
#print axioms saving

end
end PrimeWindows.Brun.Endpoint

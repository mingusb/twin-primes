import TableDigitCheck
import TableScores

/-! Move the integer checks to the real-valued sum. The proof inflates
positive errors only. Signed centers are rounded outwards, never multiplied
by a safety factor. -/
namespace PrimeWindows.Gap.A20
open FiniteRows Recompute
noncomputable section
set_option maxHeartbeats 900000

def shown (z : DecimalEntry) : ℝ := (z.1:ℝ) / 10^z.2
def unit (z : DecimalEntry) : ℝ := 1 / 10^z.2
def top (z : DecimalEntry) := shown z + unit z

theorem exact_scale (z : DecimalEntry) (k : ℕ) (ok : z.2+k ≤ 36) :
    (scaled z k : ℝ) = 10^36*(top z / 10^k) := by
  have h : (10:ℝ)^36 = 10^(36-(z.2+k))*10^z.2*10^k := by
    rw [← pow_add,← pow_add,show 36-(z.2+k)+z.2+k = 36 by omega]
  unfold scaled top shown unit
  push_cast
  rw [h]
  field_simp

def charge (a : Printed) : ℝ :=
  top a.site + top a.radial + max (top a.arithmetic) (8*top a.absolute/10^13)

theorem envelope {a : Printed} {b : ℤ × ℤ} (h : encloses a b) :
    10^18 * top a.center ≤ (b.1:ℝ) ∧ 10^18 * charge a ≤ (b.2:ℝ) := by
  obtain ⟨ca,sa,ra,ma,aa,_,sc,_,sf⟩ := h
  have e : (scaled a.center:ℝ) ≤ (b.1:ℝ)*10^18 := by exact_mod_cast sc
  have f : (fee a:ℝ) ≤ (b.2:ℝ)*10^18 := by exact_mod_cast sf
  unfold fee at f
  push_cast at f
  rw [exact_scale _ 0 (by omega),pow_zero,div_one] at e
  rw [exact_scale _ 0 (by omega),exact_scale _ 0 (by omega),exact_scale _ 0 (by omega),
      exact_scale _ 13 (by omega),pow_zero,div_one,div_one,div_one] at f
  refine ⟨by linarith only [e],?_⟩
  unfold charge
  rcases le_total (top a.arithmetic) (8*top a.absolute/10^13) with h|h
  · rw [max_eq_right h]
    linarith only [f,le_max_right ((10:ℝ)^36*top a.arithmetic)
      (8*(10^36*(top a.absolute/10^13)))]
  · rw [max_eq_left h]
    linarith only [f,le_max_left ((10:ℝ)^36*top a.arithmetic)
      (8*(10^36*(top a.absolute/10^13)))]

def outwardSum (a : Printed) := top a.center + 1.00001 * charge a

theorem sum_envelope (l : List Printed) (t : List (ℤ × ℤ)) (len : l.length = t.length)
    (ok : (l.zip t).all checks = true) :
    10^18 * (l.map outwardSum).sum ≤
       ((t.map Prod.fst).sum:ℝ) + 1.00001*((t.map Prod.snd).sum:ℝ) := by
  induction l generalizing t with
  | nil => cases t <;> simp_all
  | cons a l ih =>
    cases t with
    | nil => simp at len
    | cons b t =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      simp only [List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at ok
      have z := ih t len ok.2
      have g := envelope (a:=a) (b:=b) (of_decide_eq_true ok.1)
      simp only [List.map_cons,List.sum_cons,Int.cast_add]
      rw [outwardSum]
      linarith only [g.1,g.2,z]

theorem all_rows :
    (raw.map outwardSum).sum + tails / 10^6 ≤ J := by
  have h := sum_envelope raw entries (match_all.1.trans match_all.2.1.symm) match_all.2.2
  unfold J signed fees
  linarith only [h]

#print axioms all_rows
end
end PrimeWindows.Gap.A20

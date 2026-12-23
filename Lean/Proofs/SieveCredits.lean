module
public import DoubleSieve

@[expose] public section


/-! Exact integration of a finite step schedule against ds/s.
The first interval starts at 2.3. The last ends at 959/320. -/
namespace Calculator.DoubleSieve
open SieveWindow Real
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 4500000

def prev (i : ℚ) : ℚ := if i = 760 then 736 else i-1
def subtotal : ℚ → List (ℚ × ℚ) → ℚ
  | _, [] => 0
  | i, (_,b)::tail => b/10^8*(2*arg (i/prev i)) + subtotal (i-1) tail

def actual : ℚ → List (ℚ × ℚ) → ℝ
  | _, [] => 0
  | i, (r,_)::tail =>
    cost (↑(i/320 : ℚ)) (↑(r/1000 : ℚ)) * log (↑(i/prev i : ℚ)) + actual (i-1) tail

theorem certified {i : ℚ} {rows : List (ℚ × ℚ)} (ok' : complete i rows = true) :
    (subtotal i rows : ℝ) ≤ actual i rows := by
  induction rows generalizing i with
  | nil => simp [subtotal,actual]
  | cons z rows ih =>
    obtain ⟨r,b⟩ := z
    simp only [complete,Bool.and_eq_true,decide_eq_true_eq] at ok'
    obtain ⟨hi,_,pb,leg,c⟩ := ok'.1
    have hp : 0 < prev i := by unfold prev; split <;> linarith
    have hx : 1 ≤ i / prev i := (le_div_iff₀ hp).mpr (by unfold prev; split <;> linarith)
    have a : 0 ≤ arg (i/prev i) := div_nonneg (by linarith) (by linarith)
    have v : 2*arg (i/prev i) ≤ l (i/prev i) := by
      unfold l
      linarith only [pow_nonneg a 3, pow_nonneg a 5, pow_nonneg a 7]
    rw [subtotal,actual,Rat.cast_add,Rat.cast_mul]
    exact add_le_add (mul_le_mul (((Rat.cast_le (K:=ℝ)).mpr c).trans (price 4 leg))
      (((Rat.cast_le (K:=ℝ)).mpr v).trans (bounds _ hx).1)
      (by exact_mod_cast (by positivity : (0:ℚ) ≤ 2*arg (i/prev i)))
      ((show (0:ℝ) ≤ ↑(b/10^8 : ℚ) by positivity).trans
        (((Rat.cast_le (K:=ℝ)).mpr c).trans (price 4 leg)))) (ih ok'.2)

def bill := actual 959 (table ++ extra)
attribute [local irreducible] bill

theorem floor : 0.00251905 < bill := by
  have z : (251905:ℚ)/10^8 < subtotal 959 (table ++ extra) := by decide +kernel
  have w := ((Rat.cast_lt (K:=ℝ)).mpr z).trans_le (certified all)
  rw [Rat.cast_div, Rat.cast_ofNat, Rat.cast_pow, Rat.cast_ofNat] at w
  rw [bill]
  exact (by norm_num : (0.00251905:ℝ) ≤ 251905/10^8).trans_lt w

def old (a : ℚ → ℝ) : ℝ :=
  0.0168*a (24/23) + 0.01445*a (25/24) + 0.01105*a (26/25) +
  0.0073*a (27/26) + 0.00372*a (28/27) + 0.001*a (29/28)

def prior := old fun x => log x

theorem ceiling : prior < 0.002184152 := by
  have a : (1680:ℚ)*u (24/23) + 1445*u (25/24) + 1105*u (26/25) +
      730*u (27/26) + 372*u (28/27) + 100*u (29/28) < 2184152/10000 := by decide +kernel
  have b := (Rat.cast_lt (K:=ℝ)).mpr a
  push_cast at b
  unfold prior old
  linarith only [b,
    (bounds (24/23) (by norm_num)).2, (bounds (25/24) (by norm_num)).2,
    (bounds (26/25) (by norm_num)).2, (bounds (27/26) (by norm_num)).2,
    (bounds (28/27) (by norm_num)).2, (bounds (29/28) (by norm_num)).2]

#print axioms floor
#print axioms ceiling
end
end Calculator.DoubleSieve

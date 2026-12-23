module
public import WindowTick

@[expose] public section


namespace Calculator.LateWindow
open PrimeWindows PrimeWindows.Benchmark Filter Real Finset
noncomputable section
set_option maxHeartbeats 2200000


/-! Keep the finite window bound for finite ranges. On arbitrarily
late windows, an arbitrarily small positive gap in the comparison
suffices. There is no upper restriction on the fixed multiplier. -/

def room (m a c : ℝ) := m*c-a

theorem eventual_comparison {m : ℕ} (lo : 1 ≤ m) {b t : ℝ} (bp : 0 < b)
    (save : b < m*t) : ∀ᶠ y : ℕ in atTop, b*forecast y ≤ t*forecast (m*y) := by
  have mp : (0:ℝ) < m := by exact_mod_cast lo
  let z := m*t/b
  have hz : 1 < z := (one_lt_div bp).mpr save
  have sq : (√z)^2 = z := Real.sq_sqrt (by linarith)
  have ht : 1 < √z := by nlinarith only [Real.sqrt_nonneg z,sq,hz]
  have tp : 0 < t := pos_of_mul_pos_right (bp.trans save) mp.le
  have logged : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [logged.eventually (eventually_ge_atTop (Real.log m/(√z-1))),
    eventually_gt_atTop 1] with y h yp
  have yp' : (0:ℝ) < y := by exact_mod_cast show 0 < y by omega
  have xy : y ≤ m*y := by simpa using Nat.mul_le_mul_right y lo
  have logs : Real.log ((m*y:ℕ):ℝ) ≤ √z*Real.log y := by
    rw [Nat.cast_mul,Real.log_mul mp.ne' yp'.ne']
    linarith only [(div_le_iff₀ (sub_pos.mpr ht)).mp h]
  have ratio := rate_floor (yp.trans_le xy) yp (Nat.cast_mul m y)
    (zero_lt_one.trans ht) logs
  have u := mul_le_mul_of_nonneg_left ratio tp.le
  rw [sq,← mul_assoc,show t*((m:ℝ)/z)=b by unfold z; field_simp] at u
  exact u

theorem abundance {m : ℕ} {a c r g : ℝ} (lo : 2 ≤ m)
    (top : CountLimit a) (supply : SmallPool c)
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hg : 0 ≤ g)
    (slack : r + g < room m a c) (few : Rejections m r) :
    ∀ B : ℕ, ∃ y > B, g*forecast y < primeCount (m*y) - primeCount y := by
  let e := (room m a c - (r+g)) / ((m:ℝ)+2)
  have pos : 0 < e := div_pos (sub_pos.mpr slack) (by positivity)
  have bound : a+r+g+e < m*(c-e) := by
    have t : e*((m:ℝ)+2) = room m a c - (r+g) := div_mul_cancel₀ _ (by positivity)
    unfold room at t
    linarith only [t,pos]
  obtain ⟨j,hj⟩ := eventually_atTop.mp (eventual_comparison (by omega : 1 ≤ m)
    (by positivity) bound)
  obtain ⟨k,hk⟩ := eventually_atTop.mp (top e pos)
  obtain ⟨l,hl⟩ := eventually_atTop.mp supply
  obtain ⟨n,hn⟩ := eventually_atTop.mp (small_errors pos)
  intro B
  obtain ⟨y,p,h⟩ := few (B+j+k+l+n)
  have xy : y ≤ m*y := by simpa using Nat.mul_le_mul_right y (show 1 ≤ m by omega)
  obtain ⟨i,hi,cap,cheap⟩ := hn (m*y) (by omega)
  have low := combine_quarter hi (x:=m*y) (by omega)
    (bs:=[2,3]) (by simp) (by simp) h (hl _ (by omega))
  exact ⟨y,by omega,by linarith only [hj y (by omega),hk y (by omega),low,cheap]⟩

#print axioms abundance

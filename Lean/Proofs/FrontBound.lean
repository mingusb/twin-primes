module
public import Front

@[expose] public section

namespace Calculator.DoubleSieve
open SieveWindow Real Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1500000

theorem lead0 :
    (0.247945-0.24589)*(20860198/10^9) ≤ front 0.5 0.5 0.24589 0.247945 := by
  apply lead_one (m:=93234138489/10^12) (by norm_num) (by norm_num) (by norm_num)
  · intro t ht
    obtain ⟨a,b⟩ := ht
    refine ⟨by linarith,by linarith,?_⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr b) (show 0 ≤ 1-0.247945-t by linarith)]
  have h := ratio_floor (x:=25341125/10^8) (m:=93234138489/10^12) (k:=20860198/10^9)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem lead1 :
    (0.25-0.247945)*(21503826/10^9) ≤ front 0.5 0.5 0.247945 0.25 := by
  apply lead_one (m:=93750000001/10^12) (by norm_num) (by norm_num) (by norm_num)
  · intro t ht
    obtain ⟨a,b⟩ := ht
    refine ⟨by linarith,by linarith,?_⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr b) (show 0 ≤ 1-0.25-t by linarith)]
  have h := ratio_floor (x:=25238375/10^8) (m:=93750000001/10^12) (k:=21503826/10^9)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem lead2 :
    (0.257-0.25)*(28484337/10^9) ≤ front 1 2.5 0.25 0.257 := by
  apply lead_one (m:=93750000001/10^12) (by norm_num) (by norm_num) (by norm_num)
  · intro t ht
    obtain ⟨a,b⟩ := ht
    refine ⟨by linarith,by linarith,?_⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr a) (show 0 ≤ t+0.25-0.4 by linarith)]
  have h := ratio_floor (x:=24312000/10^8) (m:=93750000001/10^12) (k:=28484337/10^9)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem lead3 :
    (0.264-0.257)*(43293611/10^9) ≤ front 1 2.5 0.257 0.264 := by
  apply lead_one (m:=91877500001/10^12) (by norm_num) (by norm_num) (by norm_num)
  · intro t ht
    obtain ⟨a,b⟩ := ht
    refine ⟨by linarith,by linarith,?_⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr a) (show 0 ≤ t+0.257-0.4 by linarith)]
  have h := ratio_floor (x:=22562000/10^8) (m:=91877500001/10^12) (k:=43293611/10^9)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

def initial : ℝ := front 0.5 0.5 0.24589 0.247945 +
  front 0.5 0.5 0.247945 0.25 +
  front 1 2.5 0.25 0.257 +
  front 1 2.5 0.257 0.264
theorem initial_lb : 0.0005895 < initial := by
  unfold initial
  linarith only [lead0,lead1,lead2,lead3]

def credit := pre*(bill-prior) + post*bill + initial

attribute [local irreducible] pre post bill prior initial in
theorem profit : 0.00147003 < credit := by
  have h := sub_le_sub floor.le ceiling.le
  have a := mul_le_mul times.1 h (by norm_num) (le_trans (by norm_num) times.1)
  have b := mul_le_mul times.2 floor.le (by norm_num) (le_trans (by norm_num) times.2)
  unfold credit
  linarith only [a,b,initial_lb]

#print axioms profit
end
end Calculator.DoubleSieve

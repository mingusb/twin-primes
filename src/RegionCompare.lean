import RegionTransfer

/-! Evaluate the comparison in Zhu §10 with its exact constants.
Neither of Zhu's two inputs is required for the new estimates. -/
namespace PrimeWindows.Benchmark.Overlap
open SieveDigits Real
noncomputable section

def oldD : ℝ := 1025631853304867/800000000000000
def oldK : ℝ := 978169319132776792411137961382982757/
  302231454903657293676544000000000000

theorem first_ref : oldD-oldK*log (4/3) < 0.350959440 := by
  have a := odds_le (z:=1/15) (by norm_num) (by norm_num)
  have b := odds_le (z:=1/13) (by norm_num) (by norm_num)
  norm_num [odds] at a b
  rw [show (4:ℝ)/3 = 8/7*(7/6) by norm_num, log_mul (by norm_num) (by norm_num)]
  norm_num [oldD,oldK]
  linarith only [a,b]

theorem second_ref : oldD-oldK*log (5000/3372) < 0.007082942 := by
  have a := odds_le (z:=1/19) (by norm_num) (by norm_num)
  have b := odds_le (z:=1/17) (by norm_num) (by norm_num)
  have c := odds_le (z:=19/581) (by norm_num) (by norm_num)
  norm_num [odds] at a b c
  rw [show (5000:ℝ)/3372 = 10/9*(9/8)*(10/9)*(300/281) by norm_num,
    log_mul (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num),
    log_mul (by norm_num) (by norm_num)]
  norm_num [oldD,oldK]
  linarith only [a,b,c]

theorem floors :
    0.002041919 < 0.353001359-(oldD-oldK*log (4/3)) ∧
    0.000533596 < 0.007616538-(oldD-oldK*log (5000/3372)) ∧
    oldD+0.006125863 < 1.2881656798 ∧ oldK < K :=
  ⟨by linarith only [first_ref],by linarith only [second_ref],
   by norm_num [oldD],by norm_num [oldK,K]⟩

theorem stronger {res : ℕ → ℝ} (a : Before res) (b : After res sixSaving)
    (h : Marked.NewRows) (q : PrimeWindows.Triple.Cost K tripleSaving)
    (m : PrimeWindows.Triple.MassInput)
    (t : CountLimit (cap K PairBand.saving)) (s : StripPrice 3 4 K)
    (c : Cited) (ps : List Policy) :
    ((join a b h q m t s).addAll ps).Better (cited c) := by
  obtain ⟨u,v,w,r⟩ := Policy.improves (join a b h q m t s) ps
  exact ⟨u.trans (by norm_num [join,cited]),(le_trans (by norm_num [join,cited]) v),
    (le_trans (by norm_num [join,cited]) w),r⟩

#print axioms floors
#print axioms stronger
end
end PrimeWindows.Benchmark.Overlap

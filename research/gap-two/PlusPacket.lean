import Strip.PacketSieve
/-! Adapt Strip.Residue and Strip.Packet to test m*r+2.
The products m*r themselves still lie in (X+2,2X+2]. -/
namespace GapTwo.Plus
open Strip
open Strip.Packet (ready fits Family min_size)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open Real Filter Finset Wu2004MeanValue
open scoped Topology
noncomputable section

def residue (d : ℕ) := if 2 ≤ d ∧ Nat.Coprime 2 d then d-2 else if d = 1 then 0 else 1

theorem reduced (d : ℕ) : (residue d).Coprime d := by
  unfold residue
  split
  next h => exact (Nat.coprime_self_sub_left h.1).mpr h.2
  split
  next h => simp [h]
  exact Nat.coprime_one_left _

variable {X m d : ℕ} {δ : ℝ} {s : Family}

theorem shifted (k : Nat.Coprime 2 d) (n : ℕ) :
    n ≡ residue d [MOD d] ↔ d ∣ n+2 := by
  have z : residue d + 2 ≡ 0 [MOD d] := by
    by_cases h : 2 ≤ d
    · rw [residue,if_pos ⟨h,k⟩,Nat.sub_add_cancel h,Nat.modEq_zero_iff_dvd]
    have u : d ≠ 0 := by rintro rfl;norm_num at k
    have : d = 1 := by omega
    simp [this,Nat.modEq_zero_iff_dvd]
  rw [←Nat.modEq_zero_iff_dvd]
  exact ⟨fun u => (u.add_right 2).trans z,fun u => Nat.ModEq.add_right_cancel' 2
    (u.trans z.symm)⟩

theorem prefix_count (m d : ℕ) (mp : 0 < m) (t : ℝ) :
    (scaledPrimeCount (m*t) d (residue d) m : ℝ) =
      ∑ r ∈ range (⌊t⌋₊+1), if r.Prime ∧ m*r ≡ residue d [MOD d] then (1:ℝ) else 0 := by
  have e : (m:ℝ)*t/m = t := by
    have pm : (0:ℝ) < m := by exact_mod_cast mp
    field_simp
  rw [scaledPrimeCount,scaledPrimeSet,e,sum_boole]

theorem count_difference (h : Nat.Coprime 2 d) (mp : 0 < m) (hl : bot X m ≤ top X m) :
    (∑ r ∈ slice X m, if d ∣ m*r+2 then (1:ℝ) else 0) =
    (scaledPrimeCount (m*top X m) d (residue d) m:ℝ) -
      scaledPrimeCount (m*bot X m) d (residue d) m := by
  rw [prefix_count _ _ mp,prefix_count _ _ mp,←prefix_diff _ (Nat.floor_mono hl)]
  unfold slice
  rw [sum_filter]
  apply sum_congr rfl
  intro r _
  by_cases q : r.Prime <;> simp [q,shifted h]

def drift (X : ℕ) (s : Family) (f : ℕ → ℝ) (d : ℕ) :=
  primeCenteredAPSum (s X) (fun _ => 1) f d (residue d)

def residual (X : ℕ) (s : Family) (d : ℕ) :=
  drift X s (top X) d - drift X s (bot X) d

def count (X : ℕ) (s : Family) (d : ℕ) :=
  ∑ m ∈ s X, ∑ r ∈ slice X m, if d ∣ m*r+2 then (1:ℝ) else 0

theorem expansion (hd : d ∣ moduli X δ)
    (good : ∀ m ∈ s X, fits X m)
    (small : ∀ m ∈ s X, ∀ t, t ∣ moduli X δ → m.Coprime t)
    (hl : ∀ m ∈ s X, bot X m ≤ top X m) :
    count X s d = Packet.products X s / d.totient + residual X s d := by
  unfold count Packet.products residual drift primeCenteredAPSum
  rw [sum_div,←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro m hm
  have mp := (good m hm).1
  have cp := small m hm d hd
  rw [count_difference (two_coprime hd) mp (hl _ hm),slice_card (hl _ hm),if_pos cp,if_pos cp]
  ring

def normError (X : ℕ) (s : Family) (δ : ℝ) :=
  ∑ d ∈ Icc 1 (limitQ X δ), wuModulusWeight d * |residual X s d|

theorem distribution {η : ℝ} (hp : 0 < η) (hb : ready s)
    (p : 0 < δ) (q : δ < 1/2) :
    ∀ᶠ X : ℕ in atTop, normError X s δ ≤ η*forecast X := by
  obtain ⟨B,C,_,cp,n,h⟩ := balanced_common_profile_primeCentered_natural 3 (1/4) 1
    (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [level_small B p q,hb,min_size hb 2,eventually_ge_atTop 2,
    scale_limit.eventually (eventually_ge_atTop n), absorb hp cp] with X lim ok k x nX f
  have pr (m : ℕ) (hm : m ∈ s X) := endpoints x (ok m hm).1 (k m hm)
  have cost (r : ℕ → ℝ) (e : ∀ m ∈ s X, 2 ≤ r m ∧ (m:ℝ)*r m ≤ scale X) :
      (∑ d ∈ Icc 1 (limitQ X δ), wuModulusWeight d * |drift X s r d|) ≤
        C*scale X / log (scale X:ℝ)^(3:ℝ) :=
    h _ nX _ _ (fun _ => 1) r residue lim
      (fun m hm => (ok m hm).2) (fun _ _ => by norm_num) e
      (fun _ _ => reduced _)
  have up := cost (top X) fun m hm =>
    ⟨(pr m hm).1.trans (pr m hm).2.1,(pr m hm).2.2⟩
  have lo := cost (bot X) fun m hm =>
    ⟨(pr m hm).1,(mul_le_mul_of_nonneg_left (pr m hm).2.1
      (Nat.cast_nonneg m)).trans (pr m hm).2.2⟩
  rw [two_mul] at f
  apply le_trans _ ((add_le_add up lo).trans f)
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro d hd
  rw [←mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub _ _) (wuModulusWeight_nonneg d)

#print axioms distribution
end
end GapTwo.Plus

module
public import Strip.TripleSpec
public import Strip.PacketSieve

@[expose] public section


/-! Order the three primes by size. The product of the smaller two
determines the moving interval for the last factor. The sieve may count
any additional products in that interval. -/
namespace Strip.Triple
open Real Finset Filter Classical
open ArithmeticFunction hiding log
open MathlibNt.SieveTheory.MertensTheorem
open scoped Topology
noncomputable section

def L : ℝ := 3/11
def H : ℝ := 1/3
def Y (X : ℕ) := 2*X+2
def atLog (X m : ℕ) : ℝ := log m / log (Y X)
def maxU (t : ℝ) := (1-t)/2
def band (X : ℕ) (l h : ℝ) :=
  (Ioc (rpowFloor (Y X) l) (rpowFloor (Y X) h)).filter Nat.Prime
def inner (X q : ℕ) := (Icc q (rpowFloor (Y X) (maxU (atLog X q)))).filter Nat.Prime
def indexes (X : ℕ) := (band X L H).sigma (inner X)
def join (p : Strip.Pair) := p.1*p.2
def grouped (X : ℕ) := (indexes X).image join

theorem y_top : Tendsto Y atTop atTop :=
  tendsto_atTop_mono (fun X => show X ≤ Y X by unfold Y; omega) tendsto_id

theorem yp (X : ℕ) : 1 < (Y X:ℝ) := by
  exact_mod_cast (show 1 < Y X by unfold Y; omega)
theorem yl (X : ℕ) : 0 < log (Y X) := Real.log_pos (yp X)

variable {q r X n : ℕ} {l h : ℝ}
theorem log_le (p : 0 < q) :
    atLog X q ≤ h ↔ (q:ℝ) ≤ (Y X:ℝ)^h := by
  have y := (show (0:ℝ) < 1 by norm_num).trans (yp X)
  rw [atLog,div_le_iff₀ (yl X),← Real.log_rpow y, Real.log_le_log_iff (by positivity)
    (by positivity)]

theorem lt_log (p : 0 < q) :
    l < atLog X q ↔ (Y X:ℝ)^l < q := by rw [←not_le,←not_le,log_le p]

theorem band_mem : q ∈ band X l h ↔ q.Prime ∧ l < atLog X q ∧ atLog X q ≤ h := by
  rw [band,mem_filter,mem_Ioc_rpowFloor_iff,and_comm]
  exact and_congr_right fun hp => and_congr (lt_log hp.pos).symm (log_le hp.pos).symm

theorem inner_mem :
    r ∈ inner X q ↔ r.Prime ∧ q ≤ r ∧ atLog X r ≤ maxU (atLog X q) := by
  rw [inner,mem_filter,mem_Icc,and_comm]
  refine and_congr_right fun hr => and_congr_right fun _ => ?_
  rw [log_le hr.pos,rpowFloor,Nat.le_floor_iff (by positivity)]

theorem increasing (p : 0 < q) (le : q ≤ r) : atLog X q ≤ atLog X r :=
  div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr p) (Nat.cast_le.mpr le)) (yl X).le

theorem extract (hn : 2 ≤ n) (count : cardFactors n = 3) :
    ∃ q r s : ℕ, q.Prime ∧ r.Prime ∧ s.Prime ∧ q ≤ r ∧ r ≤ s ∧ q = n.minFac ∧
    q*r*s = n := by
  let q := n.minFac
  let k := n/q
  have pq : q.Prime := Nat.minFac_prime (by omega)
  have eq : q*k = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have kz : k ≠ 0 := by intro e; rw [e,mul_zero] at eq; omega
  rw [←eq, cardFactors_mul pq.ne_zero kz, cardFactors_apply_prime pq] at count
  have lt : k ≠ 1 := by intro e; simp [e] at count
  have kp := Nat.pos_of_ne_zero kz
  obtain ⟨r,s,pr,ps,le,_,e⟩ := extract_pair (n:=k) (by omega) (by omega)
  have rd : r ∣ n := (show r ∣ k from ⟨s,e.symm⟩).trans ⟨q,eq.symm.trans (mul_comm _ _)⟩
  exact ⟨q,r,s,pq,pr,ps,Nat.minFac_le_of_dvd pr.two_le rd,le,rfl,by rw [mul_assoc,e,eq]⟩

theorem mass_pair (p : 0 < q) (s : 0 < r) :
    atLog X (q*r) = atLog X q + atLog X r := by
  unfold atLog
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),add_div]

theorem cover : Packet.covered target grouped := by
  filter_upwards [eventually_ge_atTop 2] with X hx
  refine ⟨fun p hp => (mem_filter.mp (mem_filter.mp hp).1).1,?_⟩
  intro p hp
  obtain ⟨keep,count⟩ := mem_filter.mp hp
  obtain ⟨mem,limit⟩ := mem_filter.mp keep
  obtain ⟨u,v⟩ := mem_Ioc.mp (mem_filter.mp mem).1
  obtain ⟨q,r,s,pq,pr,ps,f,g,eq,key⟩ := extract (by omega : 2 ≤ p+2) count
  rw [←eq] at limit
  have py : 0 < (Y X:ℝ) := by have := yp X; linarith
  have qq : 0 < (q:ℝ) := Nat.cast_pos.mpr pq.pos
  have aq : L < atLog X q := by
    have h : (Y X:ℝ)^3 < (q:ℝ)^11 := by exact_mod_cast limit
    have hh := Real.log_lt_log (by positivity) h
    rw [Real.log_pow,Real.log_pow] at hh
    rw [atLog,lt_div_iff₀ (yl X),L]
    push_cast at hh
    linarith
  have bound : atLog X q + atLog X r + atLog X s ≤ 1 := by
    rw [← mass_pair pq.pos pr.pos,← mass_pair (Nat.mul_pos pq.pos pr.pos) ps.pos,
      log_le (Nat.mul_pos (Nat.mul_pos pq.pos pr.pos) ps.pos),Real.rpow_one,key]
    exact_mod_cast (show p+2 ≤ Y X by unfold Y; omega)
  have qr := increasing (X:=X) pq.pos f
  have rs := increasing (X:=X) pr.pos g
  have ok : (⟨q,r⟩ : Strip.Pair) ∈ indexes X :=
    mem_sigma.mpr ⟨band_mem.mpr ⟨pq,aq,by change atLog X q ≤ 1/3;linarith⟩,
      inner_mem.mpr ⟨pr,f,by change atLog X r ≤ (1-atLog X q)/2;linarith⟩⟩
  exact ⟨q*r,mem_image.mpr ⟨_,ok,rfl⟩,s,(slice_iff (Nat.mul_pos pq.pos pr.pos)).mpr
    ⟨by omega,by omega,ps⟩,key⟩

#print axioms cover

theorem large_q : ∀ᶠ X : ℕ in atTop, ∀ q ∈ band X L H,
    (scale X:ℝ)^(1/4:ℝ) < q := by
  filter_upwards [power_gap (C:=(4:ℝ)^(1/4:ℝ)) (show (1:ℝ)/4 < L by norm_num [L])]
    with X gap
  intro q hq
  rw [scale_cast,Real.mul_rpow (by norm_num) (by positivity)]
  obtain ⟨p,l,_⟩ := band_mem.mp hq
  have xy : (X:ℝ) ≤ Y X := by exact_mod_cast (show X ≤ Y X by unfold Y; omega)
  exact (gap.trans (Real.rpow_le_rpow (by positivity) xy (by norm_num [L]))).trans_lt
    ((lt_log p.pos).mp l)

theorem gsmall (x : 1 < X) (hq : q ∈ band X L H) (hr : r ∈ inner X q) :
    ((q*r:ℕ):ℝ) ≤ (scale X:ℝ)^(1-1/4:ℝ) := by
  obtain ⟨pq,_,hi⟩ := band_mem.mp hq
  obtain ⟨pr,_,h⟩ := inner_mem.mp hr
  have u : atLog X (q*r) ≤ 1-1/4 := by
    rw [mass_pair pq.pos pr.pos]
    unfold maxU at h
    unfold H at hi
    linarith
  have ys : (Y X:ℝ) ≤ scale X :=
    Nat.cast_le.mpr (by unfold Y scale;omega)
  exact ((log_le (Nat.mul_pos pq.pos pr.pos)).mp u).trans
    (Real.rpow_le_rpow (by positivity) ys (by norm_num))

theorem ready : Packet.ready grouped := by
  filter_upwards [large_q,eventually_gt_atTop 1] with X big x
  intro m hm
  obtain ⟨⟨q,r⟩,hh,rfl⟩ := mem_image.mp hm
  obtain ⟨hq,hr⟩ := mem_sigma.mp hh
  have pq : 0 < q := (band_mem.mp hq).1.pos
  have pr : 0 < r := (inner_mem.mp hr).1.pos
  exact ⟨Nat.mul_pos pq pr,(big q hq).le.trans (Nat.cast_le.mpr
    (Nat.le_mul_of_pos_right _ pr)),gsmall x hq hr⟩

theorem clean {δ : ℝ} (p : 0 < δ) (k : δ < 1/2) : Packet.clean grouped δ := by
  filter_upwards [large_q,eventually_gt_atTop 0] with X big x
  intro m hm d hd
  obtain ⟨⟨q,r⟩,hh,rfl⟩ := mem_image.mp hm
  obtain ⟨hq,hr⟩ := mem_sigma.mp hh
  have a : radius X δ < q := Nat.cast_lt.mp ((size_le x p k).trans_lt (big q hq))
  obtain ⟨b,c,_⟩ := inner_mem.mp hr
  exact (no_small_factor (band_mem.mp hq).1 a hd).mul_left
    (no_small_factor b (a.trans_le c) hd)

#print axioms ready
#print axioms clean

end
end Strip.Triple

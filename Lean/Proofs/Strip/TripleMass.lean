module
public import Strip.TripleUniform

@[expose] public section


/-! The outer prime sum and the exact main integral at level 1/2. -/
namespace Strip.Triple
open Real Finset Filter Classical
open ArithmeticFunction hiding log
open MathlibNt.SieveTheory.MertensTheorem
open scoped Topology
noncomputable section

theorem first_le {q r s t : ℕ} (p : q.Prime) (z : r.Prime) (k : s.Prime)
    (l : q ≤ r) (h : q*r = s*t) : q ≤ s := by
  have dvd : s ∣ q*r := ⟨t,h⟩
  rcases k.dvd_mul.mp dvd with u|v
  · exact ((Nat.prime_dvd_prime_iff_eq k p).mp u).symm.le
  · exact l.trans ((Nat.prime_dvd_prime_iff_eq k z).mp v).symm.le

theorem unique (X : ℕ) : Set.InjOn join ↑(indexes X) := by
  rintro ⟨q,r⟩ hu ⟨s,t⟩ hv e
  obtain ⟨a,b⟩ := mem_sigma.mp hu
  obtain ⟨c,d⟩ := mem_sigma.mp hv
  have pq : Nat.Prime q := (band_mem.mp a).1
  have ps : Nat.Prime s := (band_mem.mp c).1
  obtain ⟨pr,qr,_⟩ := inner_mem.mp b
  obtain ⟨pt,st,_⟩ := inner_mem.mp d
  change q*r = s*t at e
  have eq := le_antisymm (first_le pq pr ps qr e) (first_le ps pt pq st e.symm)
  subst s
  rw [Nat.mul_left_cancel pq.pos e]

def mass : ℝ := ∫ t in L..H, charge t / t
def outerSum (X : ℕ) := ∑ q ∈ band X L H, charge (atLog X q)/q
def unitSum (X : ℕ) := ∑ q ∈ band X L H, (1:ℝ)/q

theorem outer_limit : Tendsto outerSum atTop (𝓝 mass) := by
  have ct : ContinuousOn charge (Set.Icc L H) := fun _ h =>
    (smooth h).2.continuousWithinAt
  exact (tendsto_weightedPrimeReciprocalLogSum (by norm_num [L]) (by norm_num [L,H]) ct).comp
    y_top

theorem unit_limit : Tendsto unitSum atTop (𝓝 (log (H/L))) := by
  have h := (tendsto_weightedPrimeReciprocalLogSum_const (a:=L) (b:=H) (c:=1)
    (by norm_num [L]) (by norm_num [L,H])).comp y_top
  rw [one_mul] at h
  exact h

def estimate (η : ℝ) := mass + η * log (H/L) + η

theorem total_upper {η : ℝ} (p : 0 < η) :
    ∀ᶠ X : ℕ in atTop, Packet.total X grouped ≤ estimate η := by
  have lim := outer_limit.add (unit_limit.const_mul η)
  filter_upwards [uniform p,lim.eventually (gt_mem_nhds
    (show mass+η*log (H/L) < estimate η by unfold estimate;linarith))] with X h g
  refine le_trans ?_ (le_of_lt g)
  change _ ≤ outerSum X + η * unitSum X
  rw [Packet.total,grouped,sum_image (unique X),indexes,sum_sigma,outerSum,unitSum,mul_sum,
    ←sum_add_distrib]
  apply sum_le_sum
  intro q hq
  obtain ⟨_,l,u⟩ := band_mem.mp hq
  apply (h q hq ⟨l.le,u⟩).trans_eq
  ring

#print axioms total_upper
end
end Strip.Triple

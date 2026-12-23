import TableFeatures

/-! A collision is a finite obstruction to exact classification. The
two rows must inhabit the same interval and both pass the entry filter.
The predictor may use the interval, and any function of the reported
observations. It may not read the raw starting integer as another feature. -/
namespace ShiftTest.Facts.Table
open Finset Classical
noncomputable section

theorem product_min {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (lt : q < r) :
    (q*r).minFac = q := by
  have low := hq.one_lt.trans_le (Nat.le_mul_of_pos_right q hr.pos)
  have mp := Nat.minFac_prime low.ne'
  have upper := Nat.minFac_le_of_dvd hq.two_le (Nat.dvd_mul_right q r)
  rcases mp.dvd_mul.mp (Nat.minFac_dvd (q*r)) with v|v
  · exact (hq.eq_one_or_self_of_dvd _ v).resolve_left mp.ne_one
  have := (hr.eq_one_or_self_of_dvd _ v).resolve_left mp.ne_one
  omega

theorem product_shape {n q r w : ℕ} (hq : q.Prime) (hr : r.Prime) (lt : q < r)
    (eq : q*r = n) (odd : n%2 = 1) (cap : n^99 ≤ q^200) (lo : 269 < q)
    (a : w*w < n) (b : n < (w+1)*(w+1)) : Shape n := by
  have e : n.minFac = q := by rw [← eq,product_min hq hr lt]
  have big : 1 < n := eq ▸ hq.one_lt.trans_le (Nat.le_mul_of_pos_right q hr.pos)
  refine ⟨big,odd,by rwa [closeFactors,e],by rwa [e],?_⟩
  have s := Nat.sqrt_lt.mpr b
  have t := Nat.le_sqrt.mpr a.le
  rw [show n.sqrt = w by omega,sq]
  exact a.ne

theorem prime_shape {n : ℕ} (hn : n.Prime) (lo : 269 < n) : Shape n := by
  have a := keep_prime hn []
  exact ⟨hn.one_lt,hn.eq_two_or_odd.resolve_left (by omega),a.1,
    by rwa [hn.minFac_eq],a.2.1⟩

structure Rows (X p q : ℕ) : Prop where
  left : p ∈ band X
  right : q ∈ band X
  pPrime : p.Prime
  qPrime : q.Prime
  negative : ¬(p+2).Prime
  positive : (q+2).Prime
  shapeP : Shape (p+2)
  shapeQ : Shape (q+2)

variable {X p q : ℕ}

structure Collision (X p q : ℕ) (fs : List Reading) : Prop extends Rows X p q where
  agree : profile fs p = profile fs q

theorem from_residues (h : Rows X p q) (rp : Residues (p+2)) (rq : Residues (q+2))
    {cs : List Feature} (ok : cs.all supported = true) :
    Collision X p q (cs.map read) := by
  refine ⟨h,?_⟩
  simpa only [profile,entries,List.map_map,Function.comp_def] using
    same h.shapeP h.shapeQ rp rq ok

variable {fs : List Reading}
theorem Collision.members (c : Collision X p q fs) :
    p ∈ otherPairs X ∧ q ∈ truePairs X ∧ q ∈ looseRows X := by
  have a : p ∈ strictRows X :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨c.left,c.pPrime⟩,c.shapeP.strict⟩
  have b : q ∈ strictRows X :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨c.right,c.qPrime⟩,c.shapeQ.strict⟩
  exact ⟨mem_filter.mpr ⟨strict_subset X a,c.negative⟩,
    mem_filter.mpr ⟨c.right,c.qPrime,c.positive⟩,strict_subset X b⟩

theorem Collision.impossible (c : Collision X p q fs) :
    ¬ ∃ f : ℕ → List ℕ → Prop, ∀ t ∈ looseRows X, f X (profile fs t) ↔ (t+2).Prime := by
  rintro ⟨f,h⟩
  have left := (h p (mem_filter.mp c.members.1).1).mp
  rw [c.agree] at left
  exact c.negative (left ((h q c.members.2.2).mpr c.positive))

theorem Collision.loss_floor (c : Collision X p q fs) (u v : ℕ) (f : List ℕ → Prop) :
    min u v ≤ loss fs (truePairs X) (otherPairs X) u v f := by
  have one {t : ℕ} {s : Finset ℕ} {g : List ℕ → Prop} (ht : t ∈ s) (hg : g (profile fs t)) :
      1 ≤ tally fs s g := card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,hg⟩⟩
  unfold loss
  by_cases h : f (profile fs p)
  · have b : 1 ≤ tally fs (otherPairs X) f :=
      one c.members.1 h
    exact le_trans (min_le_right _ _) ((Nat.le_mul_of_pos_right _ b).trans (Nat.le_add_left _ _))
  rw [c.agree] at h
  have b : 1 ≤ tally fs (truePairs X) (fun k => ¬ f k) :=
    one c.members.2.1 h
  exact le_trans (min_le_left _ _) ((Nat.le_mul_of_pos_right _ b).trans (Nat.le_add_right _ _))

theorem Collision.overlap_floor (c : Collision X p q fs) (u v : ℕ) :
    min u v ≤ overlap fs (truePairs X) (otherPairs X) u v := by
  rw [← minimum_loss]
  exact c.loss_floor _ _ _

theorem Collision.extend (c : Collision X p q fs) {a : ℕ}
    (e : fermat (p+2) a = fermat (q+2) a) :
    Collision X p q (fs ++ [read (.fermat a)]) := by
  refine ⟨c.toRows,?_⟩
  have u := c.agree
  simp only [profile,List.map_append,List.map_cons,List.map_nil,read] at u ⊢
  rw [u,e]

#print axioms Collision.impossible
#print axioms Collision.overlap_floor
end
end ShiftTest.Facts.Table

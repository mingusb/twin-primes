module
public import PoolLower

@[expose] public section


namespace GapTwo.Pool
open Strip Strip.Triple GapTwo.Left Finset Filter Real Classical
open ArithmeticFunction hiding log
noncomputable section

def blocks (k X : ℕ) := ((pool k X) ×ˢ (Quad.group X)).image (fun t => t.1*t.2)
def spill (k X : ℕ) := (combined k X).filter fun p => k+3 < cardFactors (p+2)
def survivors (k X : ℕ) := (primes X).filter fun p =>
  k+1 ≤ cardFactors (p+2) ∧ cardFactors (p+2) ≤ k+3

theorem prepared (k : ℕ) : Switch.prepared (blocks k) := by
  filter_upwards [short k,Quad.ready,eventually_ge_atTop 1] with X a b x
  intro m h
  obtain ⟨⟨Q,u⟩,w,rfl⟩ := mem_image.mp h
  obtain ⟨v,t⟩ := mem_product.mp w
  obtain ⟨p,l,e⟩ := b u t
  have q := (good v).1
  have y : 1 ≤ (scale X:ℝ) := Nat.one_le_cast.mpr (by unfold scale;omega)
  rw [Switch.inBand,Nat.cast_mul]
  refine ⟨Nat.mul_pos q p,?_,?_⟩
  · exact ((Real.rpow_le_rpow_of_exponent_le y (by norm_num : (1:ℝ)/5 ≤ 1/4)).trans l).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (Nat.one_le_cast.mpr q))
  have d : (Q:ℝ) ≤ (scale X:ℝ)^(1/20:ℝ) :=
    ((a Q v).1.trans (Real.rpow_le_rpow (by positivity)
      (Nat.cast_le.mpr (show X ≤ scale X by unfold scale;omega)) (by norm_num))).trans
      (Real.rpow_le_rpow_of_exponent_le y (by norm_num))
  refine (mul_le_mul d e (by positivity) (by positivity)).trans_eq ?_
  rw [←Real.rpow_add (by linarith : 0 < (scale X:ℝ))]
  norm_num

open GapTwo.Quad in
theorem factor {X n : ℕ} (b : ∀ m, pass (Quad.cut X) m → (Y X:ℝ)^(0.218:ℝ) < m.minFac)
    (hn : 2 ≤ n) (y : n ≤ Y X) (z : pass (Quad.cut X) n) (c : cardFactors n = 4) :
    ∃ u ∈ group X, 0 < u ∧ ∃ t : ℕ, t.Prime ∧ u*t = n := by
  obtain ⟨q,r,s,t,pq,pr,ps,pt,f,g,j,m,d⟩ := extract4 hn c
  have i : 0.218 < atLog X q := (lt_log pq.pos).mpr (m.symm ▸ b n z)
  have qr := increasing (X:=X) pq.pos f
  have rs := increasing (X:=X) pr.pos g
  have st := increasing (X:=X) ps.pos j
  have v := Nat.mul_pos (Nat.mul_pos pq.pos pr.pos) ps.pos
  have mass : atLog X q + atLog X r + atLog X s + atLog X t ≤ 1 := by
    rw [←mass_pair pq.pos pr.pos,←mass_pair (Nat.mul_pos pq.pos pr.pos) ps.pos,
      ←mass_pair v pt.pos,Triple.log_le (Nat.mul_pos v pt.pos),Real.rpow_one,d]
    exact_mod_cast y
  have a1 : q ∈ band X 0.218 0.25 :=
    band_mem.mpr ⟨pq,i,by linarith only [mass,qr,rs,st]⟩
  have a2 : r ∈ band X 0.218 0.261 :=
    band_mem.mpr ⟨pr,i.trans_le qr,by linarith only [mass,i,rs,st]⟩
  have a3 : s ∈ band X 0.218 0.282 :=
    band_mem.mpr ⟨ps,(i.trans_le qr).trans_le rs,by linarith only [mass,i,qr,st]⟩
  have a4 : atLog X (q*r*s) ≤ 3/4 := by
    rw [mass_pair (Nat.mul_pos pq.pos pr.pos) ps.pos,mass_pair pq.pos pr.pos]
    linarith only [mass,qr,rs,st]
  have a5 : q*r*s ∈ group X :=
    mem_filter.mpr ⟨mem_image.mpr ⟨(q,r,s),mem_product.mpr
      ⟨a1,mem_product.mpr ⟨a2,a3⟩⟩,rfl⟩,a4⟩
  exact ⟨_,a5,v,t,pt,d⟩

theorem cover (k : ℕ) : Packet.covered (spill k) (blocks k) := by
  filter_upwards [Quad.big_min,short k] with X b a
  constructor
  · intro p h
    obtain ⟨_,_,w⟩ := mem_biUnion.mp (mem_filter.mp h).1
    exact (mem_filter.mp w).1
  intro p h
  obtain ⟨w,r⟩ := mem_filter.mp h
  obtain ⟨Q,i,g⟩ := mem_biUnion.mp w
  obtain ⟨j,d,z⟩ := mem_filter.mp g
  obtain ⟨x,y⟩ := mem_Ioc.mp (mem_filter.mp j).1
  obtain ⟨l,_,e⟩ := good i
  have f := Cof.long l (a Q i).2 x
  have t : (p+2)/Q ≤ Y X := (Nat.div_le_self _ _).trans (by unfold Y; omega)
  have v := (Miss.quotient f t (b _ z)).2
  have o := cardFactors_mul l.ne' (show (p+2)/Q ≠ 0 by omega)
  rw [Nat.mul_div_cancel' d,e] at o
  obtain ⟨u,m,s,t,pr,bq⟩ := factor b f t z (by omega)
  have eq : (Q*u)*t = p+2 := by rw [mul_assoc,bq,Nat.mul_div_cancel' d]
  exact ⟨Q*u,mem_image.mpr ⟨(Q,u),mem_product.mpr ⟨i,m⟩,rfl⟩,t,
    (slice_iff (Nat.mul_pos l s)).mpr ⟨by omega,by omega,pr⟩,eq⟩

theorem remainder {k : ℕ} (p : 0 < k) : ∀ᶠ X : ℕ in atTop,
    ((combined k X).card:ℝ) ≤ (spill k X).card + ((survivors k X).card:ℝ) := by
  filter_upwards [Moving.capture p] with X c
  have h : combined k X ⊆ spill k X ∪ survivors k X := by
    intro n m
    by_cases g : k+3 < cardFactors (n+2)
    · exact mem_union_left _ (mem_filter.mpr ⟨m,g⟩)
    obtain ⟨Q,i,b⟩ := mem_biUnion.mp m
    obtain ⟨v,u,rfl⟩ := mem_image.mp i
    obtain ⟨a,d,_⟩ := mem_filter.mp (c v (tuples_sub u) b)
    exact mem_union_right _ (mem_filter.mpr ⟨a,by omega,by omega⟩)
  exact_mod_cast (card_le_card h).trans (card_union_le _ _)

#print axioms prepared
#print axioms cover
#print axioms remainder
end
end GapTwo.Pool

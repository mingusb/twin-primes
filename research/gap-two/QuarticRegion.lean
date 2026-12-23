import QuarticMesh

namespace GapTwo.Quartic
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open Strip.Survivor.Ordinary
open Strip.Triple (Y yp yl y_top)
open Wu2004MeanValue MathlibNt.SieveTheory.LinearSieve
open GapTwo.Screen
open GapTwo.Linear (rad baseSet kept)
open Strip.Triple (atLog)
noncomputable section

variable {X n p q : ℕ} {a k : ℝ}

def regionRows (a : ℝ) (X : ℕ) := (Clump.rows 3 X).filter fun m : ℕ =>
  (∀ q : ℕ, q ∈ m.primeFactors → rad X (4+a) < (q:ℝ)) ∧
  (m:ℝ) ≤ (Y X:ℝ)^((3+a)/(4+a))

def candidates (a : ℝ) (X : ℕ) := (kept X (4+a)).filter fun p => cardFactors (p+2)=4

def clean (a : ℝ) (X : ℕ) := (candidates a X).filter fun p => Squarefree (p+2)

theorem volume_le {U : ℕ} (t : 0 < a) (h : a ≤ 1) (b : edge U 8 ≤ rad X (4+a))
    (c : (Y X:ℝ)^((3+a)/(4+a)) ≤ (Y U:ℝ)^(Clump.endpt (mesh a) 3 depth)) :
    ∑ m ∈ regionRows a X, 1/(m:ℝ) ≤ Clump.mass U (mesh a) 3 depth := by
  unfold Clump.mass Clump.volume
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro m u
  obtain ⟨r,f,g⟩ := mem_filter.mp u
  obtain ⟨y,s,_,z,_⟩ := mem_filter.mp r
  have l : 0 < m := (mem_Icc.mp y).1
  have d : (m:ℝ) ≤ Y U :=
    ((g.trans c).trans (Real.rpow_le_rpow_of_exponent_le (yp U).le
      (room t h).2.1)).trans_eq (rpow_one _)
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨l,Nat.cast_le.mp d⟩,s,fun q i => b.trans_lt (f _ i),
    z,(Triple.log_le l).mpr (g.trans c)⟩

theorem above_real (x : 2 ≤ X) (b : p ∈ kept X k) (m : q ∈ (p+2).primeFactors) :
    rad X k < (q:ℝ) := by
  obtain ⟨a,u⟩ := mem_filter.mp b
  have h : Tail.Good (baseSet X k) := Chen.good X _
  have v := (mem_Ioc.mp (mem_filter.mp a).1).1
  have o : Odd (p+2) := ((mem_filter.mp a).2.odd_of_ne_two (by omega)).add_even (by decide)
  obtain ⟨r,d,_⟩ := Nat.mem_primeFactors.mp m
  have e : 3 ≤ q := by
    have := r.two_le
    obtain ⟨i,g⟩ := o.of_dvd_nat d
    omega
  by_contra! l
  have j : q ∈ baseSet X k := (Barrier.head_iff (Chen.ep X _).le).mpr ⟨e,l,r⟩
  have w : Tail.hit (baseSet X k) (p+2) = ∅ := (Screen.allowed h _).mp u
  exact notMem_empty q (w ▸ (show q ∈ Tail.hit (baseSet X k) (p+2) from mem_filter.mpr ⟨j,d⟩))

theorem sub (t : 0 < a) (h : a ≤ 1) (X : ℕ) : clean a X ⊆ Clump.good 3 X := by
  intro p u
  obtain ⟨v,s⟩ := mem_filter.mp u
  obtain ⟨k,r⟩ := mem_filter.mp v
  have f := include_rough X (by linarith : 0 < 4+a) (by push_cast;linarith : 4+a ≤ (8:ℕ)) k
  exact mem_filter.mpr ⟨f,s,r⟩

theorem covered (t : 0 < a) (h : a ≤ 1) (x : 2 ≤ X)
    (u : p ∈ clean a X) (m : q ∈ (p+2).primeFactors) :
    (p+2)/q ∈ regionRows a X ∧ q ∈ Clump.matched X ((p+2)/q) := by
  obtain ⟨i,v⟩ := Clump.contained x (sub t h X u) q m
  have j := (mem_filter.mp (mem_filter.mp u).1).1
  have d := (Nat.mem_primeFactors.mp m).2.1
  have b : 0 < (p+2)/q := (mem_Icc.mp (mem_filter.mp i).1).1
  refine ⟨mem_filter.mpr ⟨i,fun _ e =>
    above_real x j (Nat.primeFactors_mono (Nat.div_dvd_of_dvd d) (by omega) e),?_⟩,v⟩
  rw [←Triple.log_le b]
  have g := (sub t h X u)
  have z : p+2 ≤ Y X := (neighbor x (mem_filter.mp g).1).1
  have w : atLog X (p+2) ≤ 1 := by
    rw [Triple.log_le (by omega),Real.rpow_one]
    exact_mod_cast z
  have r := (Nat.mem_primeFactors.mp m).1.pos
  have y := (Triple.lt_log r).mpr (above_real x j m)
  have e := Triple.mass_pair (X:=X) r b
  rw [Nat.mul_div_cancel' d] at e
  rw [show (3+a)/(4+a) = 1-1/(4+a) by field_simp;ring]
  linarith only [e,w,y]

#print axioms volume_le
#print axioms above_real
#print axioms sub
#print axioms covered
end
end GapTwo.Quartic

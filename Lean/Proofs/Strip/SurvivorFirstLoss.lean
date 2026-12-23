module
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Strip.SurvivorBarrier
public import Strip.Mass

@[expose] public section


/-! Summing the first obstruction over the largest prime q. For
X^(1/8) < q ≤ X^(3/11), the second prime r has to satisfy qr³ ≤ √X.
The Boolean averaging bound then costs at least V((√X/q)^(1/3))/q. -/
namespace Strip.Survivor.Barrier
open Finset Real Filter Classical
open MathlibNt.SieveTheory.MertensTheorem
noncomputable section

def head (z : ℝ) := (Icc 3 ⌊z⌋₊).filter Nat.Prime
def W (z : ℝ) := V (head z)
def width (t : ℝ) := (1/2-t)/3
def y (X q : ℕ) := (X:ℝ) ^ width (log q/log X)
def band (X : ℕ) := (Ioc (rpowFloor X (1/8)) (rpowFloor X (3/11))).filter Nat.Prime
def A (X : ℕ) := head ((X:ℝ)^(1/8:ℝ))

variable {P U : Finset ℕ} {q r X : ℕ} {D : Finset ℕ → ℝ}

theorem head_iff {z : ℝ} (h : 0 ≤ z) :
    r ∈ head z ↔ 3 ≤ r ∧ (r:ℝ) ≤ z ∧ r.Prime := by
  rw [head,mem_filter,mem_Icc,Nat.le_floor_iff h,and_assoc]

theorem band_iff : q ∈ band X ↔
    (X:ℝ)^(1/8:ℝ) < q ∧ (q:ℝ) ≤ (X:ℝ)^(3/11:ℝ) ∧ q.Prime := by
  rw [band,mem_filter,mem_Ioc_rpowFloor_iff,and_assoc]

theorem range {X q : ℕ} (x : 1 < X) (m : q ∈ band X) :
    1/8 < log q/log X ∧ log q/log X ≤ 3/11 := by
  obtain ⟨lo,hi,pr⟩ := band_iff.mp m
  have xp : (1:ℝ) < X := by exact_mod_cast x
  have up : (0:ℝ) < X := by linarith
  have l := Real.log_pos xp
  have a := Real.log_lt_log (by positivity) lo
  have b := Real.log_le_log (Nat.cast_pos.mpr pr.pos) hi
  rw [Real.log_rpow up] at a b
  exact ⟨(lt_div_iff₀ l).mpr a,(div_le_iff₀ l).mpr b⟩

theorem LE (x : 1 < X) (m : q ∈ band X) :
    (X:ℝ)^width (3/11) ≤ y X q ∧ y X q ≤ (X:ℝ)^(1/8:ℝ) := by
  have xp : (1:ℝ) ≤ X := by exact_mod_cast x.le
  obtain ⟨lo,hi⟩ := range x m
  constructor <;> apply Real.rpow_le_rpow_of_exponent_le xp <;> unfold width <;> linarith

theorem cut (x : 1 < X) (m : q ∈ band X) (p : 3 ≤ r) (pr : r.Prime)
    (bad : r ∉ head (y X q)) : (X:ℝ)^(1/2:ℝ) < (q:ℝ) * (r:ℝ)^3 := by
  have xp : (1:ℝ) < X := by exact_mod_cast x
  have up : (0:ℝ) < X := by linarith
  have qp : (0:ℝ) < q := Nat.cast_pos.mpr (band_iff.mp m).2.2.pos
  have yp : 0 < y X q := Real.rpow_pos_of_pos up _
  have lt : y X q < r := lt_of_not_ge fun le => bad ((head_iff yp.le).mpr ⟨p,le,pr⟩)
  have e : (q:ℝ) * (y X q)^3 = (X:ℝ)^(1/2:ℝ) := by
    unfold y
    conv_lhs => lhs; rw [←Real.rpow_logb up xp.ne' qp]
    rw [←Real.rpow_mul_natCast up.le,←Real.rpow_add up,Real.logb,width]
    congr 1
    push_cast
    ring
  exact e.symm.trans_lt (mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ lt yp.le (by decide : (3:ℕ) ≠ 0)) qp)

theorem lower3 (m : r ∈ small X) : 3 ≤ r := (mem_Icc.mp (mem_filter.mp m).1).1

theorem contained (x : 1 < X) (h : 2 ≤ (X:ℝ)^(1/8:ℝ)) :
    A X ∪ band X = head ((X:ℝ)^(3/11:ℝ)) := by
  ext q
  have xp : (1:ℝ) ≤ X := by exact_mod_cast x.le
  have le := Real.rpow_le_rpow_of_exponent_le xp (by norm_num : (1:ℝ)/8 ≤ 3/11)
  rw [mem_union,A,head_iff (by positivity),band_iff,head_iff (by positivity)]
  constructor
  · rintro (⟨p,a,b⟩|⟨p,a,b⟩)
    · exact ⟨p,a.trans le,b⟩
    · have g : 2 < q := by exact_mod_cast h.trans_lt p
      exact ⟨g,a,b⟩
  · rintro ⟨p,a,b⟩
    rcases le_or_gt (q:ℝ) ((X:ℝ)^(1/8:ℝ)) with u|u
    · exact Or.inl ⟨p,u,b⟩
    · exact Or.inr ⟨u,a,b⟩

theorem included (x : 1 < X) : head ((X:ℝ)^(3/11:ℝ)) ⊆ small X := by
  have xp : (1:ℝ) ≤ X := by exact_mod_cast x.le
  intro q m
  obtain ⟨p,l,pr⟩ := (head_iff (by positivity)).mp m
  have qx : (q:ℝ) ≤ X := by
    apply l.trans
    simpa using Real.rpow_le_rpow_of_exponent_le xp (by norm_num : (3:ℝ)/11 ≤ 1)
  have a : q ≤ X := by exact_mod_cast qx
  have pow := pow_le_pow_left₀ (Nat.cast_nonneg q) l 11
  rw [←Real.rpow_mul_natCast (by positivity),
    show 3/11 * ((11:ℕ):ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast] at pow
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨p,by omega⟩,pr,
    (show q^11 ≤ X^3 by exact_mod_cast pow).trans (Nat.pow_le_pow_left (by omega) _)⟩

theorem charge (x : 1 < X) (h : ∀ t, D t ≤ (X:ℝ)^(1/2:ℝ))
    (all : A X ∪ band X ⊆ small X) (sub : U ⊆ band X) :
    value X D (A X ∪ U) ≤ value X D (A X) - ∑ q ∈ U, 1/(q:ℝ) * W (y X q) := by
  induction U using induction_on_max with
  | empty => simp
  | insert q U l ih =>
    have ne : q ∉ U := fun e => (l q e).false
    have qin := sub (mem_insert_self _ _)
    have s : U ⊆ band X := fun _ m => sub (mem_insert_of_mem m)
    have part : A X ∪ U ⊆ small X := Subset.trans (union_subset_union (Subset.refl _) s) all
    have big : ∀ r ∈ A X ∪ U, r < q := by
      intro r m
      rcases mem_union.mp m with a|u
      · have low := ((head_iff (by positivity)).mp a).2.1
        exact_mod_cast low.trans_lt (band_iff.mp qin).1
      · exact l _ u
    have t : head (y X q) ⊆ A X ∪ U := by
      intro r a
      obtain ⟨p,le,pr⟩ := (head_iff (by unfold y; positivity)).mp a
      exact mem_union_left _ ((head_iff (by positivity)).mpr ⟨p,le.trans (LE x qin).2,pr⟩)
    have sq := step h (fun _ m => lower3 (part m)) (lower3 (all (mem_union_right _ qin)))
      big t (fun r mr => cut x qin (lower3 (part mr)) (mem_filter.mp (part mr)).2.1)
    rw [union_insert,sum_insert ne]
    unfold W
    unfold W at ih
    linarith only [sq,ih s]

theorem monotone (h : ∀ t, D t ≤ (X:ℝ)^(1/2:ℝ)) (sub : P ⊆ small X)
    (sub' : U ⊆ small X) (sep : ∀ p ∈ P, ∀ q ∈ U, p < q) :
    value X D (P ∪ U) ≤ value X D P := by
  induction U using induction_on_max with
  | empty => simp
  | insert q U l ih =>
    have s : U ⊆ small X := fun _ m => sub' (mem_insert_of_mem m)
    have a : ∀ p ∈ P, ∀ r ∈ U, p < r := fun _ m _ b => sep _ m _ (mem_insert_of_mem b)
    have big : ∀ p ∈ P ∪ U, p < q := by
      intro p m
      rcases mem_union.mp m with u|u
      · exact sep p u _ (mem_insert_self _ _)
      · exact l p u
    have pp : ∀ p ∈ P ∪ U, 3 ≤ p := fun _ m => lower3 (union_subset sub s m)
    have sq := step h pp (lower3 (sub' (mem_insert_self _ _))) big (Subset.refl _)
      (fun _ mr n => False.elim (n mr))
    rw [union_insert]
    exact sq.trans ((sub_le_self _ (mul_nonneg (by positivity) (V_pos pp))).trans (ih s a))

theorem first_loss (x : 1 < X) (p : 2 ≤ (X:ℝ)^(1/8:ℝ))
    (h : ∀ t, D t ≤ (X:ℝ)^(1/2:ℝ)) :
    density X D ≤ W ((X:ℝ)^(1/8:ℝ)) - ∑ q ∈ band X, 1/(q:ℝ) * W (y X q) := by
  have s := included x
  have sep : ∀ p ∈ head ((X:ℝ)^(3/11:ℝ)),
      ∀ q ∈ small X \ head ((X:ℝ)^(3/11:ℝ)), p < q := by
    intro r m q mq
    obtain ⟨a,b⟩ := mem_sdiff.mp mq
    by_contra bad
    have le : (q:ℝ) ≤ r := by exact_mod_cast le_of_not_gt bad
    exact b ((head_iff (by positivity)).mpr ⟨lower3 a,
      le.trans ((head_iff (by positivity)).mp m).2.1,(mem_filter.mp a).2.1⟩)
  have u := monotone h s sdiff_subset sep
  rw [union_sdiff_of_subset s,←contained x p] at u
  have full : A X ∪ band X ⊆ small X := (contained x p).subset.trans s
  rw [signed_density]
  exact u.trans ((charge x h full (Subset.refl _)).trans
    (sub_le_sub_right (start X D (P:=A X) (fun _ m => lower3 (full (mem_union_left _ m)))) _))

#print axioms first_loss
end
end Strip.Survivor.Barrier

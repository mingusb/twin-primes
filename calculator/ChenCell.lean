import ChenChambers

/-! From the two integer rounding directions to a genuine pointwise
minorant of the integral in each retained cube. -/
namespace Calculator.ChenBridge.Chambers
open Calculator.ChenGrid Decode Products
noncomputable section

variable {a : Bool} {i j k : ℕ} {t u v : ℝ}

def start (a : Bool) (i j k : ℕ) :=
  (ceiling a i j k * unit + 8*k - 1) / (8*k)

def width (a : Bool) (i j k : ℕ) :=
  ChenGrid.gain 896 i j k a * unit / (8*(k+1))

theorem start_ge (ix : Index a i j k) (b : Box i j k t u v) :
    residue a t u v / v ≤ point (start a i j k) := by
  have kp : (0:ℝ) < k := Nat.cast_pos.mpr ix.pos
  calc
    _ ≤ (ceiling a i j k:ℝ)/7168 / ((k:ℝ)/896) :=
      div_le_div₀ (by positivity) (above ix b) (by positivity)
        ((div_le_iff₀' (by norm_num : (0:ℝ) < 896)).mpr b.v0.le)
    _ = (ceiling a i j k * unit:ℕ) / ((8*k:ℕ):ℝ) / (unit:ℝ) := by
      push_cast
      have h := up.ne'
      field_simp
      ring
    _ ≤ _ := div_le_div_of_nonneg_right
        (upper_round _ _ (Nat.mul_pos (by decide) ix.pos)) up.le

theorem width_le (ix : Index a i j k) (b : Box i j k t u v) :
    point (width a i j k) ≤ increment a i j k / v := by
  have vp := (inside ix b).1
  unfold width point
  refine (div_le_div_of_nonneg_right (lower_round _ _ (by positivity)) up.le).trans ?_
  calc
    _ = increment a i j k / (((k:ℝ)+1)/896) := by
      unfold increment
      push_cast
      have h := up.ne'
      field_simp
      ring
    _ ≤ _ := div_le_div₀ (by unfold increment; positivity) le_rfl vp
        ((le_div_iff₀' (by norm_num : (0:ℝ) < 896)).mpr b.v1.le)

def dropAt (F : ℝ → ℝ) (a : Bool) (d t u v : ℝ) :=
  F (residue a t u v / v) - F ((residue a t u v + d)/v)

theorem drop_ge {F : ℝ → ℝ} (rule : Decay.Law F)
    (ix : Index a i j k) (b : Box i j k t u v) :
    credit (reduction (start a i j k) (width a i j k)) ≤
      dropAt F a (increment a i j k) t u v := by
  have geom := inside ix b
  unfold dropAt
  rw [add_div]
  exact certified rule ((one_le_div geom.1).mpr (enough geom).le) (start_ge ix b) (width_le ix b)

def density (F : ℝ → ℝ) (a : Bool) (d t u v : ℝ) :=
  dropAt F a d t u v / (t*u*v*v)

def factor (i j k : ℕ) := (i+1)*(j+1)*(k+1)*(k+1)

theorem weight_le (ix : Index a i j k) (b : Box i j k t u v) :
    t*u*v*v ≤ (factor i j k:ℝ)/896^4 := by
  obtain ⟨p,q,r,_⟩ := inside ix b
  have h1 : t ≤ ((i:ℝ)+1)/896 := (le_div_iff₀' (by norm_num : (0:ℝ)<896)).mpr b.t1.le
  have h2 : u ≤ ((j:ℝ)+1)/896 := (le_div_iff₀' (by norm_num : (0:ℝ)<896)).mpr b.u1.le
  have h3 : v ≤ ((k:ℝ)+1)/896 := (le_div_iff₀' (by norm_num : (0:ℝ)<896)).mpr b.v1.le
  have pu := p.trans q
  have pt := pu.trans r
  calc
    _ ≤ (((i:ℝ)+1)/896)*(((j:ℝ)+1)/896)*(((k:ℝ)+1)/896)*(((k:ℝ)+1)/896) := by
      gcongr
    _ = _ := by unfold factor; push_cast; ring

theorem final_round (w : ℕ) (hp : 0 < t*u*v*v)
    (h : t*u*v*v ≤ (factor i j k:ℝ)/896^4) :
    credit (w*896/factor i j k) * (896:ℝ)^3 ≤ credit w / (t*u*v*v) := by
  have pos : 0 < factor i j k := by unfold factor; positivity
  have fp : (0:ℝ) < factor i j k := Nat.cast_pos.mpr pos
  have r := div_le_div_of_nonneg_right (lower_round (w*896) _ pos) sp.le
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right r (by norm_num : (0:ℝ) ≤ 896^3)
    _ = credit w / ((factor i j k:ℝ)/896^4) := by
      unfold credit
      have hs := sp.ne'
      push_cast
      field_simp
    _ ≤ _ := div_le_div₀ (div_nonneg (Nat.cast_nonneg w) sp.le) le_rfl hp h

theorem pointwise {F : ℝ → ℝ} (rule : Decay.Law F)
    (ix : Index a i j k) (b : Box i j k t u v) :
    credit (cell 896 i j k a) * (896:ℝ)^3 ≤ density F a (increment a i j k) t u v := by
  obtain ⟨p,q,r,_⟩ := inside ix b
  have pu := p.trans q
  have pt := pu.trans r
  have hp : 0 < t*u*v*v := by positivity
  exact (final_round (reduction (start a i j k) (width a i j k)) hp
    (weight_le ix b)).trans (div_le_div_of_nonneg_right (drop_ge rule ix b) hp.le)

theorem no_step (s : ℕ) : reduction s 0 = 0 := by
  unfold reduction
  simp only [Nat.add_zero]
  rw [Nat.sub_eq_zero_of_le (min_le_left _ _),
    Nat.sub_eq_zero_of_le ((min_le_left _ _).trans (le_max_left _ _)),
    Nat.sub_eq_zero_of_le ((min_le_left _ _).trans (le_max_left _ _))]
  simp

theorem positive_step (h : 0 < cell 896 i j k a) : 0 < ChenGrid.gain 896 i j k a := by
  by_contra! n
  simp [cell,Nat.eq_zero_of_le_zero n,no_step] at h

#print axioms pointwise
#print axioms positive_step

end
end Calculator.ChenBridge.Chambers

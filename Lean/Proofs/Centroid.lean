module
public import ConeMean

@[expose] public section


namespace Calculator.Cone
open MeasureTheory Set
noncomputable section
set_option maxHeartbeats 1200000


variable {n k : ℕ}
def bary (x : V n) : V (n+1) := put (1-∑ j, x j) x
def avg (g : V (n+1)) := (∑ i, g i)/(n+1:ℝ)
def mix (g : V (n+1)) (x : V n) := ∑ i, bary x i*g i
def vector (g : Fin (n+1) → V k) (x : V n) : V k := fun j => mix (fun i => g i j) x
def centre (g : Fin (n+1) → V k) : V k := fun j => avg (fun i => g i j)

theorem weights (x : V n) : ∑ i, bary x i = 1 := by
  simp [bary,put,Fin.sum_univ_succ]
theorem weights_pos {x : V n} (h : x ∈ base n 1) (i : Fin (n+1)) : 0 < bary x i := by
  cases i using Fin.cases with
  | zero => simpa only [bary,put,Fin.cons_zero] using sub_pos.mpr h.2
  | succ i => simpa only [bary,put,Fin.cons_succ] using h.1 i

theorem mix_eq (g : V (n+1)) (x : V n) :
    mix g x = linear (g 0) (fun j => g j.succ-g 0) x := by
  simp only [linear,mix,bary,put,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,sub_mul,
    Finset.sum_sub_distrib,Finset.sum_mul,one_mul]
  rw [show (∑ i, x i*g i.succ) = (∑ i, g i.succ*x i) from
    Finset.sum_congr rfl (fun _ _ => mul_comm _ _)]
  rw [show (∑ i, x i*g 0) = (∑ i, g 0*x i) from
    Finset.sum_congr rfl (fun _ _ => mul_comm _ _)]
  ring

theorem integrate_mix (g : V (n+1)) :
    (∫ x in base n 1, mix g x) = avg g/(n.factorial:ℝ) := by
  simp only [mix_eq]
  rw [mean n _ _ 1 (by norm_num)]
  simp only [avg,Fin.sum_univ_succ g,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  ring

theorem centre_pos {g : Fin (n+1) → V k} (p : ∀ i j, 0 < g i j) (j : Fin k) :
    0 < centre g j :=
  div_pos (Finset.sum_pos (fun i _ => p i j) Finset.univ_nonempty) (by positivity)

theorem vector_pos {g : Fin (n+1) → V k} (p : ∀ i j, 0 < g i j)
    {x : V n} (h : x ∈ base n 1) (j : Fin k) : 0 < vector g x j :=
  Finset.sum_pos (fun i _ => mul_pos (weights_pos h i) (p i j)) Finset.univ_nonempty

def value (v : V k) : ℝ := 1/(∏ i, v i)
def planar (m v : V k) : ℝ := value m * (1 + (k:ℝ) - ∑ i, v i/m i)

theorem tangency {v m : V k} (hv : ∀ i, 0 < v i) (hm : ∀ i, 0 < m i) :
    planar m v ≤ value v := by
  have mp : 0 < ∏ i, m i := Finset.prod_pos fun i _ => hm i
  have vp : 0 < ∏ i, v i := Finset.prod_pos fun i _ => hv i
  have a := Real.log_le_sub_one_of_pos (div_pos mp vp)
  rw [Real.log_div mp.ne' vp.ne',Real.log_prod (fun i _ => (hm i).ne'),
    Real.log_prod (fun i _ => (hv i).ne')] at a
  have b := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Real.log_le_sub_one_of_pos (div_pos (hv i) (hm i))
  simp only [Real.log_div (hv _).ne' (hm _).ne',Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at b
  have h : 1+(k:ℝ) - ∑ i, v i/m i ≤ (∏ i, m i)/(∏ i, v i) := by linarith
  apply (mul_le_mul_of_nonneg_left h (by unfold value; positivity : 0 ≤ value m)).trans
  unfold value
  field_simp
  exact le_rfl

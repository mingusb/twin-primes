import ScreenRotatedTest

namespace GapTwo.Screen
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror
noncomputable section

/-- q = stride. Of the 2m+q angles omit the q angles of the
smaller, equally spaced grid. -/
structure Stride (m : ℕ) where
  good : 0 < m
  q : ℕ
  pos : 0 < q
  factor : q ∣ 2*m

variable {m : ℕ} (s : Stride m)
namespace Stride

def len := 2*m+s.q
def gap := 2*m/s.q+1
def cutOut := (range s.len).filter fun a => s.gap ∣ a
def chosen := (range s.len).filter fun a => ¬s.gap ∣ a
def reps := s.chosen.filter fun a => 2*a < s.len
def fine := s.q / (2*(m:ℝ))

theorem split : s.gap*s.q = s.len := by
  rw [gap,len,Nat.succ_mul,Nat.div_mul_cancel s.factor]

theorem len_pos : 0 < s.len := by have := s.pos; unfold len;omega
theorem gap_pos : 0 < s.gap := Nat.succ_pos _

theorem cut_eq : s.cutOut = (range s.q).image (s.gap * ·) := by
  ext i
  rw [cutOut,mem_filter,mem_range,mem_image]
  constructor
  · rintro ⟨l,j,b⟩
    refine ⟨j,mem_range.mpr ((Nat.mul_lt_mul_left s.gap_pos).mp ?_),b.symm⟩
    rwa [s.split,←b]
  rintro ⟨j,t,rfl⟩
  rw [←s.split]
  exact ⟨(Nat.mul_lt_mul_left s.gap_pos).mpr (mem_range.mp t),dvd_mul_right _ _⟩

theorem middle (i : ℕ) (t : 2*i=s.len) : s.gap ∣ i := by
  have n := s.split
  have g : 2*(i-m) = s.q := by unfold len at *;omega
  refine ⟨i-m,Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ?_⟩
  rw [mul_left_comm 2 s.gap,g,n,t]

theorem reflect {i : ℕ} (a : i ∈ s.chosen) : s.len-i ∈ s.chosen := by
  rw [chosen,mem_filter,mem_range] at a ⊢
  have u : 0 < i := Nat.pos_of_ne_zero fun z => a.2 (z ▸ dvd_zero _)
  exact ⟨by omega,mt (Nat.dvd_sub_iff_right a.1.le (show s.gap ∣ s.len from
    ⟨s.q,s.split.symm⟩)).mp a.2⟩

theorem twice (f : ℕ → ℝ) (w : ∀ i < s.len, f (s.len-i) = f i) :
    ∑ i ∈ s.chosen, f i = 2*∑ i ∈ s.reps, f i := by
  rw [←sum_filter_add_sum_filter_not s.chosen (fun a => 2*a < s.len),two_mul,reps]
  congr 1
  refine sum_bij' (fun i _ => s.len-i) (fun i _ => s.len-i) ?_ ?_ ?_ ?_ ?_
  · intro i a
    obtain ⟨g,b⟩ := mem_filter.mp a
    have c := (mem_filter.mp g).2
    have n := mt (s.middle i) c
    have l := mem_range.mp (mem_filter.mp g).1
    exact mem_filter.mpr ⟨s.reflect g,by omega⟩
  · intro i a
    obtain ⟨g,b⟩ := mem_filter.mp a
    exact mem_filter.mpr ⟨s.reflect g,by omega⟩
  · intro i a
    exact Nat.sub_sub_self (mem_range.mp (mem_filter.mp (mem_filter.mp a).1).1).le
  · intro i a
    exact Nat.sub_sub_self (mem_range.mp (mem_filter.mp (mem_filter.mp a).1).1).le
  · intro i a
    exact (w i (mem_range.mp (mem_filter.mp (mem_filter.mp a).1).1)).symm

theorem size : s.reps.card = m := by
  have e := s.twice (fun _ => 1) (fun _ _ => rfl)
  have g := card_filter_add_card_filter_not (s:=range s.len) (fun i => s.gap ∣ i)
  rw [←cutOut,←chosen,s.cut_eq,card_image_of_injective _
    (fun _ _ h => Nat.eq_of_mul_eq_mul_left s.gap_pos h),card_range,card_range,len] at g
  simp only [sum_const,nsmul_eq_mul,mul_one] at e
  have t : s.chosen.card = 2*s.reps.card := by exact_mod_cast e
  omega

end Stride

#print axioms Stride.split
#print axioms Stride.cut_eq
#print axioms Stride.reflect
#print axioms Stride.twice
#print axioms Stride.size
end
end GapTwo.Screen

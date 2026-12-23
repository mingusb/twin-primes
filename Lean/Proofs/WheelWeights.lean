module
public import PrimeCertified

@[expose] public section


namespace PrimeWindows.Brun.Pole.Gu
open Real Set MeasureTheory Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600

namespace Wheel

def good (p : ℕ) := 7 < p ∧ Nat.Prime p

def ok (s : Finset ℕ) := ∀ p ∈ s, good p

theorem clean {p : ℕ} (hp : good p) : p.Coprime 210 := by
  rw [hp.2.coprime_iff_not_dvd]
  have a : 7 < p := hp.1
  have h : ∀ i < 211, 7 < i → ¬ i ∣ 210 ∨ ¬ Nat.Prime i := by decide
  intro hd
  exact ((h p (Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)) a).resolve_left (not_not.mpr hd)) hp.2

theorem outside {p n : ℕ} (hn : n.Coprime 210) (hp : Nat.Prime p)
    (hd : p ∣ n) : good p := by
  have h := hp.coprime_iff_not_dvd.mp (hn.coprime_dvd_left hd)
  have j : ∀ i < 8, Nat.Prime i → i ∣ 210 := by decide
  exact ⟨by by_contra! w; exact h (j p (by omega) hp),hp⟩

theorem nz {n : ℕ} (hn : n.Coprime 210) : 0 < n := by
  by_contra! a
  have : n = 0 := by omega
  rw [this] at hn
  exact (by decide : ¬Nat.Coprime 0 210) hn

def boost (p n : ℕ) : ℝ :=
  if p ∣ n then (if p*p ∣ n then 0 else (p:ℝ)/(p-2)) else 1

def w (s : Finset ℕ) (n : ℕ) : ℝ :=
  if n.Coprime 210 then (∏ p ∈ s, boost p n) / (n:ℝ) else 0

def take (m : ℕ) := (range m).filter fun p => 7 < p ∧ Nat.Prime p

theorem okt (m : ℕ) : ok (take m) := fun _ h => (mem_filter.mp h).2

theorem public_bound {s : Finset ℕ} (h : ok s) (n : ℕ) : 0 ≤ w s n ∧ w s n ≤ 1 := by
  unfold w
  split
  · rename_i hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast nz hn
    have b : ∀ p ∈ s, 0 ≤ boost p n ∧ boost p n ≤ (if p ∣ n then (p:ℝ) else 1) := by
      intro p hp
      have h7 : 7 < (p:ℝ) := by exact_mod_cast (h p hp).1
      have h2 : 0 < (p:ℝ)-2 := by linarith
      unfold boost
      split
      · split
        · exact ⟨le_rfl,by positivity⟩
        exact ⟨by positivity,(div_le_iff₀ h2).mpr (by nlinarith)⟩
      norm_num
    have a : 0 ≤ ∏ p ∈ s, boost p n := prod_nonneg fun p hp => (b p hp).1
    refine ⟨div_nonneg a hn'.le,(div_le_iff₀ hn').mpr ?_⟩
    rw [one_mul]
    refine (Finset.prod_le_prod₀ (fun p hp => (b p hp).1) (fun p hp => (b p hp).2)).trans ?_
    rw [← prod_filter]
    let t := s.filter fun p => p ∣ n
    have sub : t ⊆ n.primeFactors := by
      intro p hp
      obtain ⟨hs,hd⟩ := mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨(h p hs).2,hd,(nz hn).ne'⟩
    have d : (∏ p ∈ t, p) ∣ n :=
      dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ sub) (Nat.prod_primeFactors_dvd n)
    rw [← Nat.cast_prod]
    exact Nat.cast_le.mpr (Nat.le_of_dvd (nz hn) d)
  exact ⟨le_rfl,zero_le_one⟩

theorem end_value {n m : ℕ} (hn : n < m) {v : ℝ} :
    w (take m) n * exp (-(n:ℝ)/z v) = term v uniform n := by
  classical
  by_cases h : n.Coprime 210
  · have hp := nz h
    have ins : ∀ p ∈ n.primeFactors, p ∈ take m := by
      intro p hmem
      obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hmem
      exact mem_filter.mpr ⟨mem_range.mpr ((Nat.le_of_dvd hp hd).trans_lt hn),outside h pr hd⟩
    have whole : factors n = n.primeFactors := by
      apply filter_true_of_mem
      intro p hi
      exact lt_trans (by decide : 2 < 7) ((okt m) _ (ins p hi)).1
    have cut : ∏ p ∈ take m, boost p n = ∏ p ∈ n.primeFactors, boost p n := by
      symm
      refine prod_subset (show n.primeFactors ⊆ take m from fun p => ins p) ?_
      intro p hd hnot
      have nd : ¬p ∣ n := fun d => hnot (Nat.mem_primeFactors.mpr ⟨(okt m p hd).2,d,hp.ne'⟩)
      simp [boost,nd]
    unfold w term base factorsOf
    rw [ite_eq_left h,cut]
    by_cases sq : Squarefree n
    · rw [ite_eq_left ⟨sq,h⟩]
      have fact : ∏ p ∈ n.primeFactors, boost p n = (n:ℝ)*value uniform n := by
        unfold value
        rw [whole]
        calc
          _ = ∏ p ∈ n.primeFactors, (p:ℝ)*uniform p := by
            refine prod_congr rfl ?_
            intro p hd
            obtain ⟨pr,pa,_⟩ := Nat.mem_primeFactors.mp hd
            simp [boost,pa,Nat.squarefree_iff_prime_squarefree.mp sq p pr,uniform,kappa,
              div_eq_mul_inv]
          _ = _ := by rw [prod_mul_distrib,← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree sq]
      rw [fact,mul_div_cancel_left₀ _ (show (n:ℝ) ≠ 0 by positivity),mul_comm]
    · rw [ite_eq_right (by tauto)]
      rw [Nat.squarefree_iff_prime_squarefree] at sq
      push Not at sq
      obtain ⟨p,pr,pp⟩ := sq
      have hd := dvd_trans (dvd_mul_right p p) pp
      have hi := Nat.mem_primeFactors.mpr ⟨pr,hd,hp.ne'⟩
      rw [prod_eq_zero hi (by simp [boost,hd,pp]),zero_div,zero_mul,zero_mul]
  simp [term,base,factorsOf,w,h]

end Wheel

end
end PrimeWindows.Brun.Pole.Gu

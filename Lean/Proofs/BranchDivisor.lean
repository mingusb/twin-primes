module
public import BranchCompile

@[expose] public section


namespace Calculator.Branch
open Real Finset Filter
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 4600

open Switching PrimeWindows PrimeWindows.Triple PrimeWindows.Benchmark
open Calculator.TwinCharge

theorem shifted {g f : ℕ → ℝ} (r : ℕ → Rule) (b s : List ℕ)
    (k : Links g f (s++b)) (h : (s++b).Nodup) (m : ∀ p ∈ s++b, Nat.Prime p) :
    offsets r f b s = f 1*refund r g b s := by
  induction s with
  | nil => simp [offsets,refund]
  | cons p s ih =>
    rw [List.cons_append] at k h m
    have h' := (List.nodup_cons.mp h).2
    have m' : ∀ q ∈ s++b, Nat.Prime q := fun q v => m q (List.mem_cons_of_mem _ v)
    have k' : Links g f (s++b) := fun q v => k q (List.mem_cons_of_mem _ v)
    rw [offsets,refund,ih k' h' m',applied _ _ _ _ (extend_links k h m) h' m',
      k p (List.mem_cons_self ..) 1 (Nat.coprime_one_right _)]
    ring

theorem Tree.realize {g f : ℕ → ℝ} {n : ℕ} {t : Tree} (a : Valid n t)
    (k : Links g f t.all) (e : f 1 = 1) : t.run f = t.net g := by
  have m : ∀ i ∈ t.all, Nat.Prime i := fun _ h => (a.test _ h).1
  have u : ∀ i ∈ t.base, i ∈ t.all := fun _ h => List.mem_append_right _
    (List.mem_append_right _ h)
  have d := (List.nodup_append.mp (List.nodup_append.mp a.once).2.1).2.1
  have k' : Links g f t.base := fun p h => k p (u p h)
  rw [Tree.run,Tree.net,applied _ _ _ _ k' d (fun i h => m i (u i h)),
      shifted _ _ _ k a.once m,e,one_mul,one_mul]

theorem residue_eq {n : ℕ} {t : Tree} (a : Valid n t) :
    t.run (countResidue (n+2)) = t.net (hit n) := by
  refine Tree.realize a ?_ (by simp [countResidue])
  intro p _ d hd
  have m : p*d ∣ n ↔ p ∣ n ∧ d ∣ n := by
    refine ⟨fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
      fun ⟨x,y⟩ => hd.mul_dvd_of_dvd_of_dvd x y⟩
  simp only [countResidue,hit,Nat.add_sub_cancel,m]
  split_ifs <;> simp_all

theorem mean_eq {n : ℕ} {t : Tree} (a : Valid n t) :
    t.run (expected (n+2)) = t.net (primeMean (n+2)) := by
  refine Tree.realize a ?_ (by simp [expected])
  intro p hp d hd
  obtain ⟨r,y,_⟩ := a.test p hp
  have e : (n+2).Coprime p ↔ ¬p ∣ n+2 := Nat.coprime_comm.trans r.coprime_iff_not_dvd
  simp only [expected,primeMean,Nat.coprime_mul_iff_right,e,Nat.totient_mul hd,
    Nat.totient_prime r,density,ite_eq_left y,Nat.cast_mul,Nat.cast_sub r.one_lt.le,Nat.cast_one]
  by_cases w : p ∣ n+2 <;> by_cases b : (n+2).Coprime d <;> simp [w,b,mul_comm]

theorem point {n : ℕ} {t : Tree} (a : Valid n t) :
    t.net (hit n) - t.net (primeMean (n+2)) =
    t.run (fun d => countResidue (n+2) d-expected (n+2) d) := by
  rw [Tree.sub,residue_eq a,mean_eq a]


end
end Calculator.Branch

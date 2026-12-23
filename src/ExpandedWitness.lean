import TableCatalog

/-! Linked-factor witness and a prime control in the very same interval. -/
namespace ShiftTest.Facts.Table
set_option maxRecDepth 8192
set_option synthInstance.maxSize 600
set_option maxHeartbeats 3000000
namespace Expanded

def X : ℕ := 4136497889785294798062556778518
def p : ℕ := 4140828764426926054162751951879
def t : ℕ := 4140828764426926054162751951897

theorem q_prime : Nat.Prime 1438893457561561 := by
  primality (cert := .witnesses [
    .lucas { root := 34, primeFactors := [2, 3, 5, 7, 11, 13, 2239, 5350067] },
    .lucas { root := 3, primeFactors := [2, 3, 373] },
    .lucas { root := 2, primeFactors := [2, 61, 43853] },
    .lucas { root := 2, primeFactors := [2, 19, 577] }])

theorem r_prime : Nat.Prime 2877786915123121 := by
  primality (cert := .witnesses [
    .lucas { root := 101, primeFactors := [2, 3, 5, 7, 11, 13, 2239, 5350067] },
    .lucas { root := 3, primeFactors := [2, 3, 373] },
    .lucas { root := 2, primeFactors := [2, 61, 43853] },
    .lucas { root := 2, primeFactors := [2, 19, 577] }])

theorem start_prime : Nat.Prime 4140828764426926054162751951879 := by
  primality (cert := .witnesses [
    .lucas { root := 19, primeFactors := [2, 257, 1567, 79367, 23139271, 2799403613933] },
    .lucas { root := 3, primeFactors := [2, 3, 29] },
    .lucas { root := 5, primeFactors := [2, 7, 5669] },
    .lucas { root := 3, primeFactors := [2, 13, 109] },
    .lucas { root := 7, primeFactors := [2, 3, 5, 7, 11, 53] },
    .lucas { root := 2, primeFactors := [2, 148303, 4719061] },
    .lucas { root := 3, primeFactors := [2, 3, 7, 11, 107] },
    .lucas { root := 2, primeFactors := [2, 3, 5, 971] }])

theorem twin_start : Nat.Prime 4140828764426926054162751951897 := by
  primality (cert := .witnesses [
    .lucas { root := 5, primeFactors := [2, 31, 41, 73, 887, 4357, 4000309, 360847877219] },
    .lucas { root := 2, primeFactors := [2, 3, 11] },
    .lucas { root := 6, primeFactors := [2, 3, 13, 25643] },
    .lucas { root := 2, primeFactors := [2, 12821] },
    .lucas { root := 2, primeFactors := [2, 5, 641] },
    .lucas { root := 2, primeFactors := [2, 401, 503, 894503] },
    .lucas { root := 5, primeFactors := [2, 7, 181, 353] }])

theorem twin_end : Nat.Prime 4140828764426926054162751951899 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 3, 181, 364643, 3485525871390209335067] },
    .lucas { root := 2, primeFactors := [2, 23, 7927] },
    .lucas { root := 3, primeFactors := [2, 3, 1321] },
    .lucas { root := 13, primeFactors := [2, 3, 5, 11] },
    .lucas { root := 2, primeFactors := [2, 7, 113, 179, 13152949, 935805653] },
    .lucas { root := 31, primeFactors := [2, 3, 1096079] },
    .lucas { root := 19, primeFactors := [2, 548039] },
    .lucas { root := 7, primeFactors := [2, 274019] },
    .lucas { root := 2, primeFactors := [2, 19, 7211] },
    .lucas { root := 2, primeFactors := [2, 5, 7, 103] },
    .lucas { root := 2, primeFactors := [2, 14713, 15901] },
    .lucas { root := 5, primeFactors := [2, 3, 613] },
    .lucas { root := 10, primeFactors := [2, 3, 5, 53] }])

theorem negative_readings : Residues 4140828764426926054162751951881 := by
  constructor
  · simp only [fb,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    decide +kernel
  · simp only [sb,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    decide +kernel
  · simp only [eb,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    norm_num [euler]
    decide +kernel
  · simp only [lb,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    norm_num [lucas]
    decide +kernel

theorem positive_readings : Residues 4140828764426926054162751951899 := by
  constructor
  · simp only [fb,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    decide +kernel
  · simp only [sb,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    decide +kernel
  · simp only [eb,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    norm_num [euler]
    decide +kernel
  · simp only [lb,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    norm_num [lucas]
    decide +kernel

theorem rows : Rows X p t := by
  refine ⟨inside.mpr ?_,inside.mpr ?_,start_prime,twin_start,?_,twin_end,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · have e : p+2 = 1438893457561561 * 2877786915123121 := by decide +kernel
    rw [e]
    exact Nat.not_prime_mul q_prime.ne_one r_prime.ne_one
  · apply product_shape (w:=2034902642493474) q_prime r_prime <;> decide +kernel
  · exact prime_shape twin_end (by decide +kernel)

theorem collide : Collision X p t (sensors.map read) :=
  from_residues rows negative_readings positive_readings inventory.2.2.2

theorem initial_floor (u v : ℕ) : min u v ≤
    overlap (sensors.map read) (truePairs X) (otherPairs X) u v :=
  collide.overlap_floor u v

theorem no_classifier :
    ¬ ∃ f : ℕ → List ℕ → Prop, ∀ i ∈ looseRows X,
      f X (profile (sensors.map read) i) ↔ (i+2).Prime := collide.impossible

theorem all_columns : Collision X p t (extended.map read) := by
  apply extend_many collide
  simp only [extra,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  decide +kernel

theorem expanded_obstruction :
    ¬ ∃ f : ℕ → List ℕ → Prop, ∀ i ∈ looseRows X,
      f X (profile (extended.map read) i) ↔ (i+2).Prime := all_columns.impossible

#print axioms all_columns
#print axioms expanded_obstruction
theorem first_distinction :
    (∀ a ∈ List.range' 2 45, fermat (p+2) a = fermat (t+2) a) ∧
    fermat (p+2) 47 = 2 ∧ fermat (t+2) 47 = 1 := by
  refine ⟨?_,by decide +kernel⟩
  have h : (List.range' 2 45).all (fun a => fermat (p+2) a == fermat (t+2) a) = true := by
    decide +kernel
  exact fun a ha => eq_of_beq (List.all_eq_true.mp h a ha)

#print axioms first_distinction
#print axioms no_classifier
#print axioms initial_floor
end Expanded
end ShiftTest.Facts.Table

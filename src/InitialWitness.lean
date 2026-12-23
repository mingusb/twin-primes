import TableCatalog

/-! Linked-factor witness and a prime control in the very same interval. -/
namespace ShiftTest.Facts.Table
set_option maxRecDepth 8192
set_option synthInstance.maxSize 600
set_option maxHeartbeats 3000000
namespace Initial

def X : ℕ := 4136497889785294798062556778518
def p : ℕ := 4136497889785294798062556778519
def t : ℕ := 4136497889785294798062556780307

theorem q_prime : Nat.Prime 1438140794530441 := by
  primality (cert := .witnesses [
    .lucas { root := 79, primeFactors := [2, 3, 5, 7, 11, 13, 17, 19, 29, 31, 41231] },
    .lucas { root := 7, primeFactors := [2, 5, 7, 19, 31] }])

theorem r_prime : Nat.Prime 2876281589060881 := by
  primality (cert := .witnesses [
    .lucas { root := 43, primeFactors := [2, 3, 5, 7, 11, 13, 17, 19, 29, 31, 41231] },
    .lucas { root := 7, primeFactors := [2, 5, 7, 19, 31] }])

theorem start_prime : Nat.Prime 4136497889785294798062556778519 := by
  primality (cert := .witnesses [
    .lucas { root := 41, primeFactors := [2, 137, 5237, 1002232009, 2876281589060879] },
    .lucas { root := 3, primeFactors := [2, 7, 11, 17] },
    .lucas { root := 19, primeFactors := [2, 3, 17, 191, 1429] },
    .lucas { root := 6, primeFactors := [2, 3, 7, 17] },
    .lucas { root := 37, primeFactors := [2, 1129, 1273818241391] },
    .lucas { root := 11, primeFactors := [2, 3, 47] },
    .lucas { root := 11, primeFactors := [2, 5, 89, 139, 10296809] },
    .lucas { root := 3, primeFactors := [2, 1287101] },
    .lucas { root := 2, primeFactors := [2, 5, 61, 211] }])

theorem twin_start : Nat.Prime 4136497889785294798062556780307 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 19, 1700174417, 2523438361, 25372486651] },
    .lucas { root := 5, primeFactors := [2, 19, 29, 31, 6221] },
    .lucas { root := 3, primeFactors := [2, 5, 311] },
    .lucas { root := 7, primeFactors := [2, 3, 5, 89, 2917] },
    .lucas { root := 5, primeFactors := [2, 3] },
    .lucas { root := 3, primeFactors := [2, 3, 5, 7, 3452039] },
    .lucas { root := 13, primeFactors := [2, 509, 3391] },
    .lucas { root := 3, primeFactors := [2, 3, 5, 113] }])

theorem twin_end : Nat.Prime 4136497889785294798062556780309 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 3, 344708157482107899838546398359] },
    .lucas { root := 7, primeFactors := [2, 11125223, 102939223, 150498424879051] },
    .lucas { root := 7, primeFactors := [2, 19, 137, 2137] },
    .lucas { root := 10, primeFactors := [2, 3, 89] },
    .lucas { root := 3, primeFactors := [2, 3, 17156537] },
    .lucas { root := 3, primeFactors := [2, 17, 126151] },
    .lucas { root := 11, primeFactors := [2, 3, 5, 29] },
    .lucas { root := 2, primeFactors := [2, 3, 5, 23, 349, 124993501] },
    .lucas { root := 6, primeFactors := [2, 3, 5, 23, 3623] },
    .lucas { root := 5, primeFactors := [2, 1811] },
    .lucas { root := 6, primeFactors := [2, 5, 181] }])

theorem negative_readings : Residues 4136497889785294798062556778521 := by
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

theorem positive_readings : Residues 4136497889785294798062556780309 := by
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
  · have e : p+2 = 1438140794530441 * 2876281589060881 := by decide +kernel
    rw [e]
    exact Nat.not_prime_mul q_prime.ne_one r_prime.ne_one
  · apply product_shape (w:=2033838216226967) q_prime r_prime <;> decide +kernel
  · exact prime_shape twin_end (by decide +kernel)

theorem collide : Collision X p t (sensors.map read) :=
  from_residues rows negative_readings positive_readings inventory.2.2.2

theorem initial_floor (u v : ℕ) : min u v ≤
    overlap (sensors.map read) (truePairs X) (otherPairs X) u v :=
  collide.overlap_floor u v

theorem no_classifier :
    ¬ ∃ f : ℕ → List ℕ → Prop, ∀ i ∈ looseRows X,
      f X (profile (sensors.map read) i) ↔ (i+2).Prime := collide.impossible

theorem first_distinction :
    (∀ a ∈ List.range' 2 41, fermat (p+2) a = fermat (t+2) a) ∧
    fermat (p+2) 43 = 2 ∧ fermat (t+2) 43 = 1 := by
  refine ⟨?_,by decide +kernel⟩
  have h : (List.range' 2 41).all (fun a => fermat (p+2) a == fermat (t+2) a) = true := by
    decide +kernel
  exact fun a ha => eq_of_beq (List.all_eq_true.mp h a ha)

#print axioms first_distinction
#print axioms no_classifier
#print axioms initial_floor
end Initial
end ShiftTest.Facts.Table

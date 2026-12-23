module
public import GramHead
public import GramTables

@[expose] public section


namespace PrimeWindows.Gap.Form
open Finset Schur Bare.Price
set_option maxRecDepth 12000
set_option maxHeartbeats 2600000


theorem antisym : anti sk := by
  have t : (List.range 48).all (fun i => (List.range 48).all fun j =>
      decide (item (sk i) j = -item (sk j) i)) = true := by decide +kernel
  simpa only [List.all_eq_true,List.mem_range,decide_eq_true_eq,anti,mem_range] using t

def U (i : ℕ) : ℤ :=
  if i=0 then -96490309298025 else if i=48 then 25423909239866
  else if i=96 then 11327208098578846 else if i=97 then -6411710442333879 else 0
def V (i : ℕ) : ℤ :=
  if i=0 then -6543179491096 else if i=48 then 12347093720547
  else if i=96 then -6411710442333879 else if i=97 then 11235408601007224 else 0

def testBorder (i : ℕ) :=
  plain original i 96 = U i ∧ plain original 96 i = U i ∧
  plain original i 97 = V i ∧ plain original 97 i = V i
instance (i : ℕ) : Decidable (testBorder i) := by unfold testBorder; infer_instance

theorem endpoints : ∀ i ∈ range 98, testBorder i := by
  have t : (List.range 98).all (fun i => decide (testBorder i)) = true := by decide +kernel
  simpa only [List.all_eq_true,List.mem_range,decide_eq_true_eq,mem_range] using t

#print axioms antisym
#print axioms endpoints

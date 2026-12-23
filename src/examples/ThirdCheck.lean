import SieveComposition
open SieveKit SieveExchange SieveComposition
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
example :
    let allFour := [divisor 2, divisor 3, divisor 5, divisor 7]
    cost (residues 7) 28 1 = 8 ∧ cost three 28 1 = 5 ∧
    cost (counted allFour allFour) 28 1 = 4 ∧
    (demo (counted allFour allFour)).value = 2 := by decide +kernel

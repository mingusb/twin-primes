import WeightDigitData
import Lean

open Lean PrimeWindows.Brun PrimeWindows.Brun.Running

-- Decimal strings preserve integer input to JavaScript BigInt.
private def entry (xs : List Nat) : Json := toJson (xs.map toString)

#eval IO.println (Json.mkObj [
  ("reported", entry [original17,original18,original19]),
  ("low", entry [first.u,second.u]), ("high", entry [first.v,second.v]),
  ("mass", entry [first.mass,second.mass])]).compress

module
public import TableDigits

@[expose] public section


namespace PrimeWindows.Gap.A20
open FiniteRows

-- Scale the one-unit enlarged endpoint by 10^36, exactly.
def scaled (z : DecimalEntry) (k : ℕ := 0) : ℤ :=
  (z.1 + 1) * (10:ℤ)^(36-(z.2+k))

def fee (a : Printed) : ℤ :=
  scaled a.site + scaled a.radial +
    max (scaled a.arithmetic) (8 * scaled a.absolute 13)

def encloses (a : Printed) (b : ℤ × ℤ) : Prop :=
  a.center.2 ≤ 36 ∧ a.site.2 ≤ 36 ∧ a.radial.2 ≤ 36 ∧ a.arithmetic.2 ≤ 36 ∧
  a.absolute.2 ≤ 23 ∧
  (b.1-1)*10^18 < scaled a.center ∧ scaled a.center ≤ b.1*10^18 ∧
  (b.2-1)*10^18 < fee a ∧ fee a ≤ b.2*10^18

instance (a : Printed) (b : ℤ × ℤ) : Decidable (encloses a b) := by
  unfold encloses
  infer_instance


set_option maxRecDepth 12000
set_option maxHeartbeats 12000000



end PrimeWindows.Gap.A20

module
public import PlusPacket

@[expose] public section


/-! Positive-shift square weights, adapted from Strip.PacketSieve.
An observation consists of m, r prime and m*r+2 prime. -/
namespace GapTwo.Plus
open Strip
open Strip.Packet (ready fits Family min_size pairs)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open Real Filter Finset Wu2004MeanValue Classical
noncomputable section
variable {X : ℕ} {δ : ℝ} {s : Family} {S : Finset ℕ}









end
end GapTwo.Plus

module
public import Strip.PacketSieve

@[expose] public section

/-! Adapt Strip.Residue and Strip.Packet to test m*r+2.
The products m*r themselves still lie in (X+2,2X+2]. -/
namespace GapTwo.Plus
open Strip
open Strip.Packet (ready fits Family min_size)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open Real Filter Finset Wu2004MeanValue
open scoped Topology
noncomputable section



variable {X m d : ℕ} {δ : ℝ} {s : Family}










end
end GapTwo.Plus

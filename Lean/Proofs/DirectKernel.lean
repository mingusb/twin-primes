module
public import FineKernel

@[expose] public section


/-! The upper charge uses just the left endpoint of each block.
The credit is now evaluated separately on every contributing block. -/
namespace PrimeWindows.checks

def directRows (w : Nat) : Nat → List Nat → Nat × Nat
  | _, [] => (0,0)
  | a, n::ns =>
    let t := directRows w (a+w) ns
    (2*10^30*n/(a-1)+1+t.1,tightCoupon a (a+w) n + t.2)

def direct : Book → Nat × Nat
  | .run a w ns => directRows w a ns
  | .join s t =>
    let l := direct s
    let r := direct t
    (l.1+r.1,l.2+r.2)
end PrimeWindows.checks

[![Twin primes. How many pairs do two sieves guarantee? From 4096 to 8192 the combined estimates guarantee at least 65 twin pairs. Direct counting gives 70. Click to read the paper and explore the calculator by Brian Mingus.](project-overview.png)](PrimeWindows-Research.pdf)

# A calculator for twin-prime bounds

How many twin-prime pairs do two sieves guarantee when either sieve alone allows zero? For primes between 4,096 and 8,192, the combined bound is **65**. Direct counting gives **70**.

[Open the calculator](https://mingusb.github.io/twin-primes/) · [Read the paper](PrimeWindows-Research.pdf) · [Explore the Lean proofs](https://mingusb.github.io/twin-primes/proofs/)

## What the bounds establish

- [The finite example](https://mingusb.github.io/twin-primes/proofs/#Calculator.Measured.recovered) separates the guarantee from the observed count. Change the inputs in the [worksheet](https://mingusb.github.io/twin-primes/) to see how much each observation contributes.
- [The one-page score](research/gap-two/Scoring.pdf) gives a sufficient condition for a twin pair on large intervals. Whether the score reaches zero on arbitrarily late intervals remains open. [Try the example](https://mingusb.github.io/twin-primes/?score=moving#momentQuartic).
- [The gap theorem](https://mingusb.github.io/twin-primes/proofs/#PrimeWindows.Gap.explicit_million) gives at least 3,509 distinct gap sizes up to one million that occur immediately after arbitrarily long gaps. Whether 2 is among those sizes remains open.

The twin prime conjecture remains open. The [guide](PROJECT_GUIDE.md) and [comparison table](paper/CLAIMS.md) spell out the assumptions, including input data and estimates that still need proof.

## Check the work

The [unified Lean project](Lean/) covers all **2,034 distinct theorems** cited across 261 sections of the paper. Browse the [source index](paper/PROOFS.md), [check the proof export without recompiling](Lean/README.md#check-the-export), or [reproduce the calculations](REPRODUCE.md).

[Research article](PrimeWindows-Research.pdf) · [Proof status](paper/status.pdf) · [Lean listings](PrimeWindows-Appendix.pdf) · [Offline calculator and downloads](https://github.com/mingusb/twin-primes/releases/tag/2026-12-23)

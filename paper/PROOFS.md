# What the Lean links check

The 261 links in the paper refer to 2,034 distinct theorems. Each entry opens the first line of the declaration in the unified Lean build. Read the hypotheses above the conclusion. A theorem with a premise establishes the conclusion only if that premise holds.

[Search the statements](https://mingusb.github.io/twin-primes/proofs/) · [Source appendix](../PrimeWindows-Appendix.pdf) · [Check the export](../Lean/README.md#check-the-export)

The [comparison table](CLAIMS.md) identifies outstanding inputs. The [unified index](../Lean/proofmap.json) records each theorem’s axioms. The [original index](proofmap.json) retains the earlier source locations. The [comparison](axiom-changes.json) lists the 17 proofs that also use classical choice in the unified build. Pruning left the axiom list of every theorem unchanged. Matching a mathematical claim in the paper to its Lean statement requires human review.

## chain

**The exact minimum over nested sets**

- [`Calculator.Chain.iff_tests`](../Lean/Proofs/Chain.lean#L82)
- [`Calculator.Chain.exact_minimum`](../Lean/Proofs/Chain.lean#L166)
- [`Calculator.Chain.attained`](../Lean/Proofs/Chain.lean#L175)
- [`Calculator.Chain.monotone`](../Lean/Proofs/Chain.lean#L198)

## measured

**The finite experiment with actual primes**

- [`Calculator.Measured.measurements`](../Lean/Proofs/Measured.lean#L74)
- [`Calculator.Measured.direct`](../Lean/Proofs/Measured.lean#L99)
- [`Calculator.Measured.recovered`](../Lean/Proofs/Measured.lean#L95)
- [`Calculator.Measured.sharp`](../Lean/Proofs/Measured.lean#L113)

## zero

**Why the summaries alone allow zero**

- [`Calculator.Chain.no_separator`](../Lean/Proofs/Chain.lean#L207)
- [`Calculator.Chain.exact_minimum`](../Lean/Proofs/Chain.lean#L166)

## level

**The level-dependent prime and triple estimates**

- [`Strip.Frontier.every_level`](../Lean/Proofs/Strip/LevelClaim.lean#L11)
- [`Strip.Triple.enclosed`](../Lean/Proofs/Strip/TripleSeries.lean#L95)
- [`Strip.Triple.explicit`](../Lean/Proofs/Strip/TripleSeries.lean#L126)
- [`Strip.Joint.combined`](../Lean/Proofs/Strip/Joint.lean#L47)
- [`Calculator.ChenBridge.Combined.identical`](../Lean/Proofs/JointMatch.lean#L47)
- [`Calculator.ChenBridge.exact_inputs`](../Lean/Proofs/TripleMatch.lean#L34)

## window

**From a positive margin to a prime pair**

- [`Calculator.ChenBridge.Sweep.from_band`](../Lean/Proofs/SignedWindow.lean#L17)
- [`Calculator.ChenBridge.Sweep.implication`](../Lean/Proofs/SignedWindow.lean#L29)

## prices

**Changing the level changes the residual**

- [`Strip.Survivor.Ordinary.simultaneous`](../Lean/Proofs/Strip/LevelSweep.lean#L44)
- [`Strip.Survivor.Ordinary.first_tick`](../Lean/Proofs/Strip/LevelPrices.lean#L48)
- [`Strip.Survivor.Ordinary.best`](../Lean/Proofs/Strip/LevelOpt.lean#L37)
- [`Strip.Survivor.Ordinary.endpoint_value`](../Lean/Proofs/Strip/LevelOpt.lean#L43)

## scores

**The best score over the allowed weights**

- [`Calculator.ChenBridge.Sweep.statement`](../Lean/Proofs/SignedSweep.lean#L20)
- [`Calculator.ChenBridge.Sweep.every_weight`](../Lean/Proofs/SignedSweep.lean#L56)
- [`Calculator.ChenBridge.Sweep.exact_search`](../Lean/Proofs/SignedSweep.lean#L69)

## barrier

**The obstruction for the specified aggregate estimate**

- [`Strip.Survivor.Barrier.main_cap`](../Lean/Proofs/Strip/SurvivorObstruction.lean#L32)
- [`Strip.Survivor.Barrier.signed_close`](../Lean/Proofs/Strip/SurvivorObstruction.lean#L97)
- [`Strip.Survivor.Barrier.obstruction`](../Lean/Proofs/Strip/SurvivorObstruction.lean#L120)

## moment-rule

**Recovering the constant coefficient from positive weighted sums**

- [`GapTwo.Lift.expansion`](../Lean/Proofs/LiftKernel.lean#L35)
- [`GapTwo.Lift.zero_after`](../Lean/Proofs/LiftKernel.lean#L47)
- [`GapTwo.Lift.at_zero`](../Lean/Proofs/LiftKernel.lean#L79)
- [`GapTwo.Lift.triangle`](../Lean/Proofs/LiftSharp.lean#L17)
- [`GapTwo.Lift.lead`](../Lean/Proofs/LiftSharp.lean#L34)
- [`GapTwo.Lift.step_ratio`](../Lean/Proofs/LiftSharp.lean#L42)
- [`GapTwo.Lift.largest`](../Lean/Proofs/LiftSharp.lean#L59)
- [`GapTwo.Lift.charge_starts`](../Lean/Proofs/LiftSharpBound.lean#L42)
- [`GapTwo.Lift.monotone`](../Lean/Proofs/LiftInterval.lean#L28)
- [`GapTwo.Lift.least`](../Lean/Proofs/LiftCalibrate.lean#L38)
- [`GapTwo.Lift.safe`](../Lean/Proofs/LiftCalibrate.lean#L15)
- [`GapTwo.Lift.single`](../Lean/Proofs/LiftCalibrate.lean#L44)
- [`GapTwo.Lift.unbounded`](../Lean/Proofs/LiftCalibrate.lean#L48)

## moment-precision

**Exact recovery with absolute errors in every sample**

- [`GapTwo.Lift.stable`](../Lean/Proofs/LiftStable.lean#L55)
- [`GapTwo.Lift.propagated`](../Lean/Proofs/LiftStable.lean#L68)
- [`GapTwo.Lift.prime_cap`](../Lean/Proofs/LiftRobust.lean#L14)
- [`GapTwo.Lift.rate_256`](../Lean/Proofs/LiftRobust.lean#L31)
- [`GapTwo.Lift.full_precision`](../Lean/Proofs/LiftCount.lean#L26)
- [`GapTwo.Lift.recover`](../Lean/Proofs/LiftCount.lean#L56)
- [`GapTwo.Lift.section_error`](../Lean/Proofs/LiftEnvelope.lean#L49)
- [`GapTwo.Lift.even_cell`](../Lean/Proofs/LiftTables.lean#L24)
- [`GapTwo.Lift.odd_cell`](../Lean/Proofs/LiftTables.lean#L11)

## moment-centre

**Recovery after either an odd or an even step**

- [`GapTwo.Lift.histogram_formula`](../Lean/Proofs/LiftCentre.lean#L13)
- [`GapTwo.Lift.histogram_bias`](../Lean/Proofs/LiftCentre.lean#L31)
- [`GapTwo.Lift.offset`](../Lean/Proofs/LiftCentre.lean#L67)
- [`GapTwo.Lift.budget_possible`](../Lean/Proofs/LiftPlan.lean#L14)
- [`GapTwo.Lift.count_correct`](../Lean/Proofs/LiftPlan.lean#L38)
- [`GapTwo.Lift.threshold`](../Lean/Proofs/LiftPlan.lean#L46)
- [`GapTwo.Lift.auto_goal`](../Lean/Proofs/LiftPlan.lean#L57)

## moment-seven

**Seven readings suffice at a trillion**

- [`GapTwo.Lift.population`](../Lean/Proofs/LiftPopulation.lean#L17)
- [`GapTwo.Lift.rates`](../Lean/Proofs/LiftPopulation.lean#L34)
- [`GapTwo.Lift.trillion_rate`](../Lean/Proofs/LiftPopulation.lean#L56)
- [`GapTwo.Lift.population_limit`](../Lean/Proofs/LiftSeven.lean#L12)
- [`GapTwo.Lift.trillion_population`](../Lean/Proofs/LiftSeven.lean#L17)
- [`GapTwo.Lift.seven_budget`](../Lean/Proofs/LiftSeven.lean#L20)
- [`GapTwo.Lift.seven`](../Lean/Proofs/LiftSeven.lean#L24)
- [`GapTwo.Lift.seven_actual`](../Lean/Proofs/LiftSeven.lean#L32)

## moment-hide

**Two tables which agree within the observation error**

- [`GapTwo.Lift.coef_expansion`](../Lean/Proofs/LiftCollision.lean#L48)
- [`GapTwo.Lift.vanishes`](../Lean/Proofs/LiftCollision.lean#L54)
- [`GapTwo.Lift.total_coef`](../Lean/Proofs/LiftCollision.lean#L61)
- [`GapTwo.Lift.nearest_population`](../Lean/Proofs/LiftQuantize.lean#L26)
- [`GapTwo.Lift.nearest_reading`](../Lean/Proofs/LiftQuantize.lean#L36)
- [`GapTwo.Lift.split_constant`](../Lean/Proofs/LiftSplit.lean#L23)
- [`GapTwo.Lift.split_readings`](../Lean/Proofs/LiftSplit.lean#L27)
- [`GapTwo.Lift.split_counts`](../Lean/Proofs/LiftSplit.lean#L40)
- [`GapTwo.Lift.hides_pair`](../Lean/Proofs/LiftHide.lean#L25)
- [`GapTwo.Lift.six_budget`](../Lean/Proofs/LiftHide.lean#L60)
- [`GapTwo.Lift.six`](../Lean/Proofs/LiftHide.lean#L63)
- [`GapTwo.Lift.exact_hides`](../Lean/Proofs/LiftExactSamples.lean#L25)

## moment-plan

**Optimal to within one reading and exact at a trillion**

- [`GapTwo.Lift.vol_price`](../Lean/Proofs/LiftPrice.lean#L18)
- [`GapTwo.Lift.overhead`](../Lean/Proofs/LiftPrice.lean#L41)
- [`GapTwo.Lift.hide_price`](../Lean/Proofs/LiftPrice.lean#L54)
- [`GapTwo.Lift.identifies_of_budget`](../Lean/Proofs/LiftMinimax.lean#L22)
- [`GapTwo.Lift.not_identifies`](../Lean/Proofs/LiftMinimax.lean#L32)
- [`GapTwo.Lift.one_step`](../Lean/Proofs/LiftMinimax.lean#L39)
- [`GapTwo.Lift.failed_budget`](../Lean/Proofs/LiftMinimax.lean#L52)
- [`GapTwo.Lift.within_one`](../Lean/Proofs/LiftMinimax.lean#L61)
- [`GapTwo.Lift.seven_minimal`](../Lean/Proofs/LiftMinimax.lean#L66)
- [`GapTwo.Lift.plan`](../Lean/Proofs/LiftPlan.lean#L27)

## moment-choice

**An optimal adaptive pair of cancellations**

- [`GapTwo.Lift.no_between`](../Lean/Proofs/LiftChoice.lean#L25)
- [`GapTwo.Lift.ordinary`](../Lean/Proofs/LiftChoice.lean#L42)
- [`GapTwo.Lift.valid`](../Lean/Proofs/LiftChoice.lean#L68)
- [`GapTwo.Lift.best`](../Lean/Proofs/LiftOptimal.lean#L34)
- [`GapTwo.Lift.maximize`](../Lean/Proofs/LiftOptimal.lean#L57)
- [`GapTwo.Lift.locate`](../Lean/Proofs/LiftOptimal.lean#L64)
- [`GapTwo.Lift.consecutive`](../Lean/Proofs/LiftSpread.lean#L65)
- [`GapTwo.Lift.exists_choice`](../Lean/Proofs/LiftSpread.lean#L74)
- [`GapTwo.Lift.dominates_fixed`](../Lean/Proofs/LiftSpread.lean#L96)
- [`GapTwo.Lift.lower_observed`](../Lean/Proofs/LiftNoisy.lean#L22)
- [`GapTwo.Lift.direct`](../Lean/Proofs/LiftNoisy.lean#L32)
- [`GapTwo.Lift.example_gain`](../Lean/Proofs/LiftNoisy.lean#L45)

## moment-consistency

**Consistency between adjacent sums**

- [`GapTwo.Lift.variance`](../Lean/Proofs/LiftVariance.lean#L34)
- [`GapTwo.Lift.variance_cell`](../Lean/Proofs/LiftVariance.lean#L47)

## moment-chen-example

**Three sums for which exactly two answers are possible**

- [`GapTwo.Chen.demonstration`](../Lean/Proofs/ChenExample.lean#L16)
- [`GapTwo.Chen.unit_three`](../Lean/Proofs/ChenExample.lean#L30)
- [`GapTwo.Chen.necessary`](../Lean/Proofs/ChenExample.lean#L47)
- [`GapTwo.Chen.sharp_three`](../Lean/Proofs/ChenExample.lean#L70)

## moment-chen-input

**Lower bounds on ranges from the readings themselves**

- [`GapTwo.Chen.atomic`](../Lean/Proofs/ChenDifference.lean#L25)
- [`GapTwo.Chen.error`](../Lean/Proofs/ChenDifference.lean#L36)
- [`GapTwo.Chen.atom_max`](../Lean/Proofs/ChenDifference.lean#L55)
- [`GapTwo.Chen.column`](../Lean/Proofs/ChenRecover.lean#L22)
- [`GapTwo.Chen.raw_bound`](../Lean/Proofs/ChenRecover.lean#L43)
- [`GapTwo.Chen.infer`](../Lean/Proofs/ChenRecover.lean#L64)
- [`GapTwo.Chen.automatic`](../Lean/Proofs/ChenObservations.lean#L25)
- [`GapTwo.Chen.joint`](../Lean/Proofs/ChenObservations.lean#L39)
- [`GapTwo.Chen.guaranteed`](../Lean/Proofs/ChenObservations.lean#L54)
- [`GapTwo.Chen.refund_mono`](../Lean/Proofs/ChenObservations.lean#L59)

## moment-chen-optimizer

**An exact integer minimum for overlapping ranges**

- [`GapTwo.Chen.jump`](../Lean/Proofs/ChenGreedy.lean#L27)
- [`GapTwo.Chen.addition`](../Lean/Proofs/ChenGreedy.lean#L44)
- [`GapTwo.Chen.possible`](../Lean/Proofs/ChenGreedy.lean#L48)
- [`GapTwo.Chen.prefixes`](../Lean/Proofs/ChenGreedy.lean#L56)
- [`GapTwo.Chen.minimum`](../Lean/Proofs/ChenGreedy.lean#L73)
- [`GapTwo.Chen.optimizer`](../Lean/Proofs/ChenGreedy.lean#L93)
- [`GapTwo.Chen.decreasing_penalty`](../Lean/Proofs/ChenRebate.lean#L30)
- [`GapTwo.Chen.actual`](../Lean/Proofs/ChenRebate.lean#L55)
- [`GapTwo.Chen.deduction`](../Lean/Proofs/ChenRebate.lean#L81)

## moment-chen-interval

**Using known composite counts in every partial estimate**

- [`GapTwo.Chen.low_columns`](../Lean/Proofs/ChenCap.lean#L18)
- [`GapTwo.Chen.survivors`](../Lean/Proofs/ChenCap.lean#L23)
- [`GapTwo.Chen.refined_cap`](../Lean/Proofs/ChenCap.lean#L46)
- [`GapTwo.Chen.odd_result`](../Lean/Proofs/ChenInterval.lean#L16)
- [`GapTwo.Chen.even_result`](../Lean/Proofs/ChenInterval.lean#L31)
- [`GapTwo.Chen.observed`](../Lean/Proofs/ChenInterval.lean#L50)

## moment-chen-setup

**Separating small factors and pricing the sieve remainders**

- [`GapTwo.Chen.active`](../Lean/Proofs/ChenModel.lean#L37)
- [`GapTwo.Chen.dimension`](../Lean/Proofs/ChenModel.lean#L40)
- [`GapTwo.Chen.price_ge`](../Lean/Proofs/ChenEuler.lean#L22)
- [`GapTwo.Chen.product_eq`](../Lean/Proofs/ChenEuler.lean#L30)
- [`GapTwo.Chen.euler`](../Lean/Proofs/ChenEuler.lean#L35)
- [`GapTwo.Chen.euler_extra`](../Lean/Proofs/ChenEuler.lean#L56)
- [`GapTwo.Chen.lower`](../Lean/Proofs/ChenRaw.lean#L46)
- [`GapTwo.Chen.upper`](../Lean/Proofs/ChenRaw.lean#L53)
- [`GapTwo.Chen.expansion`](../Lean/Proofs/ChenRaw.lean#L72)
- [`GapTwo.Chen.local_error`](../Lean/Proofs/ChenErrors.lean#L16)
- [`GapTwo.Chen.total_error`](../Lean/Proofs/ChenErrors.lean#L63)
- [`GapTwo.Chen.mass_ratio`](../Lean/Proofs/ChenScale.lean#L52)
- [`GapTwo.Chen.support`](../Lean/Proofs/ChenScale.lean#L67)
- [`GapTwo.Chen.inside`](../Lean/Proofs/ChenScale.lean#L82)
- [`GapTwo.Chen.least`](../Lean/Proofs/ChenSplit.lean#L23)
- [`GapTwo.Chen.cases_three`](../Lean/Proofs/ChenSplit.lean#L43)
- [`GapTwo.Chen.covered`](../Lean/Proofs/ChenMark.lean#L19)
- [`GapTwo.Chen.separate`](../Lean/Proofs/ChenMark.lean#L29)
- [`GapTwo.Chen.cases`](../Lean/Proofs/ChenMark.lean#L51)
- [`GapTwo.Chen.individual`](../Lean/Proofs/ChenCount.lean#L27)
- [`GapTwo.Chen.chen_inequality`](../Lean/Proofs/ChenCount.lean#L51)

## moment-chen-sieve

**Simultaneous savings for the initial count and its medium divisors**

- [`GapTwo.Chen.upper_identity`](../Lean/Proofs/ChenDelay.lean#L18)
- [`GapTwo.Chen.upper_delay`](../Lean/Proofs/ChenDelay.lean#L34)
- [`GapTwo.Chen.upper_price`](../Lean/Proofs/ChenDelay.lean#L42)
- [`GapTwo.Chen.inner_half`](../Lean/Proofs/ChenDelayIntegral.lean#L19)
- [`GapTwo.Chen.j_sixth`](../Lean/Proofs/ChenDelayIntegral.lean#L32)
- [`GapTwo.Chen.at_five`](../Lean/Proofs/ChenDelayIntegral.lean#L45)
- [`GapTwo.Chen.near_five`](../Lean/Proofs/ChenNear.lean#L20)
- [`GapTwo.Chen.lower_constant`](../Lean/Proofs/ChenNear.lean#L38)
- [`GapTwo.Chen.lower_limit`](../Lean/Proofs/ChenLowerFactor.lean#L42)
- [`GapTwo.Chen.lower_main`](../Lean/Proofs/ChenLowerFactor.lean#L53)
- [`GapTwo.Chen.lower_rosser`](../Lean/Proofs/ChenLower.lean#L19)
- [`GapTwo.Chen.initial`](../Lean/Proofs/ChenLower.lean#L41)
- [`GapTwo.Chen.upper_rosser`](../Lean/Proofs/ChenUpperFactor.lean#L30)
- [`GapTwo.Chen.factor_move`](../Lean/Proofs/ChenUpperFactor.lean#L60)
- [`GapTwo.Chen.factor_price`](../Lean/Proofs/ChenUpperFactor.lean#L81)
- [`GapTwo.Chen.hits_sub`](../Lean/Proofs/ChenUpper.lean#L22)
- [`GapTwo.Chen.unit_bill`](../Lean/Proofs/ChenUpper.lean#L41)
- [`GapTwo.Chen.medium_area`](../Lean/Proofs/ChenMedium.lean#L20)
- [`GapTwo.Chen.saved`](../Lean/Proofs/ChenMedium.lean#L36)
- [`GapTwo.Chen.bill_medium`](../Lean/Proofs/ChenMedium.lean#L42)

## moment-sift-integral

**Polynomial certificates for the joint Jurkat–Richert integral**

- [`GapTwo.Chen.Poly.diff_I`](../Lean/Proofs/ChenPolynomials.lean#L24)
- [`GapTwo.Chen.Poly.diff_ID`](../Lean/Proofs/ChenPolynomials.lean#L45)
- [`GapTwo.Chen.Poly.diff_J`](../Lean/Proofs/ChenPolynomials.lean#L69)
- [`GapTwo.Chen.Poly.compareLog`](../Lean/Proofs/ChenLogCertificate.lean#L18)
- [`GapTwo.Chen.Poly.upper_log`](../Lean/Proofs/ChenLogCertificate.lean#L40)
- [`GapTwo.Chen.Poly.bound_JD`](../Lean/Proofs/ChenLogCertificate.lean#L56)
- [`GapTwo.Chen.Poly.inner_bound`](../Lean/Proofs/ChenInnerCertificate.lean#L18)
- [`GapTwo.Chen.Poly.integrand`](../Lean/Proofs/ChenInnerCertificate.lean#L40)
- [`GapTwo.Chen.Poly.saved`](../Lean/Proofs/ChenDifferenceCertificate.lean#L19)

## moment-sift-outer

**An integrated polynomial upper bound on the switching region**

- [`GapTwo.Chen.Poly.diff_P`](../Lean/Proofs/ChenCurve.lean#L24)
- [`GapTwo.Chen.Poly.diff_R`](../Lean/Proofs/ChenCurve.lean#L48)
- [`GapTwo.Chen.Poly.log_majorant`](../Lean/Proofs/ChenCurve.lean#L67)
- [`GapTwo.Chen.Poly.partials`](../Lean/Proofs/ChenCurve.lean#L79)
- [`GapTwo.Chen.Poly.diff_area`](../Lean/Proofs/ChenOuterCertificate.lean#L25)
- [`GapTwo.Chen.Poly.outer_integral`](../Lean/Proofs/ChenOuterCertificate.lean#L38)

## moment-chen-switch

**Charging exceptional triples and repeated prime factors**

- [`GapTwo.Chen.log_curve`](../Lean/Proofs/ChenLog.lean#L17)
- [`GapTwo.Chen.box_lt`](../Lean/Proofs/ChenArea.lean#L21)
- [`GapTwo.Chen.surround`](../Lean/Proofs/ChenArea.lean#L34)
- [`GapTwo.Chen.outer_price`](../Lean/Proofs/ChenArea.lean#L57)
- [`GapTwo.Chen.row_cost`](../Lean/Proofs/ChenUniform.lean#L37)
- [`GapTwo.Chen.all_rows`](../Lean/Proofs/ChenUniform.lean#L75)
- [`GapTwo.Chen.second`](../Lean/Proofs/ChenPairs.lean#L19)
- [`GapTwo.Chen.balanced`](../Lean/Proofs/ChenPairs.lean#L40)
- [`GapTwo.Chen.preparation`](../Lean/Proofs/ChenPairs.lean#L55)
- [`GapTwo.Chen.pay`](../Lean/Proofs/ChenRisk.lean#L33)
- [`GapTwo.Chen.exchange`](../Lean/Proofs/ChenRisk.lean#L78)
- [`GapTwo.Chen.density_cost`](../Lean/Proofs/ChenDensity.lean#L24)
- [`GapTwo.Chen.each_slice`](../Lean/Proofs/ChenSlices.lean#L14)
- [`GapTwo.Chen.mark_cost`](../Lean/Proofs/ChenSlices.lean#L37)
- [`GapTwo.Chen.row_bound`](../Lean/Proofs/ChenSlices.lean#L68)
- [`GapTwo.Chen.price_tight`](../Lean/Proofs/ChenCredit.lean#L22)
- [`GapTwo.Chen.density_max`](../Lean/Proofs/ChenCredit.lean#L38)
- [`GapTwo.Chen.switched`](../Lean/Proofs/ChenCredit.lean#L91)
- [`GapTwo.Chen.squares_le`](../Lean/Proofs/ChenSquares.lean#L16)
- [`GapTwo.Chen.square_bill`](../Lean/Proofs/ChenSquares.lean#L43)

## moment-chen-columns

**Two adjacent factor counts in every sufficiently late interval**

- [`GapTwo.Chen.after_medium`](../Lean/Proofs/ChenSupply.lean#L13)
- [`GapTwo.Chen.before_scale`](../Lean/Proofs/ChenSupply.lean#L35)
- [`GapTwo.Chen.supply`](../Lean/Proofs/ChenSupply.lean#L49)
- [`GapTwo.Chen.chen`](../Lean/Proofs/ChenSupply.lean#L65)
- [`GapTwo.Chen.arrangements`](../Lean/Proofs/ChenOrder.lean#L15)
- [`GapTwo.Chen.unordered`](../Lean/Proofs/ChenOrder.lean#L35)
- [`GapTwo.Chen.all_but_constant`](../Lean/Proofs/ChenOrder.lean#L46)
- [`GapTwo.Chen.rich`](../Lean/Proofs/ChenOrder.lean#L74)
- [`GapTwo.Chen.asymptotic`](../Lean/Proofs/ChenFactorial.lean#L14)
- [`GapTwo.Chen.all_k`](../Lean/Proofs/ChenFactorial.lean#L31)
- [`GapTwo.Chen.two_bins`](../Lean/Proofs/ChenFactorial.lean#L37)
- [`GapTwo.Chen.consecutive`](../Lean/Proofs/ChenFactorial.lean#L55)

## moment-sift-count

**The weighted inequality, retaining the smaller prime factor**

- [`GapTwo.Sift.wt`](../Lean/Proofs/SiftLabel.lean#L24)
- [`GapTwo.Sift.paid`](../Lean/Proofs/SiftLabel.lean#L28)
- [`GapTwo.Sift.individual`](../Lean/Proofs/SiftLabel.lean#L46)
- [`GapTwo.Sift.total_cost`](../Lean/Proofs/SiftTotal.lean#L15)
- [`GapTwo.Sift.collected`](../Lean/Proofs/SiftTotal.lean#L25)
- [`GapTwo.Sift.lower`](../Lean/Proofs/SiftTotal.lean#L33)
- [`GapTwo.Sift.first`](../Lean/Proofs/SiftTotal.lean#L38)
- [`GapTwo.Sift.scale`](../Lean/Proofs/SiftTotal.lean#L43)
- [`GapTwo.Sift.singleton`](../Lean/Proofs/SiftRough.lean#L15)
- [`GapTwo.Sift.at_base`](../Lean/Proofs/SiftRough.lean#L29)
- [`GapTwo.Sift.prime_clear`](../Lean/Proofs/SiftRough.lean#L40)
- [`GapTwo.Sift.twin_mark`](../Lean/Proofs/SiftRough.lean#L55)
- [`GapTwo.Sift.semis_size`](../Lean/Proofs/SiftClasses.lean#L24)
- [`GapTwo.Sift.partition`](../Lean/Proofs/SiftClasses.lean#L31)
- [`GapTwo.Sift.active_set`](../Lean/Proofs/SiftClasses.lean#L43)
- [`GapTwo.Sift.live_cost`](../Lean/Proofs/SiftClasses.lean#L56)
- [`GapTwo.Sift.split`](../Lean/Proofs/SiftClasses.lean#L68)
- [`GapTwo.Sift.keeps`](../Lean/Proofs/SiftMinimum.lean#L19)
- [`GapTwo.Sift.pays_half`](../Lean/Proofs/SiftMinimum.lean#L43)
- [`GapTwo.Sift.formula`](../Lean/Proofs/SiftMinimum.lean#L54)
- [`GapTwo.Sift.weighted`](../Lean/Proofs/SiftMinimum.lean#L66)

## moment-sift-caps

**Best guarantee from three group bounds**

- [`GapTwo.Sift.cap_upper`](../Lean/Proofs/SiftHull.lean#L19)
- [`GapTwo.Sift.cap_attained`](../Lean/Proofs/SiftHull.lean#L24)
- [`GapTwo.Sift.criterion`](../Lean/Proofs/SiftHull.lean#L46)
- [`GapTwo.Sift.total_cap`](../Lean/Proofs/SiftData.lean#L19)
- [`GapTwo.Sift.from_caps`](../Lean/Proofs/SiftData.lean#L32)
- [`GapTwo.Sift.from_caps_goal`](../Lean/Proofs/SiftData.lean#L40)
- [`GapTwo.Sift.two_caps`](../Lean/Proofs/SiftData.lean#L52)

## moment-mass

**Distribution bounds for shifted prime factors**

- [`GapTwo.Ford.count`](../Lean/Proofs/MarkedCover.lean#L49)
- [`GapTwo.Ford.relative_bulk`](../Lean/Proofs/RelativeMass.lean#L76)
- [`GapTwo.Ford.relative_exception`](../Lean/Proofs/RelativeFixed.lean#L11)
- [`GapTwo.Ford.relative`](../Lean/Proofs/RelativeFixed.lean#L51)
- [`GapTwo.Tilt.critical`](../Lean/Proofs/TiltTotal.lean#L43)
- [`GapTwo.Moments.mass_relative`](../Lean/Proofs/LiftMass.lean#L37)
- [`GapTwo.Pool.lower`](../Lean/Proofs/PoolLower.lean#L32)
- [`GapTwo.Pool.switched`](../Lean/Proofs/PoolSurvivors.lean#L11)
- [`GapTwo.Pool.abundant`](../Lean/Proofs/PoolSurvivors.lean#L29)

## moment-tail

**All the remaining factor counts at once**

- [`GapTwo.Lift.tail_loss`](../Lean/Proofs/LiftTail.lean#L44)
- [`GapTwo.Lift.telescope`](../Lean/Proofs/LiftTail.lean#L71)
- [`GapTwo.Lift.series_budget`](../Lean/Proofs/LiftTail.lean#L80)
- [`GapTwo.Lift.tail_relative`](../Lean/Proofs/LiftFactorial.lean#L33)
- [`GapTwo.Lift.all_deeper`](../Lean/Proofs/LiftFactorial.lean#L52)
- [`GapTwo.Lift.together`](../Lean/Proofs/LiftFactorial.lean#L66)
- [`GapTwo.Moments.directly`](../Lean/Proofs/RelativeLoss.lean#L67)
- [`GapTwo.Lift.worksheet`](../Lean/Proofs/LiftWorksheet.lean#L16)
- [`GapTwo.Lift.worksheet_test`](../Lean/Proofs/LiftWorksheet.lean#L26)
- [`GapTwo.Lift.two_sides`](../Lean/Proofs/LiftWorksheet.lean#L33)
- [`GapTwo.Lift.worksheet_numbers`](../Lean/Proofs/LiftWorksheet.lean#L40)

## moment-floor

**Why a bounded number of steps incurs an unbounded deduction**

- [`GapTwo.Lift.residual_increases`](../Lean/Proofs/LiftObstruction.lean#L15)
- [`GapTwo.Lift.debt_floor`](../Lean/Proofs/LiftObstruction.lean#L27)
- [`GapTwo.Lift.supply`](../Lean/Proofs/LiftObstruction.lean#L46)
- [`GapTwo.Lift.persistent`](../Lean/Proofs/LiftGrowth.lean#L34)
- [`GapTwo.Lift.grows`](../Lean/Proofs/LiftGrowth.lean#L42)
- [`GapTwo.Lift.bounded_steps`](../Lean/Proofs/LiftGrowth.lean#L54)
- [`GapTwo.Lift.pass_cost`](../Lean/Proofs/LiftGrowth.lean#L60)

## moment-chen-relaxed

**A sufficient sign condition allowing a negative raw score**

- [`GapTwo.Chen.next_residue`](../Lean/Proofs/ChenFloor.lean#L14)
- [`GapTwo.Chen.pair_payment`](../Lean/Proofs/ChenFloor.lean#L26)
- [`GapTwo.Chen.fixed_floor`](../Lean/Proofs/ChenFloor.lean#L34)
- [`GapTwo.Chen.underestimate`](../Lean/Proofs/ChenFloor.lean#L51)
- [`GapTwo.Chen.late`](../Lean/Proofs/ChenScore.lean#L17)
- [`GapTwo.Chen.sufficient`](../Lean/Proofs/ChenScore.lean#L24)
- [`GapTwo.Chen.first_price`](../Lean/Proofs/ChenScore.lean#L35)
- [`GapTwo.Chen.relaxed`](../Lean/Proofs/ChenScore.lean#L40)

## moment-chen-overlap

**Adding all consecutive pairs without counting a partner twice**

- [`GapTwo.Chen.discount`](../Lean/Proofs/ChenOverlap.lean#L14)
- [`GapTwo.Chen.overlap`](../Lean/Proofs/ChenOverlap.lean#L27)
- [`GapTwo.Chen.all_overlaps`](../Lean/Proofs/ChenOverlap.lean#L50)
- [`GapTwo.Chen.convert_fee`](../Lean/Proofs/ChenChain.lean#L19)
- [`GapTwo.Chen.one_fee`](../Lean/Proofs/ChenChain.lean#L28)
- [`GapTwo.Chen.finite_chain`](../Lean/Proofs/ChenChain.lean#L38)
- [`GapTwo.Chen.chain`](../Lean/Proofs/ChenLimit.lean#L17)
- [`GapTwo.Chen.closed_chain`](../Lean/Proofs/ChenLimit.lean#L34)

## moment-chen-series

**Closed form for the sum of the lower bounds**

- [`GapTwo.Chen.generation`](../Lean/Proofs/ChenExponential.lean#L25)
- [`GapTwo.Chen.leading_term`](../Lean/Proofs/ChenExponential.lean#L44)
- [`GapTwo.Chen.summation`](../Lean/Proofs/ChenExponential.lean#L51)
- [`GapTwo.Chen.all_charges`](../Lean/Proofs/ChenExponential.lean#L62)
- [`GapTwo.Chen.fee_pos`](../Lean/Proofs/ChenStrict.lean#L14)
- [`GapTwo.Chen.below_full`](../Lean/Proofs/ChenStrict.lean#L24)
- [`GapTwo.Chen.finite_price`](../Lean/Proofs/ChenStrict.lean#L34)
- [`GapTwo.Chen.first_full`](../Lean/Proofs/ChenStrict.lean#L39)

## moment-chen-rule

**A two-sum test with strictly positive remainder**

- [`GapTwo.Chen.bound`](../Lean/Proofs/ChenRule.lean#L16)
- [`GapTwo.Chen.applies`](../Lean/Proofs/ChenRule.lean#L22)
- [`GapTwo.Chen.trial`](../Lean/Proofs/ChenRule.lean#L35)
- [`GapTwo.Chen.two_sum`](../Lean/Proofs/ChenRule.lean#L41)
- [`GapTwo.Chen.threshold`](../Lean/Proofs/ChenRule.lean#L51)
- [`GapTwo.Chen.rule`](../Lean/Proofs/ChenRule.lean#L54)
- [`GapTwo.Chen.first_five`](../Lean/Proofs/ChenStrict.lean#L44)
- [`GapTwo.Chen.first_ten`](../Lean/Proofs/ChenStrict.lean#L48)
- [`GapTwo.Chen.fee_step`](../Lean/Proofs/ChenEnclosure.lean#L14)
- [`GapTwo.Chen.upper_full`](../Lean/Proofs/ChenEnclosure.lean#L23)
- [`GapTwo.Chen.first_band`](../Lean/Proofs/ChenEnclosure.lean#L46)
- [`GapTwo.Chen.next_term`](../Lean/Proofs/ChenRecursion.lean#L16)
- [`GapTwo.Chen.account_next`](../Lean/Proofs/ChenRecursion.lean#L30)

## moment-strict

**Strict improvement for every fixed positive rate**

- [`GapTwo.Lift.rare_small`](../Lean/Proofs/LiftStrict.lean#L14)
- [`GapTwo.Lift.thin_spread`](../Lean/Proofs/LiftStrict.lean#L39)
- [`GapTwo.Lift.too_low`](../Lean/Proofs/LiftStrict.lean#L46)
- [`GapTwo.Lift.strict_gain`](../Lean/Proofs/LiftStrict.lean#L61)

## moment-profile-model

**The class of count tables and the lower bound common to all of them**

- [`GapTwo.Profile.real_supply`](../Lean/Proofs/ProfileClass.lean#L20)
- [`GapTwo.Profile.all_columns`](../Lean/Proofs/ProfileClass.lean#L32)
- [`GapTwo.Profile.subset_price`](../Lean/Proofs/ProfileClass.lean#L47)
- [`GapTwo.Profile.unchanged`](../Lean/Proofs/ProfileClass.lean#L77)
- [`GapTwo.Profile.lower_sum`](../Lean/Proofs/ProfileLower.lean#L14)
- [`GapTwo.Profile.common_bound`](../Lean/Proofs/ProfileLower.lean#L31)

## moment-profile-layout

**Assigning integer counts and leaving the total number of starts unchanged**

- [`GapTwo.Profile.allocate`](../Lean/Proofs/ProfileAssign.lean#L24)
- [`GapTwo.Profile.expense`](../Lean/Proofs/ProfileRelabel.lean#L18)
- [`GapTwo.Profile.possible`](../Lean/Proofs/ProfileTrim.lean#L26)
- [`GapTwo.Profile.trimmed_valid`](../Lean/Proofs/ProfileTrim.lean#L39)
- [`GapTwo.Profile.trimmed_cheap`](../Lean/Proofs/ProfileTrim.lean#L44)
- [`GapTwo.Profile.trimmed_assigned`](../Lean/Proofs/ProfileBoundary.lean#L14)
- [`GapTwo.Profile.empty_first`](../Lean/Proofs/ProfileBoundary.lean#L29)
- [`GapTwo.Profile.all_pairs`](../Lean/Proofs/ProfileBoundary.lean#L41)
- [`GapTwo.Profile.witness_supply`](../Lean/Proofs/ProfileBoundary.lean#L61)
- [`GapTwo.Profile.comparison`](../Lean/Proofs/ProfileBoundary.lean#L70)

## moment-profile-edits

**How few labels must change and what a bounded statistic can detect**

- [`GapTwo.Profile.goes`](../Lean/Proofs/ProfileDepth.lean#L17)
- [`GapTwo.Profile.cutoff`](../Lean/Proofs/ProfileDepth.lean#L26)
- [`GapTwo.Profile.affordable`](../Lean/Proofs/ProfileDepth.lean#L35)
- [`GapTwo.Profile.thin`](../Lean/Proofs/ProfileDepth.lean#L62)
- [`GapTwo.Profile.few`](../Lean/Proofs/ProfileCost.lean#L16)
- [`GapTwo.Profile.long`](../Lean/Proofs/ProfileCost.lean#L43)
- [`GapTwo.Profile.depth_small`](../Lean/Proofs/ProfileCost.lean#L54)
- [`GapTwo.Profile.small_requests`](../Lean/Proofs/ProfileReserve.lean#L18)
- [`GapTwo.Profile.low_mass`](../Lean/Proofs/ProfileReserve.lean#L45)
- [`GapTwo.Profile.stability`](../Lean/Proofs/ProfileComparison.lean#L17)
- [`GapTwo.Profile.negligible`](../Lean/Proofs/ProfileComparison.lean#L28)
- [`GapTwo.Profile.close`](../Lean/Proofs/ProfileTrim.lean#L65)

## moment-profile-price

**The cost of the assigned labels and the extra saving at equality**

- [`GapTwo.Profile.charges`](../Lean/Proofs/ProfileWeights.lean#L17)
- [`GapTwo.Profile.shortfall`](../Lean/Proofs/ProfileWeights.lean#L33)
- [`GapTwo.Profile.charge_bounds`](../Lean/Proofs/ProfileWeights.lean#L39)
- [`GapTwo.Profile.late_labels`](../Lean/Proofs/ProfileWeights.lean#L46)
- [`GapTwo.Profile.early_free`](../Lean/Proofs/ProfilePayment.lean#L14)
- [`GapTwo.Profile.pay`](../Lean/Proofs/ProfilePayment.lean#L19)
- [`GapTwo.Profile.exact_payment`](../Lean/Proofs/ProfilePayment.lean#L25)
- [`GapTwo.Profile.rounding`](../Lean/Proofs/ProfilePayment.lean#L33)
- [`GapTwo.Profile.small_price`](../Lean/Proofs/ProfilePayment.lean#L45)
- [`GapTwo.Profile.target_step`](../Lean/Proofs/ProfileSaving.lean#L16)
- [`GapTwo.Profile.ordered`](../Lean/Proofs/ProfileSaving.lean#L22)
- [`GapTwo.Profile.saved`](../Lean/Proofs/ProfileSaving.lean#L32)
- [`GapTwo.Profile.adjust`](../Lean/Proofs/ProfileSaving.lean#L39)
- [`GapTwo.Profile.extra`](../Lean/Proofs/ProfileTail.lean#L16)
- [`GapTwo.Profile.longer`](../Lean/Proofs/ProfileTail.lean#L28)
- [`GapTwo.Profile.reserve_tail`](../Lean/Proofs/ProfileTail.lean#L39)

## moment-profile-cutoff

**The strict cutoff for the single score and the zero-twin comparison at equality**

- [`GapTwo.Profile.at_endpoint`](../Lean/Proofs/ProfileCutoff.lean#L43)
- [`GapTwo.Profile.exact_cutoff`](../Lean/Proofs/ProfileCutoff.lean#L53)
- [`GapTwo.Profile.limit_from_below`](../Lean/Proofs/ProfileCutoff.lean#L63)
- [`GapTwo.Profile.first_failure`](../Lean/Proofs/ProfileCutoff.lean#L77)

## moment-paired-itself

**Making consecutive counts the coefficients of a single polynomial**

- [`GapTwo.Paired.shift_weight`](../Lean/Proofs/PairedIdentity.lean#L21)
- [`GapTwo.Paired.identity`](../Lean/Proofs/PairedIdentity.lean#L30)
- [`GapTwo.Paired.two`](../Lean/Proofs/PairedIdentity.lean#L46)
- [`GapTwo.Paired.expand`](../Lean/Proofs/PairedCost.lean#L17)
- [`GapTwo.Paired.deduction`](../Lean/Proofs/PairedCost.lean#L27)
- [`GapTwo.Paired.restrict`](../Lean/Proofs/PairedCost.lean#L36)
- [`GapTwo.Paired.paired_price`](../Lean/Proofs/PairedCost.lean#L45)

## moment-paired-sum

**The lower estimate for the transformed score**

- [`GapTwo.Paired.to_series`](../Lean/Proofs/PairedSeries.lean#L19)
- [`GapTwo.Paired.subtotal_formula`](../Lean/Proofs/PairedSeries.lean#L31)
- [`GapTwo.Paired.subtotal_lt`](../Lean/Proofs/PairedSeries.lean#L40)
- [`GapTwo.Paired.sum_lower`](../Lean/Proofs/PairedSeries.lean#L45)
- [`GapTwo.Paired.limit_bound`](../Lean/Proofs/PairedBound.lean#L17)
- [`GapTwo.Paired.adjusted`](../Lean/Proofs/PairedBound.lean#L31)
- [`GapTwo.Paired.fixed_rule`](../Lean/Proofs/PairedBound.lean#L39)
- [`GapTwo.Paired.finite_rule`](../Lean/Proofs/PairedBound.lean#L53)

## moment-paired-rule

**Keeping the larger of the two corrections from the same readings**

- [`GapTwo.Paired.coefficient`](../Lean/Proofs/PairedCrossover.lean#L17)
- [`GapTwo.Paired.first_credit`](../Lean/Proofs/PairedCrossover.lean#L22)
- [`GapTwo.Paired.first_pair_band`](../Lean/Proofs/PairedCrossover.lean#L26)
- [`GapTwo.Paired.equivalence`](../Lean/Proofs/PairedCrossover.lean#L39)
- [`GapTwo.Paired.better`](../Lean/Proofs/PairedCrossover.lean#L51)
- [`GapTwo.Paired.safe`](../Lean/Proofs/PairedCrossover.lean#L60)
- [`GapTwo.Paired.either`](../Lean/Proofs/PairedCrossover.lean#L66)
- [`GapTwo.Paired.adjust`](../Lean/Proofs/PairedSelect.lean#L22)
- [`GapTwo.Paired.enabled`](../Lean/Proofs/PairedSelect.lean#L34)
- [`GapTwo.Paired.selection`](../Lean/Proofs/PairedSelect.lean#L38)
- [`GapTwo.Paired.worksheet`](../Lean/Proofs/PairedSelect.lean#L60)

## moment-dual-plan

**Distributing the quota across two columns with a fixed drop budget**

- [`GapTwo.Paired.target_units`](../Lean/Proofs/PairedSplit.lean#L20)
- [`GapTwo.Paired.large_unit`](../Lean/Proofs/PairedSplit.lean#L24)
- [`GapTwo.Paired.portion_le`](../Lean/Proofs/PairedSplit.lean#L38)
- [`GapTwo.Paired.portion_ge`](../Lean/Proofs/PairedSplit.lean#L46)
- [`GapTwo.Paired.remaining`](../Lean/Proofs/PairedSplit.lean#L61)
- [`GapTwo.Paired.fits`](../Lean/Proofs/PairedQuota.lean#L17)
- [`GapTwo.Paired.covers`](../Lean/Proofs/PairedQuota.lean#L29)
- [`GapTwo.Paired.previous`](../Lean/Proofs/PairedQuota.lean#L40)
- [`GapTwo.Paired.total`](../Lean/Proofs/PairedQuota.lean#L60)
- [`GapTwo.Paired.valid`](../Lean/Proofs/PairedPlace.lean#L31)
- [`GapTwo.Paired.close_model`](../Lean/Proofs/PairedPlace.lean#L63)
- [`GapTwo.Paired.placed_bin`](../Lean/Proofs/PairedPlace.lean#L69)
- [`GapTwo.Paired.empty_zero`](../Lean/Proofs/PairedPlace.lean#L81)
- [`GapTwo.Paired.lead_counts`](../Lean/Proofs/PairedDemands.lean#L19)
- [`GapTwo.Paired.other_pair`](../Lean/Proofs/PairedDemands.lean#L25)
- [`GapTwo.Paired.supply_model`](../Lean/Proofs/PairedDemands.lean#L48)
- [`GapTwo.Paired.actual_base`](../Lean/Proofs/PairedBase.lean#L21)
- [`GapTwo.Paired.base_model`](../Lean/Proofs/PairedBase.lean#L26)

## moment-dual-price

**The cost of the split and the upper bound on its drop**

- [`GapTwo.Profile.reserved_price`](../Lean/Proofs/ProfileCutoff.lean#L14)
- [`GapTwo.Paired.price_split`](../Lean/Proofs/PairedPrice.lean#L19)
- [`GapTwo.Paired.value_at`](../Lean/Proofs/PairedPrice.lean#L40)
- [`GapTwo.Paired.under`](../Lean/Proofs/PairedPrice.lean#L50)
- [`GapTwo.Paired.split_drop`](../Lean/Proofs/PairedDrop.lean#L17)
- [`GapTwo.Paired.drop_bill`](../Lean/Proofs/PairedDrop.lean#L40)
- [`GapTwo.Paired.paid`](../Lean/Proofs/PairedMargin.lean#L19)
- [`GapTwo.Paired.drop_within`](../Lean/Proofs/PairedMargin.lean#L28)
- [`GapTwo.Paired.lead_positive`](../Lean/Proofs/PairedMargin.lean#L51)
- [`GapTwo.Paired.least_price`](../Lean/Proofs/PairedMargin.lean#L58)

## moment-dual-cutoff

**Exact limit of what two simultaneous trial bounds guarantee**

- [`GapTwo.Paired.adversary`](../Lean/Proofs/PairedFrontier.lean#L20)
- [`GapTwo.Paired.guaranteed`](../Lean/Proofs/PairedFrontier.lean#L41)
- [`GapTwo.Paired.exact_frontier`](../Lean/Proofs/PairedFrontier.lean#L66)
- [`GapTwo.Paired.drop_relation`](../Lean/Proofs/PairedPositive.lean#L17)
- [`GapTwo.Paired.positive_drop`](../Lean/Proofs/PairedPositive.lean#L24)
- [`GapTwo.Paired.strict_band`](../Lean/Proofs/PairedPositive.lean#L38)

## moment-cross

**Two scores at different scales**

- [`GapTwo.Cross.residual_drop`](../Lean/Proofs/CrossCharge.lean#L18)
- [`GapTwo.Cross.lead_drop`](../Lean/Proofs/CrossCharge.lean#L26)
- [`GapTwo.Cross.rescale`](../Lean/Proofs/CrossCharge.lean#L34)
- [`GapTwo.Cross.trans_cost`](../Lean/Proofs/CrossCharge.lean#L42)
- [`GapTwo.Cross.transferred`](../Lean/Proofs/CrossCharge.lean#L51)
- [`GapTwo.Cross.use_both`](../Lean/Proofs/CrossBound.lean#L20)
- [`GapTwo.Cross.lower_count`](../Lean/Proofs/CrossBound.lean#L50)
- [`GapTwo.Cross.actual`](../Lean/Proofs/CrossBound.lean#L63)
- [`GapTwo.Cross.compare_wt`](../Lean/Proofs/CrossSmall.lean#L20)
- [`GapTwo.Cross.deduction_small`](../Lean/Proofs/CrossSmall.lean#L29)
- [`GapTwo.Cross.shifted_small`](../Lean/Proofs/CrossSmall.lean#L38)
- [`GapTwo.Cross.both_small`](../Lean/Proofs/CrossSmall.lean#L47)
- [`GapTwo.Cross.stocked`](../Lean/Proofs/CrossData.lean#L40)
- [`GapTwo.Cross.ample`](../Lean/Proofs/CrossData.lean#L44)
- [`GapTwo.Cross.can_pass`](../Lean/Proofs/CrossData.lean#L51)
- [`GapTwo.Cross.compatible_rows`](../Lean/Proofs/CrossData.lean#L82)
- [`GapTwo.Cross.isolated`](../Lean/Proofs/CrossTwo.lean#L20)
- [`GapTwo.Cross.not_half`](../Lean/Proofs/CrossTwo.lean#L43)
- [`GapTwo.Cross.not_quarter`](../Lean/Proofs/CrossTwo.lean#L48)
- [`GapTwo.Cross.combined`](../Lean/Proofs/CrossTwo.lean#L55)
- [`GapTwo.Cross.example_pair`](../Lean/Proofs/CrossTwo.lean#L64)

## moment-orders

**Two odd orders without a separate bound on the drop**

- [`GapTwo.Cross.charge_pos`](../Lean/Proofs/CrossOrder.lean#L18)
- [`GapTwo.Cross.one_degree`](../Lean/Proofs/CrossOrder.lean#L25)
- [`GapTwo.Cross.ratio_pos`](../Lean/Proofs/CrossOrder.lean#L38)
- [`GapTwo.Cross.factor`](../Lean/Proofs/CrossOrder.lean#L42)
- [`GapTwo.Cross.relative`](../Lean/Proofs/CrossOrder.lean#L47)
- [`GapTwo.Cross.between`](../Lean/Proofs/CrossOrder.lean#L55)
- [`GapTwo.Cross.higher`](../Lean/Proofs/CrossUpgrade.lean#L18)
- [`GapTwo.Cross.upgrade`](../Lean/Proofs/CrossUpgrade.lean#L53)
- [`GapTwo.Cross.alone`](../Lean/Proofs/CrossOrders.lean#L20)
- [`GapTwo.Cross.first_alone`](../Lean/Proofs/CrossOrders.lean#L37)
- [`GapTwo.Cross.third_alone`](../Lean/Proofs/CrossOrders.lean#L42)
- [`GapTwo.Cross.combined_orders`](../Lean/Proofs/CrossOrders.lean#L49)
- [`GapTwo.Cross.example_orders`](../Lean/Proofs/CrossOrders.lean#L58)

## moment-sim

**One integer table for all the score bounds**

- [`GapTwo.Cross.PlanAt.left`](../Lean/Proofs/CrossBudget.lean#L43)
- [`GapTwo.Cross.PlanAt.scale_ok`](../Lean/Proofs/CrossBudget.lean#L47)
- [`GapTwo.Cross.PlanAt.ordinary`](../Lean/Proofs/CrossBudget.lean#L62)
- [`GapTwo.Cross.PlanAt.split`](../Lean/Proofs/CrossBudget.lean#L70)
- [`GapTwo.Cross.PlanAt.room`](../Lean/Proofs/CrossBudget.lean#L82)
- [`GapTwo.Cross.PlanAt.fits`](../Lean/Proofs/CrossLayout.lean#L21)
- [`GapTwo.Cross.PlanAt.feasible`](../Lean/Proofs/CrossLayout.lean#L50)
- [`GapTwo.Cross.PlanAt.similar`](../Lean/Proofs/CrossLayout.lean#L80)
- [`GapTwo.Cross.PlanAt.contents`](../Lean/Proofs/CrossLayout.lean#L87)
- [`GapTwo.Cross.PlanAt.ahead`](../Lean/Proofs/CrossValid.lean#L21)
- [`GapTwo.Cross.PlanAt.together`](../Lean/Proofs/CrossValid.lean#L36)
- [`GapTwo.Cross.PlanAt.covers`](../Lean/Proofs/CrossValid.lean#L48)
- [`GapTwo.Cross.PlanAt.base`](../Lean/Proofs/CrossValid.lean#L62)
- [`GapTwo.Cross.PlanAt.accepted`](../Lean/Proofs/CrossValid.lean#L68)
- [`GapTwo.Cross.PlanAt.zero_count`](../Lean/Proofs/CrossValid.lean#L70)
- [`GapTwo.Cross.PlanAt.range_z`](../Lean/Proofs/CrossPrice.lean#L24)
- [`GapTwo.Cross.PlanAt.price_pos`](../Lean/Proofs/CrossPrice.lean#L30)
- [`GapTwo.Cross.PlanAt.per_term`](../Lean/Proofs/CrossPrice.lean#L35)
- [`GapTwo.Cross.PlanAt.cost`](../Lean/Proofs/CrossPrice.lean#L60)
- [`GapTwo.Cross.PlanAt.tail`](../Lean/Proofs/CrossSlack.lean#L21)
- [`GapTwo.Cross.PlanAt.below`](../Lean/Proofs/CrossSlack.lean#L32)
- [`GapTwo.Cross.PlanAt.deficit`](../Lean/Proofs/CrossSlack.lean#L50)
- [`GapTwo.Cross.PlanAt.bill`](../Lean/Proofs/CrossCap.lean#L21)
- [`GapTwo.Cross.PlanAt.capped`](../Lean/Proofs/CrossCap.lean#L44)

## moment-limit

**A fixed pair gives the exact joint guarantee**

- [`GapTwo.Cross.quota_bounds`](../Lean/Proofs/CrossRule.lean#L28)
- [`GapTwo.Cross.quota_cap`](../Lean/Proofs/CrossRule.lean#L39)
- [`GapTwo.Cross.rescaled`](../Lean/Proofs/CrossRule.lean#L44)
- [`GapTwo.Cross.simple`](../Lean/Proofs/CrossRule.lean#L50)
- [`GapTwo.Cross.by_pair`](../Lean/Proofs/CrossRule.lean#L60)
- [`GapTwo.Cross.sufficient`](../Lean/Proofs/CrossRule.lean#L85)
- [`GapTwo.Cross.least`](../Lean/Proofs/CrossThreshold.lean#L22)
- [`GapTwo.Cross.configure`](../Lean/Proofs/CrossThreshold.lean#L28)
- [`GapTwo.Cross.PlanAt.accepts`](../Lean/Proofs/CrossThreshold.lean#L43)
- [`GapTwo.Cross.PlanAt.from_pair`](../Lean/Proofs/CrossThreshold.lean#L60)
- [`GapTwo.Cross.witness`](../Lean/Proofs/CrossExact.lean#L20)
- [`GapTwo.Cross.exact_rule`](../Lean/Proofs/CrossExact.lean#L42)
- [`GapTwo.Cross.two_suffice`](../Lean/Proofs/CrossExact.lean#L52)
- [`GapTwo.Cross.real_count`](../Lean/Proofs/CrossExact.lean#L69)
- [`GapTwo.Cross.real_goal`](../Lean/Proofs/CrossExact.lean#L74)
- [`GapTwo.Cross.find`](../Lean/Proofs/CrossSelect.lean#L24)
- [`GapTwo.Cross.partner_mem`](../Lean/Proofs/CrossSelect.lean#L30)
- [`GapTwo.Cross.dominates`](../Lean/Proofs/CrossSelect.lean#L37)
- [`GapTwo.Cross.linear_rule`](../Lean/Proofs/CrossSelect.lean#L61)
- [`GapTwo.Cross.fixed_pair`](../Lean/Proofs/CrossSelect.lean#L71)
- [`GapTwo.Cross.two_scales`](../Lean/Proofs/CrossDigits.lean#L18)
- [`GapTwo.Cross.third_band`](../Lean/Proofs/CrossDigits.lean#L34)
- [`GapTwo.Cross.two_orders`](../Lean/Proofs/CrossDigits.lean#L43)

## moment-composite-upper

**An upper estimate on the two-factor count from one difference**

- [`GapTwo.Composite.first_sum`](../Lean/Proofs/CompositePositive.lean#L18)
- [`GapTwo.Composite.cost`](../Lean/Proofs/CompositePositive.lean#L39)
- [`GapTwo.Composite.first_lower`](../Lean/Proofs/CompositeCount.lean#L19)
- [`GapTwo.Composite.linear`](../Lean/Proofs/CompositeCount.lean#L44)
- [`GapTwo.Composite.partners_table`](../Lean/Proofs/CompositeCount.lean#L50)
- [`GapTwo.Composite.partners`](../Lean/Proofs/CompositeCount.lean#L72)
- [`GapTwo.Composite.algebra`](../Lean/Proofs/CompositeJoin.lean#L21)
- [`GapTwo.Composite.usable`](../Lean/Proofs/CompositeJoin.lean#L45)

## moment-composite-drop

**The rule that scores only composite partners**

- [`GapTwo.Composite.force`](../Lean/Proofs/CompositeRule.lean#L18)
- [`GapTwo.Composite.closed`](../Lean/Proofs/CompositeRule.lean#L28)
- [`GapTwo.Composite.decimal`](../Lean/Proofs/CompositeRule.lean#L35)
- [`GapTwo.Composite.drop_count`](../Lean/Proofs/CompositeRule.lean#L48)
- [`GapTwo.Composite.three`](../Lean/Proofs/CompositeRule.lean#L56)
- [`GapTwo.Composite.composite_criterion`](../Lean/Proofs/CompositeRule.lean#L61)
- [`GapTwo.Composite.inside`](../Lean/Proofs/CompositeSheet.lean#L25)
- [`GapTwo.Composite.ceiling`](../Lean/Proofs/CompositeSheet.lean#L32)
- [`GapTwo.Composite.trial`](../Lean/Proofs/CompositeSheet.lean#L40)
- [`GapTwo.Composite.eleven`](../Lean/Proofs/CompositeSheet.lean#L46)

## moment-composite-floor

**Lower limit on the contribution of composite partners**

- [`GapTwo.Composite.no_free_drop`](../Lean/Proofs/CompositeFloor.lean#L18)
- [`GapTwo.Composite.floor_limit`](../Lean/Proofs/CompositeFloor.lean#L31)
- [`GapTwo.Composite.sheet_floor`](../Lean/Proofs/CompositeFloor.lean#L37)
- [`GapTwo.Composite.floor_decimal`](../Lean/Proofs/CompositeFloor.lean#L44)
- [`GapTwo.Composite.compatible`](../Lean/Proofs/CompositeFloor.lean#L52)

## moment-sweep-model

**One integer comparison for every scale in the sweep**

- [`GapTwo.Multi.rounding_up`](../Lean/Proofs/MultiStock.lean#L29)
- [`GapTwo.Multi.enough`](../Lean/Proofs/MultiStock.lean#L34)
- [`GapTwo.Multi.stock_fits`](../Lean/Proofs/MultiStock.lean#L52)
- [`GapTwo.Multi.feasible`](../Lean/Proofs/MultiLayout.lean#L27)
- [`GapTwo.Multi.similar`](../Lean/Proofs/MultiLayout.lean#L57)
- [`GapTwo.Multi.contents`](../Lean/Proofs/MultiLayout.lean#L64)
- [`GapTwo.Multi.two_base`](../Lean/Proofs/MultiLayout.lean#L76)
- [`GapTwo.Multi.next_pair`](../Lean/Proofs/MultiLayout.lean#L83)
- [`GapTwo.Multi.adjacent`](../Lean/Proofs/MultiLayout.lean#L100)

## moment-sweep-price

**Uniform control of the composite score over a compact interval**

- [`GapTwo.Multi.by_labels`](../Lean/Proofs/MultiWeights.lean#L23)
- [`GapTwo.Multi.bounds`](../Lean/Proofs/MultiWeights.lean#L28)
- [`GapTwo.Multi.small`](../Lean/Proofs/MultiWeights.lean#L34)
- [`GapTwo.Multi.components`](../Lean/Proofs/MultiWeights.lean#L38)
- [`GapTwo.Multi.entry`](../Lean/Proofs/MultiWeights.lean#L43)
- [`GapTwo.Multi.main_cost`](../Lean/Proofs/MultiWeights.lean#L53)
- [`GapTwo.Multi.rebate_three`](../Lean/Proofs/MultiWeights.lean#L60)
- [`GapTwo.Multi.schedule`](../Lean/Proofs/MultiBill.lean#L19)
- [`GapTwo.Multi.paid_sum`](../Lean/Proofs/MultiBill.lean#L31)
- [`GapTwo.Multi.first_round`](../Lean/Proofs/MultiBill.lean#L45)
- [`GapTwo.Multi.split_level`](../Lean/Proofs/MultiExpense.lean#L21)
- [`GapTwo.Multi.partial_cost`](../Lean/Proofs/MultiExpense.lean#L26)
- [`GapTwo.Multi.labeled`](../Lean/Proofs/MultiExpense.lean#L39)
- [`GapTwo.Multi.simultaneous`](../Lean/Proofs/MultiUniform.lean#L22)
- [`GapTwo.Multi.all_scales`](../Lean/Proofs/MultiUniform.lean#L55)
- [`GapTwo.Multi.calculator`](../Lean/Proofs/MultiUniform.lean#L67)

## moment-sweep-exact

**Sharp test for a joint set of upper bounds and its consistency**

- [`GapTwo.Multi.individual`](../Lean/Proofs/MultiExact.lean#L28)
- [`GapTwo.Multi.best_single`](../Lean/Proofs/MultiExact.lean#L48)
- [`GapTwo.Multi.real_primes`](../Lean/Proofs/MultiExact.lean#L67)
- [`GapTwo.Multi.necessary`](../Lean/Proofs/MultiFeasible.lean#L19)
- [`GapTwo.Multi.viable`](../Lean/Proofs/MultiFeasible.lean#L36)
- [`GapTwo.Multi.single`](../Lean/Proofs/MultiFeasible.lean#L55)

## moment-sweep-three

**The three proposed upper bounds in the example**

- [`GapTwo.Multi.trial_scales`](../Lean/Proofs/MultiExample.lean#L22)
- [`GapTwo.Multi.interval`](../Lean/Proofs/MultiExample.lean#L27)
- [`GapTwo.Multi.trial_prices`](../Lean/Proofs/MultiExample.lean#L34)
- [`GapTwo.Multi.shift_base`](../Lean/Proofs/MultiExample.lean#L45)
- [`GapTwo.Multi.three_bounds`](../Lean/Proofs/MultiExample.lean#L48)

## moment-sift-rule

**A smaller penalty when the first factor is known**

- [`GapTwo.Sift.gain_identity`](../Lean/Proofs/SiftBound.lean#L19)
- [`GapTwo.Sift.real_bound`](../Lean/Proofs/SiftBound.lean#L24)
- [`GapTwo.Sift.guaranteed`](../Lean/Proofs/SiftBound.lean#L29)
- [`GapTwo.Sift.dominates`](../Lean/Proofs/SiftBound.lean#L39)
- [`GapTwo.Sift.covers_old`](../Lean/Proofs/SiftBound.lean#L50)
- [`GapTwo.Sift.fraction`](../Lean/Proofs/SiftRebate.lean#L22)
- [`GapTwo.Sift.accounting`](../Lean/Proofs/SiftRebate.lean#L30)
- [`GapTwo.Sift.adjusted`](../Lean/Proofs/SiftRebate.lean#L39)
- [`GapTwo.Sift.paid_back`](../Lean/Proofs/SiftRebate.lean#L48)

## moment-sift-joint

**What a bound on the difference adds to the group bounds**

- [`GapTwo.Sift.whole_column`](../Lean/Proofs/SiftBudget.lean#L17)
- [`GapTwo.Sift.column_fixed`](../Lean/Proofs/SiftBudget.lean#L34)
- [`GapTwo.Sift.split_count`](../Lean/Proofs/SiftBudget.lean#L46)
- [`GapTwo.Sift.projected`](../Lean/Proofs/SiftJoint.lean#L21)
- [`GapTwo.Sift.realize`](../Lean/Proofs/SiftJoint.lean#L29)
- [`GapTwo.Sift.unbounded_test`](../Lean/Proofs/SiftThreshold.lean#L18)
- [`GapTwo.Sift.exact_cut`](../Lean/Proofs/SiftThreshold.lean#L25)
- [`GapTwo.Sift.feasible`](../Lean/Proofs/SiftThreshold.lean#L43)
- [`GapTwo.Sift.table`](../Lean/Proofs/SiftReal.lean#L20)
- [`GapTwo.Sift.prime_count`](../Lean/Proofs/SiftReal.lean#L39)
- [`GapTwo.Sift.primes`](../Lean/Proofs/SiftReal.lean#L52)
- [`GapTwo.Sift.two_sources`](../Lean/Proofs/SiftReal.lean#L64)
- [`GapTwo.Sift.only_two`](../Lean/Proofs/SiftFeed.lean#L17)
- [`GapTwo.Sift.printed`](../Lean/Proofs/SiftFeed.lean#L29)
- [`GapTwo.Sift.necessary`](../Lean/Proofs/SiftFeed.lean#L38)
- [`GapTwo.Sift.feed`](../Lean/Proofs/SiftFeed.lean#L53)
- [`GapTwo.Sift.list`](../Lean/Proofs/SiftFeed.lean#L58)
- [`GapTwo.Sift.apply_list`](../Lean/Proofs/SiftFeed.lean#L67)
- [`GapTwo.Sift.example_budget`](../Lean/Proofs/SiftWorksheet.lean#L16)
- [`GapTwo.Sift.example_ends`](../Lean/Proofs/SiftWorksheet.lean#L24)
- [`GapTwo.Sift.worksheet`](../Lean/Proofs/SiftWorksheet.lean#L40)

## moment-chen-width

**How much room is left in the table of actual prime counts**

- [`GapTwo.Chen.rich_pair`](../Lean/Proofs/ChenWidth.lean#L28)
- [`GapTwo.Chen.separation`](../Lean/Proofs/ChenWidth.lean#L48)
- [`GapTwo.Chen.certifies`](../Lean/Proofs/ChenWidth.lean#L65)

## moment-exchange

**Exchange of the constant for occupied columns**

- [`GapTwo.Lift.interpolate`](../Lean/Proofs/LiftInterpolate.lean#L21)
- [`GapTwo.Lift.reserve_limit`](../Lean/Proofs/LiftReserve.lean#L31)
- [`GapTwo.Lift.rate_zero`](../Lean/Proofs/LiftReserve.lean#L49)
- [`GapTwo.Lift.represent`](../Lean/Proofs/LiftRepresent.lean#L22)
- [`GapTwo.Lift.weights_exist`](../Lean/Proofs/LiftRepresent.lean#L72)
- [`GapTwo.Lift.bin_zero`](../Lean/Proofs/LiftHistogram.lean#L20)
- [`GapTwo.Lift.bin_reading`](../Lean/Proofs/LiftHistogram.lean#L28)
- [`GapTwo.Lift.bin_count`](../Lean/Proofs/LiftHistogram.lean#L36)
- [`GapTwo.Lift.three_bins`](../Lean/Proofs/LiftHistogram.lean#L46)
- [`GapTwo.Lift.many_columns`](../Lean/Proofs/LiftHeavy.lean#L39)
- [`GapTwo.Lift.uniform_weights`](../Lean/Proofs/LiftChooseBins.lean#L12)
- [`GapTwo.Lift.choose_columns`](../Lean/Proofs/LiftChooseBins.lean#L32)
- [`GapTwo.Lift.exchange`](../Lean/Proofs/LiftTransfer.lean#L58)
- [`GapTwo.Lift.exchange_of_columns`](../Lean/Proofs/LiftTransfer.lean#L23)

## moment-ambiguity

**Indistinguishability with integer counts and the exact population**

- [`GapTwo.Lift.integer_columns`](../Lean/Proofs/LiftRound.lean#L14)
- [`GapTwo.Lift.rounding_error`](../Lean/Proofs/LiftRound.lean#L37)
- [`GapTwo.Lift.perturb`](../Lean/Proofs/LiftPatch.lean#L44)
- [`GapTwo.Lift.ambiguity_of_transfer`](../Lean/Proofs/LiftAmbiguity.lean#L21)
- [`GapTwo.Lift.ambiguity`](../Lean/Proofs/LiftAmbiguity.lean#L44)
- [`GapTwo.Lift.ambiguity_power`](../Lean/Proofs/LiftAmbiguity.lean#L49)
- [`GapTwo.Lift.certificate_cost`](../Lean/Proofs/LiftAmbiguity.lean#L58)
- [`GapTwo.Lift.uncertainty`](../Lean/Proofs/LiftAmbiguity.lean#L69)

## moment-divisor-rule

**A score using only proper divisors in the signed term**

- [`GapTwo.Mirror.all_divisors`](../Lean/Proofs/MirrorCharges.lean#L28)
- [`GapTwo.Mirror.no_endpoint`](../Lean/Proofs/MirrorCharges.lean#L25)
- [`GapTwo.Mirror.divide`](../Lean/Proofs/MirrorCharges.lean#L35)
- [`GapTwo.Mirror.no_charge`](../Lean/Proofs/MirrorCharges.lean#L50)
- [`GapTwo.Mirror.prime_payout`](../Lean/Proofs/MirrorCharges.lean#L58)
- [`GapTwo.Mirror.power_payout`](../Lean/Proofs/MirrorCharges.lean#L61)
- [`GapTwo.Mirror.precise`](../Lean/Proofs/MirrorSingle.lean#L23)
- [`GapTwo.Mirror.overpayment`](../Lean/Proofs/MirrorSingle.lean#L34)
- [`GapTwo.Mirror.two_totals`](../Lean/Proofs/MirrorBridge.lean#L44)
- [`GapTwo.Mirror.direct`](../Lean/Proofs/MirrorBridge.lean#L53)
- [`GapTwo.Mirror.examples`](../Lean/Proofs/MirrorExample.lean#L17)

## moment-divisor-BV

**One estimate valid at every cutoff in the distribution range**

- [`GapTwo.Mirror.suffix`](../Lean/Proofs/MirrorSuffix.lean#L94)
- [`GapTwo.Mirror.summation`](../Lean/Proofs/MirrorAbel.lean#L29)
- [`GapTwo.Mirror.by_parts`](../Lean/Proofs/MirrorAbel.lean#L47)
- [`GapTwo.Mirror.individual`](../Lean/Proofs/MirrorToll.lean#L23)
- [`GapTwo.Mirror.estimate`](../Lean/Proofs/MirrorToll.lean#L39)
- [`GapTwo.Mirror.toll_control`](../Lean/Proofs/MirrorToll.lean#L52)
- [`GapTwo.Mirror.powers`](../Lean/Proofs/MirrorPowers.lean#L24)
- [`GapTwo.Mirror.small_powers`](../Lean/Proofs/MirrorScale.lean#L26)
- [`GapTwo.Mirror.simultaneous`](../Lean/Proofs/MirrorUniform.lean#L19)
- [`GapTwo.Mirror.below`](../Lean/Proofs/MirrorUniform.lean#L39)

## moment-divisor-target

**Transferring a surplus to a count and the limitation of optimizing the cutoff**

- [`GapTwo.Mirror.exact_exchange`](../Lean/Proofs/MirrorUniform.lean#L56)
- [`GapTwo.Mirror.implication`](../Lean/Proofs/MirrorBridge.lean#L18)
- [`GapTwo.Mirror.stable`](../Lean/Proofs/MirrorBridge.lean#L32)
- [`GapTwo.Mirror.subtract`](../Lean/Proofs/MirrorWorksheet.lean#L22)
- [`GapTwo.Mirror.worksheet`](../Lean/Proofs/MirrorWorksheet.lean#L27)
- [`GapTwo.Mirror.hundredth`](../Lean/Proofs/MirrorWorksheet.lean#L36)
- [`GapTwo.Mirror.overshoot`](../Lean/Proofs/MirrorWorksheet.lean#L42)

## moment-divisor-pair

**An exact main term from a mixture of logarithmic divisor sums**

- [`GapTwo.Mirror.zero_mass`](../Lean/Proofs/MirrorPair.lean#L23)
- [`GapTwo.Mirror.at_cut`](../Lean/Proofs/MirrorPair.lean#L28)
- [`GapTwo.Mirror.on_squarefree`](../Lean/Proofs/MirrorWeights.lean#L32)
- [`GapTwo.Mirror.inverse`](../Lean/Proofs/MirrorWeights.lean#L41)
- [`GapTwo.Mirror.mul`](../Lean/Proofs/MirrorWeights.lean#L25)
- [`GapTwo.Mirror.cancel`](../Lean/Proofs/MirrorCancel.lean#L35)
- [`GapTwo.Mirror.main`](../Lean/Proofs/MirrorMain.lean#L21)
- [`GapTwo.Mirror.short_total`](../Lean/Proofs/MirrorSum.lean#L40)
- [`GapTwo.Mirror.mixed`](../Lean/Proofs/MirrorSum.lean#L19)
- [`GapTwo.Mirror.cost`](../Lean/Proofs/MirrorError.lean#L23)
- [`GapTwo.Mirror.uniform`](../Lean/Proofs/MirrorError.lean#L43)
- [`GapTwo.Mirror.margin`](../Lean/Proofs/MirrorScore.lean#L17)
- [`GapTwo.Mirror.surrogate`](../Lean/Proofs/MirrorScore.lean#L33)

## moment-divisor-weight

**Finite bounds for the total weight and its limiting coefficient**

- [`GapTwo.Mirror.product`](../Lean/Proofs/MirrorMass.lean#L46)
- [`GapTwo.Mirror.end_eq`](../Lean/Proofs/MirrorAdjust.lean#L57)
- [`GapTwo.Mirror.step`](../Lean/Proofs/MirrorStep.lean#L47)
- [`GapTwo.Mirror.upper_step`](../Lean/Proofs/MirrorStep.lean#L65)
- [`GapTwo.Mirror.base_bounds`](../Lean/Proofs/MirrorHarmonic.lean#L56)
- [`GapTwo.Mirror.lower_step`](../Lean/Proofs/MirrorBounds.lean#L39)
- [`GapTwo.Mirror.endpoints`](../Lean/Proofs/MirrorFinite.lean#L57)
- [`GapTwo.Mirror.tax_eq`](../Lean/Proofs/MirrorFinite.lean#L47)
- [`GapTwo.Mirror.factor_eq`](../Lean/Proofs/MirrorFinite.lean#L38)
- [`GapTwo.Mirror.payment`](../Lean/Proofs/MirrorTelescope.lean#L15)
- [`GapTwo.Mirror.budget`](../Lean/Proofs/MirrorTelescope.lean#L35)
- [`GapTwo.Mirror.euler`](../Lean/Proofs/MirrorEuler.lean#L17)
- [`GapTwo.Mirror.product_limit`](../Lean/Proofs/MirrorEuler.lean#L32)
- [`GapTwo.Mirror.product_step`](../Lean/Proofs/MirrorEuler.lean#L39)
- [`GapTwo.Mirror.partial_bounds`](../Lean/Proofs/MirrorScaleBound.lean#L13)
- [`GapTwo.Mirror.scale_bound`](../Lean/Proofs/MirrorScaleBound.lean#L30)

## moment-divisor-share

**What a percentage of the mixed sum means for the count**

- [`GapTwo.Mirror.scale_limit`](../Lean/Proofs/MirrorRatio.lean#L21)
- [`GapTwo.Mirror.normalization`](../Lean/Proofs/MirrorRatio.lean#L38)
- [`GapTwo.Mirror.adjust_limit`](../Lean/Proofs/MirrorRatio.lean#L47)
- [`GapTwo.Mirror.accuracy`](../Lean/Proofs/MirrorAccuracy.lean#L58)
- [`GapTwo.Mirror.conversion`](../Lean/Proofs/MirrorConvert.lean#L32)

## moment-screen

**Screening any selection of small primes with one cost per modulus**

- [`GapTwo.Screen.distinct`](../Lean/Proofs/ScreenPanel.lean#L24)
- [`GapTwo.Screen.included`](../Lean/Proofs/ScreenPanel.lean#L39)
- [`GapTwo.Screen.budget`](../Lean/Proofs/ScreenPanel.lean#L48)
- [`GapTwo.Screen.expand`](../Lean/Proofs/ScreenRows.lean#L27)
- [`GapTwo.Screen.difference`](../Lean/Proofs/ScreenRows.lean#L43)
- [`GapTwo.Screen.count_once`](../Lean/Proofs/ScreenCost.lean#L19)
- [`GapTwo.Screen.panel_range`](../Lean/Proofs/ScreenCost.lean#L43)
- [`GapTwo.Screen.joint`](../Lean/Proofs/ScreenCost.lean#L58)
- [`GapTwo.Screen.mu_bound`](../Lean/Proofs/ScreenExact.lean#L26)
- [`GapTwo.Screen.sieve`](../Lean/Proofs/ScreenExact.lean#L30)
- [`GapTwo.Screen.local_actual`](../Lean/Proofs/ScreenExact.lean#L46)
- [`GapTwo.Screen.small_eq`](../Lean/Proofs/ScreenExact.lean#L57)
- [`GapTwo.Screen.keep_primes`](../Lean/Proofs/ScreenExact.lean#L70)
- [`GapTwo.Screen.identity`](../Lean/Proofs/ScreenResult.lean#L19)
- [`GapTwo.Screen.extras`](../Lean/Proofs/ScreenResult.lean#L27)
- [`GapTwo.Screen.precision`](../Lean/Proofs/ScreenResult.lean#L33)
- [`GapTwo.Screen.removed`](../Lean/Proofs/ScreenResult.lean#L55)

## moment-screen-tail

**The first omitted group controls the pointwise and aggregate error**

- [`GapTwo.Screen.pack_bound`](../Lean/Proofs/ScreenPack.lean#L28)
- [`GapTwo.Screen.expand_mask`](../Lean/Proofs/ScreenPack.lean#L42)
- [`GapTwo.Screen.fringe_value`](../Lean/Proofs/ScreenPack.lean#L56)
- [`GapTwo.Screen.short_value`](../Lean/Proofs/ScreenPack.lean#L61)
- [`GapTwo.Screen.cancellation`](../Lean/Proofs/ScreenRemainder.lean#L20)
- [`GapTwo.Screen.allowed`](../Lean/Proofs/ScreenRemainder.lean#L39)
- [`GapTwo.Screen.cutoff_error`](../Lean/Proofs/ScreenRemainder.lean#L53)
- [`GapTwo.Screen.ticket`](../Lean/Proofs/ScreenDominate.lean#L21)
- [`GapTwo.Screen.volume_bound`](../Lean/Proofs/ScreenDominate.lean#L27)
- [`GapTwo.Screen.pay`](../Lean/Proofs/ScreenDominate.lean#L41)
- [`GapTwo.Screen.all_pay`](../Lean/Proofs/ScreenDominate.lean#L57)
- [`GapTwo.Screen.pointwise`](../Lean/Proofs/ScreenRealError.lean#L19)
- [`GapTwo.Screen.actual_error`](../Lean/Proofs/ScreenRealError.lean#L49)
- [`GapTwo.Screen.coeff`](../Lean/Proofs/ScreenModel.lean#L27)
- [`GapTwo.Screen.model_error`](../Lean/Proofs/ScreenModel.lean#L32)
- [`GapTwo.Screen.fringe_cost`](../Lean/Proofs/ScreenModel.lean#L49)
- [`GapTwo.Screen.tail_bound`](../Lean/Proofs/ScreenModel.lean#L60)

## moment-screen-uniform

**A growing exclusion list with any prescribed logarithmic accuracy**

- [`GapTwo.Screen.cover`](../Lean/Proofs/ScreenVolume.lean#L20)
- [`GapTwo.Screen.full`](../Lean/Proofs/ScreenVolume.lean#L30)
- [`GapTwo.Screen.spare`](../Lean/Proofs/ScreenVolume.lean#L49)
- [`GapTwo.Screen.v01`](../Lean/Proofs/ScreenVolume.lean#L62)
- [`GapTwo.Screen.supply`](../Lean/Proofs/ScreenTrade.lean#L20)
- [`GapTwo.Screen.trade`](../Lean/Proofs/ScreenTrade.lean#L38)
- [`GapTwo.Screen.retain`](../Lean/Proofs/ScreenNet.lean#L26)
- [`GapTwo.Screen.account`](../Lean/Proofs/ScreenNet.lean#L40)
- [`GapTwo.Screen.ledger`](../Lean/Proofs/ScreenNet.lean#L50)
- [`GapTwo.Screen.charge_bound`](../Lean/Proofs/ScreenScale.lean#L22)
- [`GapTwo.Screen.large_enough`](../Lean/Proofs/ScreenScale.lean#L29)
- [`GapTwo.Screen.general`](../Lean/Proofs/ScreenUniform.lean#L22)
- [`GapTwo.Screen.uniform`](../Lean/Proofs/ScreenUniform.lean#L38)

## moment-screen-depth

**The number of survivors and their maximum possible factor count**

- [`GapTwo.Screen.first_income`](../Lean/Proofs/ScreenSupply.lean#L28)
- [`GapTwo.Screen.first_size`](../Lean/Proofs/ScreenSupply.lean#L31)
- [`GapTwo.Screen.census_error`](../Lean/Proofs/ScreenSupply.lean#L39)
- [`GapTwo.Screen.estimate`](../Lean/Proofs/ScreenSupply.lean#L53)
- [`GapTwo.Screen.payment`](../Lean/Proofs/ScreenRoot.lean#L26)
- [`GapTwo.Screen.big`](../Lean/Proofs/ScreenRoot.lean#L42)
- [`GapTwo.Screen.cut`](../Lean/Proofs/ScreenRoot.lean#L48)
- [`GapTwo.Screen.panel_range_of`](../Lean/Proofs/ScreenCensus.lean#L20)
- [`GapTwo.Screen.rough_census`](../Lean/Proofs/ScreenCensus.lean#L30)
- [`GapTwo.Screen.eligible`](../Lean/Proofs/ScreenCensus.lean#L46)
- [`GapTwo.Screen.above`](../Lean/Proofs/ScreenDegree.lean#L20)
- [`GapTwo.Screen.high_prod`](../Lean/Proofs/ScreenDegree.lean#L38)
- [`GapTwo.Screen.degree_bound`](../Lean/Proofs/ScreenDegree.lean#L50)

## moment-screen-circle

**Recovering the count with cosine sums, exactly and asymptotically**

- [`GapTwo.Screen.root_identity`](../Lean/Proofs/ScreenCircle.lean#L28)
- [`GapTwo.Screen.projection`](../Lean/Proofs/ScreenCircle.lean#L51)
- [`GapTwo.Screen.primary`](../Lean/Proofs/ScreenCircle.lean#L63)
- [`GapTwo.Screen.no_aliases`](../Lean/Proofs/ScreenSplit.lean#L19)
- [`GapTwo.Screen.exact`](../Lean/Proofs/ScreenSplit.lean#L29)
- [`GapTwo.Screen.scale_error`](../Lean/Proofs/ScreenSplit.lean#L34)
- [`GapTwo.Screen.recover`](../Lean/Proofs/ScreenSplit.lean#L43)
- [`GapTwo.Screen.half_sum`](../Lean/Proofs/ScreenHalf.lean#L29)
- [`GapTwo.Screen.half_phase`](../Lean/Proofs/ScreenHalf.lean#L42)
- [`GapTwo.Screen.half_exact`](../Lean/Proofs/ScreenHalf.lean#L52)
- [`GapTwo.Screen.half_recover`](../Lean/Proofs/ScreenHalf.lean#L58)

## moment-screen-limit

**An explicit sufficient lower bound for the normalized cosine sum**

- [`GapTwo.Screen.decreasing`](../Lean/Proofs/ScreenEuler.lean#L20)
- [`GapTwo.Screen.shifted_upper`](../Lean/Proofs/ScreenEuler.lean#L32)
- [`GapTwo.Screen.value_floor`](../Lean/Proofs/ScreenEuler.lean#L39)
- [`GapTwo.Screen.depth_ok`](../Lean/Proofs/ScreenWindow.lean#L25)
- [`GapTwo.Screen.order_growth`](../Lean/Proofs/ScreenWindow.lean#L29)
- [`GapTwo.Screen.thin_width`](../Lean/Proofs/ScreenWindow.lean#L36)
- [`GapTwo.Screen.edge_growth`](../Lean/Proofs/ScreenWindow.lean#L53)
- [`GapTwo.Screen.center_limit`](../Lean/Proofs/ScreenLimit.lean#L19)
- [`GapTwo.Screen.error_limit`](../Lean/Proofs/ScreenLimit.lean#L40)
- [`GapTwo.Screen.limit`](../Lean/Proofs/ScreenLimit.lean#L60)
- [`GapTwo.Screen.margin`](../Lean/Proofs/ScreenCriterion.lean#L19)
- [`GapTwo.Screen.enough`](../Lean/Proofs/ScreenCriterion.lean#L32)
- [`GapTwo.Screen.small_margin`](../Lean/Proofs/ScreenCriterion.lean#L39)
- [`GapTwo.Screen.if_finite`](../Lean/Proofs/ScreenCriterion.lean#L54)

## moment-screen-test

**A certified one-sided test with an explicit numerical endpoint**

- [`GapTwo.Screen.worksheet`](../Lean/Proofs/ScreenRule.lean#L19)
- [`GapTwo.Screen.crossing`](../Lean/Proofs/ScreenRule.lean#L25)

## moment-screen-minimum

**The minimum number of complex evaluations for arbitrary real histograms**

- [`GapTwo.Screen.pair_zero`](../Lean/Proofs/ScreenPolynomial.lean#L23)
- [`GapTwo.Screen.vanishing`](../Lean/Proofs/ScreenPolynomial.lean#L28)
- [`GapTwo.Screen.first_pos`](../Lean/Proofs/ScreenPolynomial.lean#L35)
- [`GapTwo.Screen.vanish_degree`](../Lean/Proofs/ScreenPolynomial.lean#L41)
- [`GapTwo.Screen.polynomial_reading`](../Lean/Proofs/ScreenPolynomial.lean#L54)
- [`GapTwo.Screen.room`](../Lean/Proofs/ScreenAmbiguity.lean#L24)
- [`GapTwo.Screen.move`](../Lean/Proofs/ScreenAmbiguity.lean#L27)
- [`GapTwo.Screen.unchanged`](../Lean/Proofs/ScreenAmbiguity.lean#L43)
- [`GapTwo.Screen.few_queries`](../Lean/Proofs/ScreenAmbiguity.lean#L52)
- [`GapTwo.Screen.real_part`](../Lean/Proofs/ScreenSample.lean#L23)
- [`GapTwo.Screen.half_root`](../Lean/Proofs/ScreenSample.lean#L30)
- [`GapTwo.Screen.extract`](../Lean/Proofs/ScreenSample.lean#L48)

## moment-screen-minimax

**A sharp error bound for real histograms from the Fejér kernel**

- [`GapTwo.Screen.next_triangle`](../Lean/Proofs/ScreenKernel.lean#L22)
- [`GapTwo.Screen.reflect_angles`](../Lean/Proofs/ScreenKernel.lean#L33)
- [`GapTwo.Screen.squares`](../Lean/Proofs/ScreenKernel.lean#L44)
- [`GapTwo.Screen.triangle_sum`](../Lean/Proofs/ScreenKernel.lean#L55)
- [`GapTwo.Screen.peak`](../Lean/Proofs/ScreenKernel.lean#L61)
- [`GapTwo.Screen.kernel`](../Lean/Proofs/ScreenKernel.lean#L69)
- [`GapTwo.Screen.show_front`](../Lean/Proofs/ScreenWitness.lean#L27)
- [`GapTwo.Screen.show_ramp`](../Lean/Proofs/ScreenWitness.lean#L31)
- [`GapTwo.Screen.sizes`](../Lean/Proofs/ScreenWitness.lean#L45)
- [`GapTwo.Screen.between`](../Lean/Proofs/ScreenWitness.lean#L51)
- [`GapTwo.Screen.upper`](../Lean/Proofs/ScreenUpper.lean#L30)
- [`GapTwo.Screen.limited`](../Lean/Proofs/ScreenUpper.lean#L45)
- [`GapTwo.Screen.guaranteed`](../Lean/Proofs/ScreenUpper.lean#L52)
- [`GapTwo.Screen.radius_facts`](../Lean/Proofs/ScreenLower.lean#L19)
- [`GapTwo.Screen.allowed_front`](../Lean/Proofs/ScreenLower.lean#L36)
- [`GapTwo.Screen.allowed_ramp`](../Lean/Proofs/ScreenLower.lean#L46)
- [`GapTwo.Screen.collision`](../Lean/Proofs/ScreenMinimax.lean#L27)
- [`GapTwo.Screen.minimax`](../Lean/Proofs/ScreenMinimax.lean#L51)

## moment-screen-round

**The exact error threshold for arbitrary integer histograms**

- [`GapTwo.Screen.grid`](../Lean/Proofs/ScreenDyadic.lean#L27)
- [`GapTwo.Screen.even_odd`](../Lean/Proofs/ScreenDyadic.lean#L39)
- [`GapTwo.Screen.odd_value`](../Lean/Proofs/ScreenDyadic.lean#L48)
- [`GapTwo.Screen.first_bucket`](../Lean/Proofs/ScreenDyadic.lean#L60)
- [`GapTwo.Screen.final_bucket`](../Lean/Proofs/ScreenDyadic.lean#L63)
- [`GapTwo.Screen.mean_safe`](../Lean/Proofs/ScreenRound.lean#L28)
- [`GapTwo.Screen.step_safe`](../Lean/Proofs/ScreenRound.lean#L37)
- [`GapTwo.Screen.peeled`](../Lean/Proofs/ScreenRound.lean#L42)
- [`GapTwo.Screen.decode_correct`](../Lean/Proofs/ScreenRound.lean#L51)
- [`GapTwo.Screen.two_bins`](../Lean/Proofs/ScreenThreshold.lean#L23)
- [`GapTwo.Screen.threshold`](../Lean/Proofs/ScreenThreshold.lean#L35)
- [`GapTwo.Screen.all_readings`](../Lean/Proofs/ScreenLink.lean#L24)
- [`GapTwo.Screen.count_sum`](../Lean/Proofs/ScreenLink.lean#L35)
- [`GapTwo.Screen.first_bin`](../Lean/Proofs/ScreenLink.lean#L41)
- [`GapTwo.Screen.twin_decode`](../Lean/Proofs/ScreenLink.lean#L50)

## moment-screen-range

**All feasible first bins under simultaneous signed bounds**

- [`GapTwo.Screen.advance_iff`](../Lean/Proofs/ScreenRange.lean#L31)
- [`GapTwo.Screen.paths`](../Lean/Proofs/ScreenRange.lean#L53)
- [`GapTwo.Screen.realize_sum`](../Lean/Proofs/ScreenRealize.lean#L24)
- [`GapTwo.Screen.realize_path`](../Lean/Proofs/ScreenRealize.lean#L40)
- [`GapTwo.Screen.split_le`](../Lean/Proofs/ScreenRealize.lean#L50)
- [`GapTwo.Screen.sign_mean`](../Lean/Proofs/ScreenSharp.lean#L27)
- [`GapTwo.Screen.obeys_path`](../Lean/Proofs/ScreenSharp.lean#L33)
- [`GapTwo.Screen.exact_range`](../Lean/Proofs/ScreenSharp.lean#L40)
- [`GapTwo.Screen.twin_range`](../Lean/Proofs/ScreenSharp.lean#L58)
- [`GapTwo.Screen.row`](../Lean/Proofs/ScreenSigns.lean#L20)
- [`GapTwo.Screen.on_neighbors`](../Lean/Proofs/ScreenSigns.lean#L32)
- [`GapTwo.Screen.example_forces`](../Lean/Proofs/ScreenSigns.lean#L48)
- [`GapTwo.Screen.eventually_admissible`](../Lean/Proofs/ScreenRule.lean#L32)
- [`GapTwo.Screen.certificate`](../Lean/Proofs/ScreenRule.lean#L40)

## moment-turn-grid

**A full family of cosine rules interpolating between the circle and its rotation**

- [`GapTwo.Screen.Stride.split`](../Lean/Proofs/ScreenStride.lean#L35)
- [`GapTwo.Screen.Stride.cut_eq`](../Lean/Proofs/ScreenStride.lean#L41)
- [`GapTwo.Screen.Stride.middle`](../Lean/Proofs/ScreenStride.lean#L52)
- [`GapTwo.Screen.Stride.reflect`](../Lean/Proofs/ScreenStride.lean#L58)
- [`GapTwo.Screen.Stride.twice`](../Lean/Proofs/ScreenStride.lean#L64)
- [`GapTwo.Screen.Stride.size`](../Lean/Proofs/ScreenStride.lean#L85)
- [`GapTwo.Screen.Stride.cut_sum`](../Lean/Proofs/ScreenStrideValue.lean#L20)
- [`GapTwo.Screen.Stride.grid_shape`](../Lean/Proofs/ScreenStrideValue.lean#L31)
- [`GapTwo.Screen.Stride.all_index`](../Lean/Proofs/ScreenStrideValue.lean#L56)
- [`GapTwo.Screen.Stride.points_at`](../Lean/Proofs/ScreenStrideValue.lean#L71)

## moment-turn-rank

**A quantitative bound on the first positive composite score of a cosine average**

- [`GapTwo.Screen.frame_linear`](../Lean/Proofs/ScreenFrame.lean#L32)
- [`GapTwo.Screen.frame_cos`](../Lean/Proofs/ScreenFrame.lean#L42)
- [`GapTwo.Screen.frame_prod`](../Lean/Proofs/ScreenFrame.lean#L54)
- [`GapTwo.Screen.Mix.first`](../Lean/Proofs/ScreenFrame.lean#L69)
- [`GapTwo.Screen.Mix.fejer`](../Lean/Proofs/ScreenFrame.lean#L72)
- [`GapTwo.Screen.Mix.limits`](../Lean/Proofs/ScreenFrame.lean#L77)
- [`GapTwo.Screen.Mix.product_energy`](../Lean/Proofs/ScreenEnergy.lean#L19)
- [`GapTwo.Screen.Mix.tone_floor`](../Lean/Proofs/ScreenEnergy.lean#L28)
- [`GapTwo.Screen.Mix.energy`](../Lean/Proofs/ScreenEnergy.lean#L37)
- [`GapTwo.Screen.Mix.psd`](../Lean/Proofs/ScreenPacking.lean#L23)
- [`GapTwo.Screen.Mix.spare_nonneg`](../Lean/Proofs/ScreenPacking.lean#L37)
- [`GapTwo.Screen.Mix.packing`](../Lean/Proofs/ScreenPacking.lean#L48)
- [`GapTwo.Screen.Mix.limit_pair`](../Lean/Proofs/ScreenPacking.lean#L56)
- [`GapTwo.Screen.Mix.count_pos`](../Lean/Proofs/ScreenReach.lean#L21)
- [`GapTwo.Screen.Mix.blank_limit`](../Lean/Proofs/ScreenReach.lean#L26)
- [`GapTwo.Screen.Mix.positive_by`](../Lean/Proofs/ScreenReach.lean#L31)
- [`GapTwo.Screen.Mix.no_waste`](../Lean/Proofs/ScreenReach.lean#L45)
- [`GapTwo.Screen.Mix.binary`](../Lean/Proofs/ScreenReach.lean#L57)

## moment-turn-iff

**The minimum possible penalty and exactly when it is attained**

- [`GapTwo.Screen.Mix.price_law`](../Lean/Proofs/ScreenPriceLaw.lean#L23)
- [`GapTwo.Screen.Mix.tight`](../Lean/Proofs/ScreenPriceLaw.lean#L28)
- [`GapTwo.Screen.Mix.tight_points`](../Lean/Proofs/ScreenPriceLaw.lean#L43)
- [`GapTwo.Screen.Mix.tight_sum`](../Lean/Proofs/ScreenPriceLaw.lean#L61)
- [`GapTwo.Screen.Stride.price_ok`](../Lean/Proofs/ScreenPriceExact.lean#L19)
- [`GapTwo.Screen.fine_min`](../Lean/Proofs/ScreenPriceExact.lean#L29)
- [`GapTwo.Screen.price_exact`](../Lean/Proofs/ScreenPriceExact.lean#L37)

## moment-turn-sharp

**Only one score sequence achieves the longest possible delay**

- [`GapTwo.Screen.negative_tone`](../Lean/Proofs/ScreenFlip.lean#L19)
- [`GapTwo.Screen.Mix.flip`](../Lean/Proofs/ScreenFlip.lean#L27)
- [`GapTwo.Screen.Mix.must_penalize`](../Lean/Proofs/ScreenFlip.lean#L44)
- [`GapTwo.Screen.Mix.quiet`](../Lean/Proofs/ScreenFlip.lean#L59)
- [`GapTwo.Screen.Mix.unique`](../Lean/Proofs/ScreenFlip.lean#L65)
- [`GapTwo.Screen.rotated_at`](../Lean/Proofs/ScreenExtremal.lean#L25)
- [`GapTwo.Screen.odd_grid`](../Lean/Proofs/ScreenExtremal.lean#L34)
- [`GapTwo.Screen.rotated_profile`](../Lean/Proofs/ScreenExtremal.lean#L46)
- [`GapTwo.Screen.rotated_run`](../Lean/Proofs/ScreenExtremal.lean#L73)
- [`GapTwo.Screen.no_choice`](../Lean/Proofs/ScreenExtremal.lean#L79)
- [`GapTwo.Screen.on_sift`](../Lean/Proofs/ScreenExtremal.lean#L83)

## moment-turn-test

**Joint estimates for arbitrary bounded tests on squarefree divisors**

- [`GapTwo.Screen.coupled`](../Lean/Proofs/ScreenProbe.lean#L24)
- [`GapTwo.Screen.couple_error`](../Lean/Proofs/ScreenProbe.lean#L37)
- [`GapTwo.Screen.coupled_bound`](../Lean/Proofs/ScreenProbe.lean#L50)
- [`GapTwo.Screen.norm_center`](../Lean/Proofs/ScreenSecond.lean#L27)
- [`GapTwo.Screen.first_trunc`](../Lean/Proofs/ScreenSecond.lean#L37)
- [`GapTwo.Screen.norm_ok`](../Lean/Proofs/ScreenSecond.lean#L52)
- [`GapTwo.Screen.charge_test`](../Lean/Proofs/ScreenProbeError.lean#L23)
- [`GapTwo.Screen.test_bill`](../Lean/Proofs/ScreenProbeError.lean#L29)
- [`GapTwo.Screen.tests`](../Lean/Proofs/ScreenProbeError.lean#L49)
- [`GapTwo.Screen.root_law`](../Lean/Proofs/ScreenThird.lean#L29)
- [`GapTwo.Screen.root_top`](../Lean/Proofs/ScreenThird.lean#L37)
- [`GapTwo.Screen.cube`](../Lean/Proofs/ScreenThird.lean#L45)
- [`GapTwo.Screen.cap`](../Lean/Proofs/ScreenThird.lean#L49)
- [`GapTwo.Screen.subset_root`](../Lean/Proofs/ScreenProbeLimit.lean#L20)
- [`GapTwo.Screen.sift_tests`](../Lean/Proofs/ScreenProbeLimit.lean#L27)
- [`GapTwo.Screen.div_limit`](../Lean/Proofs/ScreenProbeLimit.lean#L47)
- [`GapTwo.Screen.budgetMass_bound`](../Lean/Proofs/ScreenIncidence.lean#L26)
- [`GapTwo.Screen.ticket_pos`](../Lean/Proofs/ScreenIncidence.lean#L61)
- [`GapTwo.Screen.ticket_total`](../Lean/Proofs/ScreenIncidence.lean#L65)

## moment-turn-tail

**An exponential tail for the factor count and a separate bound for repeated factors**

- [`GapTwo.Screen.batch_cost`](../Lean/Proofs/ScreenBatches.lean#L22)
- [`GapTwo.Screen.odd_factors`](../Lean/Proofs/ScreenBatches.lean#L35)
- [`GapTwo.Screen.neighbor`](../Lean/Proofs/ScreenBatches.lean#L42)
- [`GapTwo.Screen.batch`](../Lean/Proofs/ScreenBatches.lean#L49)
- [`GapTwo.Screen.all_tickets`](../Lean/Proofs/ScreenTicketFloor.lean#L19)
- [`GapTwo.Screen.many_factors`](../Lean/Proofs/ScreenTicketFloor.lean#L49)
- [`GapTwo.Screen.telescopes`](../Lean/Proofs/ScreenRepeat.lean#L21)
- [`GapTwo.Screen.dup_bound`](../Lean/Proofs/ScreenRepeat.lean#L38)
- [`GapTwo.Screen.span_upper`](../Lean/Proofs/ScreenRepeatLimit.lean#L19)
- [`GapTwo.Screen.over_logs`](../Lean/Proofs/ScreenRepeatLimit.lean#L26)
- [`GapTwo.Screen.dup_decay`](../Lean/Proofs/ScreenRepeatLimit.lean#L46)
- [`GapTwo.Screen.late_cases`](../Lean/Proofs/ScreenSpread.lean#L20)
- [`GapTwo.Screen.high_count`](../Lean/Proofs/ScreenSpread.lean#L33)
- [`GapTwo.Screen.match_high`](../Lean/Proofs/ScreenSpread.lean#L40)
- [`GapTwo.Screen.exact_limit`](../Lean/Proofs/ScreenSpread.lean#L49)
- [`GapTwo.Screen.relative`](../Lean/Proofs/ScreenSpread.lean#L54)

## moment-turn-combine

**The separate costs of false positives and negatives for every permitted stride**

- [`GapTwo.Screen.Stride.earned_id`](../Lean/Proofs/ScreenStrideBounds.lean#L27)
- [`GapTwo.Screen.Stride.bias`](../Lean/Proofs/ScreenStrideBounds.lean#L39)
- [`GapTwo.Screen.Stride.cost`](../Lean/Proofs/ScreenStrideBounds.lean#L46)
- [`GapTwo.Screen.Stride.all_bounds`](../Lean/Proofs/ScreenStrideBounds.lean#L65)
- [`GapTwo.Screen.Stride.actual_upper`](../Lean/Proofs/ScreenStrideGoal.lean#L23)
- [`GapTwo.Screen.Stride.combined_goal`](../Lean/Proofs/ScreenStrideGoal.lean#L36)
- [`GapTwo.Screen.Stride.six`](../Lean/Proofs/ScreenStrideGoal.lean#L46)

## moment-turn-angle

**A rotated grid with separate bounds on overcount and undercount**

- [`GapTwo.Screen.full_sum`](../Lean/Proofs/ScreenOffset.lean#L29)
- [`GapTwo.Screen.tilt_id`](../Lean/Proofs/ScreenOffset.lean#L36)
- [`GapTwo.Screen.fold_id`](../Lean/Proofs/ScreenOffset.lean#L52)
- [`GapTwo.Screen.shadow_mono`](../Lean/Proofs/ScreenOffset.lean#L67)
- [`GapTwo.Screen.fold_bounds`](../Lean/Proofs/ScreenTiltBound.lean#L24)
- [`GapTwo.Screen.grade`](../Lean/Proofs/ScreenTiltBound.lean#L40)
- [`GapTwo.Screen.cost_iff`](../Lean/Proofs/ScreenTiltBound.lean#L54)
- [`GapTwo.Screen.fewest`](../Lean/Proofs/ScreenTiltBound.lean#L60)

## moment-turn-price

**The number of readings for a prescribed accuracy and an asymptotically vanishing error**

- [`GapTwo.Screen.bit_lower`](../Lean/Proofs/ScreenCutPrice.lean#L19)
- [`GapTwo.Screen.bit_both`](../Lean/Proofs/ScreenCutPrice.lean#L25)
- [`GapTwo.Screen.bit_monotone`](../Lean/Proofs/ScreenCutPrice.lean#L35)
- [`GapTwo.Screen.count_cost`](../Lean/Proofs/ScreenCutPrice.lean#L43)
- [`GapTwo.Screen.span_top`](../Lean/Proofs/ScreenShortGrid.lean#L20)
- [`GapTwo.Screen.few_cost`](../Lean/Proofs/ScreenShortGrid.lean#L31)
- [`GapTwo.Screen.few_budget`](../Lean/Proofs/ScreenShortGrid.lean#L47)
- [`GapTwo.Screen.short_err`](../Lean/Proofs/ScreenShortGrid.lean#L56)
- [`GapTwo.Screen.short_limit`](../Lean/Proofs/ScreenShortGrid.lean#L68)
- [`GapTwo.Screen.bit_goal`](../Lean/Proofs/ScreenRotatedTest.lean#L19)
- [`GapTwo.Screen.limiting_goal`](../Lean/Proofs/ScreenRotatedTest.lean#L33)
- [`GapTwo.Screen.limiting_failure`](../Lean/Proofs/ScreenRotatedTest.lean#L44)
- [`GapTwo.Screen.price_example`](../Lean/Proofs/ScreenRotatedTest.lean#L58)

## moment-linear

**The actual lower sieve at any fixed cutoff**

- [`GapTwo.Linear.basic`](../Lean/Proofs/LinearErrors.lean#L26)
- [`GapTwo.Linear.cap_noise`](../Lean/Proofs/LinearErrors.lean#L31)
- [`GapTwo.Linear.small_noise`](../Lean/Proofs/LinearErrors.lean#L55)
- [`GapTwo.Linear.scale_edge`](../Lean/Proofs/LinearShape.lean#L41)
- [`GapTwo.Linear.depth_limit`](../Lean/Proofs/LinearShape.lean#L58)
- [`GapTwo.Linear.payoff_limit`](../Lean/Proofs/LinearShape.lean#L67)
- [`GapTwo.Linear.shorter`](../Lean/Proofs/LinearShape.lean#L78)
- [`GapTwo.Linear.same`](../Lean/Proofs/LinearWeights.lean#L28)
- [`GapTwo.Linear.unit`](../Lean/Proofs/LinearWeights.lean#L33)
- [`GapTwo.Linear.jurkat`](../Lean/Proofs/LinearWeights.lean#L37)
- [`GapTwo.Linear.rosser`](../Lean/Proofs/LinearWeights.lean#L59)
- [`GapTwo.Linear.late`](../Lean/Proofs/LinearFloor.lean#L29)

## moment-three

**A strict bound with three fixed cosine sums**

- [`GapTwo.Ladder.identity`](../Lean/Proofs/LadderWindow.lean#L29)
- [`GapTwo.Linear.threshold`](../Lean/Proofs/LinearFloor.lean#L67)
- [`GapTwo.Linear.stated`](../Lean/Proofs/LinearFloor.lean#L71)
- [`GapTwo.Linear.floor_at`](../Lean/Proofs/LinearThree.lean#L26)
- [`GapTwo.Linear.three`](../Lean/Proofs/LinearThree.lean#L33)
- [`GapTwo.Linear.lower7`](../Lean/Proofs/LinearThree.lean#L40)
- [`GapTwo.Linear.three_rule`](../Lean/Proofs/LinearThree.lean#L43)
- [`GapTwo.Linear.three_goal`](../Lean/Proofs/LinearThree.lean#L50)
- [`GapTwo.Linear.if_finitely_many`](../Lean/Proofs/LinearThree.lean#L57)

## moment-optimal

**Largest limiting allowance among complete odd grids**

- [`GapTwo.Linear.euler_ceiling`](../Lean/Proofs/LinearCeiling.lean#L24)
- [`GapTwo.Linear.peak`](../Lean/Proofs/LinearCeiling.lean#L44)
- [`GapTwo.Linear.three_value`](../Lean/Proofs/LinearCeiling.lean#L58)
- [`GapTwo.Linear.flow`](../Lean/Proofs/LinearExtension.lean#L27)
- [`GapTwo.Linear.credit8`](../Lean/Proofs/LinearExtension.lean#L38)
- [`GapTwo.Linear.anchor_lt`](../Lean/Proofs/LinearExtension.lean#L48)
- [`GapTwo.Linear.anchor_test`](../Lean/Proofs/LinearExtension.lean#L60)

## moment-partial

**Simultaneous bounds and the missing total**

- [`GapTwo.Linear.split`](../Lean/Proofs/LinearParts.lean#L26)
- [`GapTwo.Linear.combine`](../Lean/Proofs/LinearParts.lean#L31)
- [`GapTwo.Linear.remaining`](../Lean/Proofs/LinearParts.lean#L38)
- [`GapTwo.Linear.trio`](../Lean/Proofs/LinearParts.lean#L52)
- [`GapTwo.Linear.alternate`](../Lean/Proofs/LinearPlanner.lean#L33)
- [`GapTwo.Linear.chosen`](../Lean/Proofs/LinearPlanner.lean#L42)
- [`GapTwo.Linear.plan`](../Lean/Proofs/LinearPlanner.lean#L59)
- [`GapTwo.Linear.plan_goal`](../Lean/Proofs/LinearPlanner.lean#L66)

## moment-clump-two

**A rule using just the second and third frequencies**

- [`GapTwo.Clump.upper_angles`](../Lean/Proofs/ClumpTwo.lean#L19)
- [`GapTwo.Clump.double`](../Lean/Proofs/ClumpTwo.lean#L42)
- [`GapTwo.Clump.pulse_flip`](../Lean/Proofs/ClumpTwo.lean#L62)
- [`GapTwo.Clump.pulse_bound`](../Lean/Proofs/ClumpTwo.lean#L71)
- [`GapTwo.Clump.compare`](../Lean/Proofs/ClumpTrade.lean#L20)
- [`GapTwo.Clump.apply_bound`](../Lean/Proofs/ClumpTrade.lean#L36)
- [`GapTwo.Clump.general_goal`](../Lean/Proofs/ClumpTrade.lean#L48)
- [`GapTwo.Clump.alone`](../Lean/Proofs/ClumpRule.lean#L18)
- [`GapTwo.Clump.joint`](../Lean/Proofs/ClumpRule.lean#L19)
- [`GapTwo.Clump.allowance`](../Lean/Proofs/ClumpRule.lean#L21)
- [`GapTwo.Clump.two_suffice`](../Lean/Proofs/ClumpRule.lean#L35)
- [`GapTwo.Clump.single_suffices`](../Lean/Proofs/ClumpRule.lean#L42)
- [`GapTwo.Clump.improved`](../Lean/Proofs/ClumpRule.lean#L51)
- [`GapTwo.Clump.relaxed`](../Lean/Proofs/ClumpRule.lean#L58)

## moment-clump-switch

**Counting a prime once per factor with a common error allowance**

- [`GapTwo.Clump.available`](../Lean/Proofs/ClumpBand.lean#L27)
- [`GapTwo.Clump.centered`](../Lean/Proofs/ClumpBand.lean#L63)
- [`GapTwo.Clump.pairwise`](../Lean/Proofs/ClumpSlice.lean#L19)
- [`GapTwo.Clump.exchange`](../Lean/Proofs/ClumpSlice.lean#L49)
- [`GapTwo.Clump.each_slice`](../Lean/Proofs/ClumpCosts.lean#L17)
- [`GapTwo.Clump.residual`](../Lean/Proofs/ClumpCosts.lean#L47)
- [`GapTwo.Clump.density_cost`](../Lean/Proofs/ClumpDensity.lean#L22)
- [`GapTwo.Clump.density_max`](../Lean/Proofs/ClumpDensity.lean#L50)
- [`GapTwo.Clump.fraction`](../Lean/Proofs/ClumpShare.lean#L23)
- [`GapTwo.Clump.billed`](../Lean/Proofs/ClumpShare.lean#L32)
- [`GapTwo.Clump.ledger_le`](../Lean/Proofs/ClumpShare.lean#L66)

## moment-clump-weight

**Recovering almost one unit per squarefree neighbor**

- [`GapTwo.Clump.log_low`](../Lean/Proofs/ClumpStock.lean#L23)
- [`GapTwo.Clump.sq_card`](../Lean/Proofs/ClumpStock.lean#L34)
- [`GapTwo.Clump.factor`](../Lean/Proofs/ClumpStock.lean#L38)
- [`GapTwo.Clump.ready`](../Lean/Proofs/ClumpStock.lean#L58)
- [`GapTwo.Clump.sum_log`](../Lean/Proofs/ClumpWeight.lean#L21)
- [`GapTwo.Clump.weight_sum`](../Lean/Proofs/ClumpWeight.lean#L27)
- [`GapTwo.Clump.floor_weight`](../Lean/Proofs/ClumpWeight.lean#L44)
- [`GapTwo.Clump.contained`](../Lean/Proofs/ClumpWeight.lean#L58)
- [`GapTwo.Clump.relocate`](../Lean/Proofs/ClumpPayment.lean#L19)
- [`GapTwo.Clump.coverage`](../Lean/Proofs/ClumpPayment.lean#L30)
- [`GapTwo.Clump.certified`](../Lean/Proofs/ClumpPayment.lean#L54)

## moment-clump-volume

**A rational upper sum over all factor sizes**

- [`GapTwo.Clump.window_mem`](../Lean/Proofs/ClumpBins.lean#L24)
- [`GapTwo.Clump.peel`](../Lean/Proofs/ClumpBins.lean#L34)
- [`GapTwo.Clump.action`](../Lean/Proofs/ClumpBins.lean#L57)
- [`GapTwo.Clump.mass_pos`](../Lean/Proofs/ClumpRecurrence.lean#L20)
- [`GapTwo.Clump.constant`](../Lean/Proofs/ClumpRecurrence.lean#L24)
- [`GapTwo.Clump.charge`](../Lean/Proofs/ClumpRecurrence.lean#L35)
- [`GapTwo.Clump.recurse`](../Lean/Proofs/ClumpRecurrence.lean#L42)
- [`GapTwo.Clump.log_step`](../Lean/Proofs/ClumpCell.lean#L22)
- [`GapTwo.Clump.upper_tick`](../Lean/Proofs/ClumpCell.lean#L29)
- [`GapTwo.Clump.unit_limit`](../Lean/Proofs/ClumpCell.lean#L40)
- [`GapTwo.Clump.all_bins`](../Lean/Proofs/ClumpCell.lean#L57)
- [`GapTwo.Clump.to_sum`](../Lean/Proofs/ClumpCounts.lean#L25)
- [`GapTwo.Clump.major`](../Lean/Proofs/ClumpCounts.lean#L30)
- [`GapTwo.Clump.bound`](../Lean/Proofs/ClumpCounts.lean#L37)

## moment-clump-encode

**Exact convolution without carries and the bound for four and five factors**

- [`GapTwo.Clump.add_mod`](../Lean/Proofs/ClumpPack.lean#L28)
- [`GapTwo.Clump.word_mod`](../Lean/Proofs/ClumpPack.lean#L36)
- [`GapTwo.Clump.word_power`](../Lean/Proofs/ClumpPack.lean#L45)
- [`GapTwo.Clump.digit_mod`](../Lean/Proofs/ClumpPack.lean#L60)
- [`GapTwo.Clump.budget`](../Lean/Proofs/ClumpDecode.lean#L19)
- [`GapTwo.Clump.no_carry`](../Lean/Proofs/ClumpDecode.lean#L31)
- [`GapTwo.Clump.decode`](../Lean/Proofs/ClumpDecode.lean#L48)
- [`GapTwo.Clump.computed3`](../Lean/Proofs/ClumpNumbers.lean#L19)
- [`GapTwo.Clump.computed4`](../Lean/Proofs/ClumpNumbers.lean#L23)
- [`GapTwo.Clump.volumes`](../Lean/Proofs/ClumpMiddle.lean#L20)
- [`GapTwo.Clump.exceptions`](../Lean/Proofs/ClumpMiddle.lean#L33)
- [`GapTwo.Clump.ceiling`](../Lean/Proofs/ClumpMiddle.lean#L54)

## moment-clump-combo

**A lower bound for a weighted sum of two frequencies**

- [`GapTwo.Clump.root_eq`](../Lean/Proofs/ClumpSeventh.lean#L20)
- [`GapTwo.Clump.increasing_cubic`](../Lean/Proofs/ClumpSeventh.lean#L33)
- [`GapTwo.Clump.angles`](../Lean/Proofs/ClumpSeventh.lean#L45)
- [`GapTwo.Clump.reflect`](../Lean/Proofs/ClumpMix.lean#L19)
- [`GapTwo.Clump.points`](../Lean/Proofs/ClumpMix.lean#L28)
- [`GapTwo.Clump.pointwise`](../Lean/Proofs/ClumpMix.lean#L42)
- [`GapTwo.Clump.weighted`](../Lean/Proofs/ClumpMix.lean#L51)
- [`GapTwo.Clump.crowd`](../Lean/Proofs/ClumpAutomatic.lean#L19)
- [`GapTwo.Clump.mixed`](../Lean/Proofs/ClumpAutomatic.lean#L27)
- [`GapTwo.Clump.one_free`](../Lean/Proofs/ClumpAutomatic.lean#L35)

## moment-clump-remain

**The remaining two tests and the twin count**

- [`GapTwo.Clump.interlock`](../Lean/Proofs/ClumpAutomatic.lean#L42)
- [`GapTwo.Clump.lift`](../Lean/Proofs/ClumpAutomatic.lean#L48)
- [`GapTwo.Clump.sufficient`](../Lean/Proofs/ClumpAutomatic.lean#L55)
- [`GapTwo.Clump.pair`](../Lean/Proofs/ClumpAutomatic.lean#L64)

## moment-shape-formula

**The three-line sum, the strict count bound and the infinitude implication**

- [`GapTwo.Shape.included`](../Lean/Proofs/ShapeEquation.lean#L32)
- [`GapTwo.Shape.net_eq`](../Lean/Proofs/ShapeEquation.lean#L46)
- [`GapTwo.Shape.below`](../Lean/Proofs/ShapeEquation.lean#L70)
- [`GapTwo.Shape.from_sum`](../Lean/Proofs/ShapeEquation.lean#L84)
- [`GapTwo.Shape.fixed_case`](../Lean/Proofs/ShapeEquation.lean#L90)
- [`GapTwo.Shape.six_per_million`](../Lean/Proofs/ShapeEquation.lean#L106)
- [`GapTwo.Shape.four_percent`](../Lean/Proofs/ShapeEquation.lean#L113)

## moment-slide-fixed

**Preserving every twin and splitting the hits by factor count**

- [`GapTwo.Linear.real_ratio`](../Lean/Proofs/LinearShape.lean#L33)
- [`GapTwo.Linear.threshold_real`](../Lean/Proofs/LinearFloor.lean#L42)
- [`GapTwo.Linear.stated_real`](../Lean/Proofs/LinearFloor.lean#L56)
- [`GapTwo.Quartic.log_chord`](../Lean/Proofs/QuarticFloor.lean#L21)
- [`GapTwo.Quartic.kept_lower`](../Lean/Proofs/QuarticFloor.lean#L38)
- [`GapTwo.Quartic.nested`](../Lean/Proofs/QuarticFloor.lean#L46)
- [`GapTwo.Quartic.include_rough`](../Lean/Proofs/QuarticFloor.lean#L54)
- [`GapTwo.Quartic.retain_all`](../Lean/Proofs/QuarticFloor.lean#L61)
- [`GapTwo.Quartic.short`](../Lean/Proofs/QuarticThird.lean#L29)
- [`GapTwo.Quartic.decompose`](../Lean/Proofs/QuarticThird.lean#L37)
- [`GapTwo.Quartic.cubic`](../Lean/Proofs/QuarticThird.lean#L55)
- [`GapTwo.Quartic.rate_bound`](../Lean/Proofs/QuarticThird.lean#L64)
- [`GapTwo.Quartic.from_rate`](../Lean/Proofs/QuarticThird.lean#L75)

## moment-slide-support

**The changing divisor range stays within the distribution theorem**

- [`GapTwo.Slide.exponent_range`](../Lean/Proofs/SlideSupport.lean#L29)
- [`GapTwo.Slide.absorb_log`](../Lean/Proofs/SlideSupport.lean#L34)
- [`GapTwo.Slide.cap`](../Lean/Proofs/SlideSupport.lean#L58)
- [`GapTwo.Slide.edge_bounds`](../Lean/Proofs/SlideDepth.lean#L27)
- [`GapTwo.Slide.height_bounds`](../Lean/Proofs/SlideDepth.lean#L54)
- [`GapTwo.Slide.depth_bounds`](../Lean/Proofs/SlideDepth.lean#L75)
- [`GapTwo.Slide.parameters`](../Lean/Proofs/SlideStage.lean#L31)
- [`GapTwo.Slide.level_growth`](../Lean/Proofs/SlideStage.lean#L57)
- [`GapTwo.Slide.correction_small`](../Lean/Proofs/SlideStage.lean#L62)

## moment-slide-sieve

**Uniform lower estimate for the screened population**

- [`GapTwo.Slide.radius_growth`](../Lean/Proofs/SlideScale.lean#L27)
- [`GapTwo.Slide.norm_limit`](../Lean/Proofs/SlideScale.lean#L34)
- [`GapTwo.Slide.norm_lower`](../Lean/Proofs/SlideScale.lean#L51)
- [`GapTwo.Slide.noise`](../Lean/Proofs/SlideScale.lean#L63)
- [`GapTwo.Slide.main_term`](../Lean/Proofs/SlideRosser.lean#L27)
- [`GapTwo.Slide.rosser`](../Lean/Proofs/SlideRosser.lean#L52)
- [`GapTwo.Slide.band_gain`](../Lean/Proofs/SlideCredit.lean#L29)
- [`GapTwo.Slide.log_pay`](../Lean/Proofs/SlideCredit.lean#L37)
- [`GapTwo.Slide.stage_pay`](../Lean/Proofs/SlideCredit.lean#L51)
- [`GapTwo.Slide.rebate`](../Lean/Proofs/SlideCredit.lean#L62)
- [`GapTwo.Slide.lower`](../Lean/Proofs/SlideFloor.lean#L27)
- [`GapTwo.Slide.moving_floor`](../Lean/Proofs/SlideFloor.lean#L54)
- [`GapTwo.Slide.near_zero`](../Lean/Proofs/SlideFloor.lean#L69)

## moment-slide-region

**The three remaining prime factors lie in a simplex**

- [`GapTwo.Quartic.volume_le`](../Lean/Proofs/QuarticRegion.lean#L29)
- [`GapTwo.Quartic.above_real`](../Lean/Proofs/QuarticRegion.lean#L44)
- [`GapTwo.Quartic.sub`](../Lean/Proofs/QuarticRegion.lean#L60)
- [`GapTwo.Quartic.covered`](../Lean/Proofs/QuarticRegion.lean#L67)
- [`GapTwo.Quartic.slice_area`](../Lean/Proofs/QuarticSimplex.lean#L22)
- [`GapTwo.Quartic.simplex_at`](../Lean/Proofs/QuarticSimplex.lean#L31)
- [`GapTwo.Quartic.room`](../Lean/Proofs/QuarticMesh.lean#L25)

## moment-slide-uniform

**Uniform reciprocal sums over the moving factor intervals**

- [`GapTwo.Slide.floor_scale`](../Lean/Proofs/SlidePrefix.lean#L24)
- [`GapTwo.Slide.uniform_prefix`](../Lean/Proofs/SlidePrefix.lean#L45)
- [`GapTwo.Slide.window_uniform`](../Lean/Proofs/SlideUnit.lean#L22)
- [`GapTwo.Slide.mass_uniform`](../Lean/Proofs/SlideUnit.lean#L67)
- [`GapTwo.Slide.slack`](../Lean/Proofs/SlideRoom.lean#L22)
- [`GapTwo.Slide.fit`](../Lean/Proofs/SlideRoom.lean#L31)
- [`GapTwo.Slide.wide_one`](../Lean/Proofs/SlideVolume.lean#L27)
- [`GapTwo.Slide.volume`](../Lean/Proofs/SlideVolume.lean#L34)
- [`GapTwo.Slide.few_duplicates`](../Lean/Proofs/SlideVolume.lean#L46)

## moment-shape-saving

**A quadratic upper bound for the reciprocal product**

- [`GapTwo.Shape.triple_size`](../Lean/Proofs/ShapeSaving.lean#L27)
- [`GapTwo.Shape.moments`](../Lean/Proofs/ShapeSaving.lean#L31)
- [`GapTwo.Shape.signs`](../Lean/Proofs/ShapeSaving.lean#L40)
- [`GapTwo.Shape.saves`](../Lean/Proofs/ShapeSaving.lean#L51)
- [`GapTwo.Shape.majorant`](../Lean/Proofs/ShapeSaving.lean#L55)
- [`GapTwo.Shape.cost`](../Lean/Proofs/ShapeSaving.lean#L60)
- [`GapTwo.Shape.positive`](../Lean/Proofs/ShapeDensity.lean#L22)
- [`GapTwo.Shape.mass_step`](../Lean/Proofs/ShapeDensity.lean#L25)
- [`GapTwo.Shape.order`](../Lean/Proofs/ShapeDensity.lean#L38)
- [`GapTwo.Shape.prod_le`](../Lean/Proofs/ShapeDensity.lean#L45)
- [`GapTwo.Shape.weighted`](../Lean/Proofs/ShapeDensity.lean#L60)

## moment-shape-weight

**The correction for the sizes of the three prime factors**

- [`GapTwo.Shape.count`](../Lean/Proofs/ShapeRatio.lean#L27)
- [`GapTwo.Shape.base_pos`](../Lean/Proofs/ShapeRatio.lean#L31)
- [`GapTwo.Shape.first_pos`](../Lean/Proofs/ShapeRatio.lean#L34)
- [`GapTwo.Shape.strict`](../Lean/Proofs/ShapeRatio.lean#L42)
- [`GapTwo.Shape.length_bound`](../Lean/Proofs/ShapeRatio.lean#L49)
- [`GapTwo.Shape.minimum`](../Lean/Proofs/ShapeRatio.lean#L57)
- [`GapTwo.Shape.each`](../Lean/Proofs/ShapeWindows.lean#L22)
- [`GapTwo.Shape.compact`](../Lean/Proofs/ShapeWindows.lean#L39)
- [`GapTwo.Shape.volume`](../Lean/Proofs/ShapeWindows.lean#L51)

## moment-shape-moment

**Seven binomial coefficients evaluate both sums over triples**

- [`GapTwo.Shape.one`](../Lean/Proofs/ShapePascal.lean#L24)
- [`GapTwo.Shape.start`](../Lean/Proofs/ShapePascal.lean#L25)
- [`GapTwo.Shape.step`](../Lean/Proofs/ShapePascal.lean#L28)
- [`GapTwo.Shape.side`](../Lean/Proofs/ShapePascal.lean#L34)
- [`GapTwo.Shape.reduce`](../Lean/Proofs/ShapePascal.lean#L39)
- [`GapTwo.Shape.next_add`](../Lean/Proofs/ShapeMoment.lean#L23)
- [`GapTwo.Shape.next_mul`](../Lean/Proofs/ShapeMoment.lean#L28)
- [`GapTwo.Shape.next_base`](../Lean/Proofs/ShapeMoment.lean#L34)
- [`GapTwo.Shape.collapse`](../Lean/Proofs/ShapeMoment.lean#L48)
- [`GapTwo.Shape.binomial`](../Lean/Proofs/ShapeMoment.lean#L52)
- [`GapTwo.Shape.first`](../Lean/Proofs/ShapeMoment.lean#L67)
- [`GapTwo.Shape.second`](../Lean/Proofs/ShapeMoment.lean#L71)
- [`GapTwo.Shape.tri`](../Lean/Proofs/ShapeFunctional.lean#L25)
- [`GapTwo.Shape.vs_sub`](../Lean/Proofs/ShapeFunctional.lean#L28)
- [`GapTwo.Shape.vs_add`](../Lean/Proofs/ShapeFunctional.lean#L32)
- [`GapTwo.Shape.vs_mul`](../Lean/Proofs/ShapeFunctional.lean#L36)
- [`GapTwo.Shape.vs_mono`](../Lean/Proofs/ShapeFunctional.lean#L40)
- [`GapTwo.Shape.vs_one`](../Lean/Proofs/ShapeFunctional.lean#L46)
- [`GapTwo.Shape.vs_linear`](../Lean/Proofs/ShapeFunctional.lean#L52)
- [`GapTwo.Shape.vs_quadratic`](../Lean/Proofs/ShapeFunctional.lean#L56)

## moment-slide-cost

**The cubic upper bound including repeated prime factors**

- [`GapTwo.Clump.absorb_moving`](../Lean/Proofs/ClumpBand.lean#L41)
- [`GapTwo.Clump.ledger_flex`](../Lean/Proofs/ClumpShare.lean#L40)
- [`GapTwo.Quartic.coverage`](../Lean/Proofs/QuarticCost.lean#L22)
- [`GapTwo.Quartic.moving_clean`](../Lean/Proofs/QuarticCost.lean#L44)
- [`GapTwo.Quartic.shaped_upper`](../Lean/Proofs/QuarticCost.lean#L69)
- [`GapTwo.Quartic.moving_upper`](../Lean/Proofs/QuarticCost.lean#L86)
- [`GapTwo.Quartic.constant`](../Lean/Proofs/QuarticCost.lean#L92)
- [`GapTwo.Quartic.upper`](../Lean/Proofs/QuarticCost.lean#L95)

## moment-slide-power

**A sufficient hit rate tending to zero**

- [`GapTwo.Slide.hits_bound`](../Lean/Proofs/SlideRate.lean#L30)
- [`GapTwo.Slide.amplify`](../Lean/Proofs/SlideRate.lean#L37)
- [`GapTwo.Slide.rate_bound`](../Lean/Proofs/SlideRate.lean#L52)
- [`GapTwo.Slide.vanishing`](../Lean/Proofs/SlideRate.lean#L60)
- [`GapTwo.Slide.power_zero`](../Lean/Proofs/SlidePower.lean#L24)
- [`GapTwo.Slide.power_motion`](../Lean/Proofs/SlidePower.lean#L27)
- [`GapTwo.Slide.power_window`](../Lean/Proofs/SlidePower.lean#L40)
- [`GapTwo.Slide.pass`](../Lean/Proofs/SlidePower.lean#L53)
- [`GapTwo.Slide.from_power`](../Lean/Proofs/SlidePower.lean#L64)
- [`GapTwo.Slide.from_threshold`](../Lean/Proofs/SlidePower.lean#L68)
- [`GapTwo.Slide.fourth_root`](../Lean/Proofs/SlidePower.lean#L72)
- [`GapTwo.Slide.transfer`](../Lean/Proofs/SlidePay.lean#L23)
- [`GapTwo.Slide.rejection`](../Lean/Proofs/SlidePay.lean#L39)
- [`GapTwo.Slide.example_margin`](../Lean/Proofs/SlidePay.lean#L50)

## moment-slide-sheet

**A rational lower estimate and the six per million implication**

- [`GapTwo.Slide.partial_le`](../Lean/Proofs/SlideTable.lean#L25)
- [`GapTwo.Slide.partial_base`](../Lean/Proofs/SlideTable.lean#L38)
- [`GapTwo.Slide.table`](../Lean/Proofs/SlideTable.lean#L51)
- [`GapTwo.Slide.score`](../Lean/Proofs/SlideTable.lean#L60)
- [`GapTwo.Slide.table_test`](../Lean/Proofs/SlideTable.lean#L68)
- [`GapTwo.Slide.worksheet`](../Lean/Proofs/SlideSix.lean#L23)
- [`GapTwo.Slide.example_rate`](../Lean/Proofs/SlideSix.lean#L29)
- [`GapTwo.Slide.six`](../Lean/Proofs/SlideSix.lean#L34)
- [`GapTwo.Slide.six_fixed`](../Lean/Proofs/SlideSix.lean#L42)
- [`GapTwo.Slide.six_suffice`](../Lean/Proofs/SlideSix.lean#L48)

## moment-shape-prices

**Strict improvement and two exact arithmetic checks**

- [`GapTwo.Shape.smaller`](../Lean/Proofs/ShapeSheet.lean#L25)
- [`GapTwo.Shape.sheet`](../Lean/Proofs/ShapeSheet.lean#L33)
- [`GapTwo.Shape.score`](../Lean/Proofs/ShapeSheet.lean#L53)
- [`GapTwo.Shape.sufficient`](../Lean/Proofs/ShapeSheet.lean#L64)
- [`GapTwo.Shape.benchmark`](../Lean/Proofs/ShapeFigures.lean#L21)
- [`GapTwo.Shape.percent`](../Lean/Proofs/ShapeFigures.lean#L31)

## moment-ladder

**Uniform error for a family of divisor sums**

- [`GapTwo.Ladder.expand`](../Lean/Proofs/LadderMass.lean#L31)
- [`GapTwo.Ladder.norm`](../Lean/Proofs/LadderMass.lean#L43)
- [`GapTwo.Ladder.major`](../Lean/Proofs/LadderMass.lean#L54)
- [`GapTwo.Ladder.first`](../Lean/Proofs/LadderMass.lean#L61)
- [`GapTwo.Ladder.parts`](../Lean/Proofs/LadderBlock.lean#L21)
- [`GapTwo.Ladder.remove`](../Lean/Proofs/LadderBlock.lean#L25)
- [`GapTwo.Ladder.cross`](../Lean/Proofs/LadderBlock.lean#L33)
- [`GapTwo.Ladder.factor`](../Lean/Proofs/LadderModel.lean#L24)
- [`GapTwo.Ladder.add_model`](../Lean/Proofs/LadderModel.lean#L27)
- [`GapTwo.Ladder.mu_shift`](../Lean/Proofs/LadderModel.lean#L36)
- [`GapTwo.Ladder.cells`](../Lean/Proofs/LadderModel.lean#L48)
- [`GapTwo.Ladder.all_rows`](../Lean/Proofs/LadderUniform.lean#L23)
- [`GapTwo.Ladder.counted`](../Lean/Proofs/LadderUniform.lean#L52)

## moment-ladder-sign

**The two signs of the inclusion and exclusion error**

- [`GapTwo.Ladder.moments`](../Lean/Proofs/LadderSym.lean#L25)
- [`GapTwo.Ladder.step`](../Lean/Proofs/LadderSym.lean#L52)
- [`GapTwo.Ladder.model`](../Lean/Proofs/LadderSigns.lean#L22)
- [`GapTwo.Ladder.model_side`](../Lean/Proofs/LadderSigns.lean#L30)
- [`GapTwo.Ladder.actual_side`](../Lean/Proofs/LadderSigns.lean#L53)
- [`GapTwo.Ladder.advance`](../Lean/Proofs/LadderSigns.lean#L65)
- [`GapTwo.Ladder.signed_sum`](../Lean/Proofs/LadderPair.lean#L22)
- [`GapTwo.Ladder.pair`](../Lean/Proofs/LadderPair.lean#L33)
- [`GapTwo.Ladder.choose_depth`](../Lean/Proofs/LadderPair.lean#L40)
- [`GapTwo.Ladder.comparison`](../Lean/Proofs/LadderSelect.lean#L22)
- [`GapTwo.Ladder.single`](../Lean/Proofs/LadderSelect.lean#L32)

## moment-ladder-band

**Charging the first omitted term once**

- [`GapTwo.Ladder.separated`](../Lean/Proofs/LadderPacking.lean#L21)
- [`GapTwo.Ladder.pack_once`](../Lean/Proofs/LadderPacking.lean#L32)
- [`GapTwo.Ladder.base_factor`](../Lean/Proofs/LadderBand.lean#L29)
- [`GapTwo.Ladder.base_slide`](../Lean/Proofs/LadderBand.lean#L34)
- [`GapTwo.Ladder.band`](../Lean/Proofs/LadderBand.lean#L47)
- [`GapTwo.Ladder.margin`](../Lean/Proofs/LadderProduct.lean#L22)
- [`GapTwo.Ladder.available`](../Lean/Proofs/LadderProduct.lean#L36)
- [`GapTwo.Ladder.sum_g`](../Lean/Proofs/LadderProduct.lean#L41)
- [`GapTwo.Ladder.omitted`](../Lean/Proofs/LadderProduct.lean#L55)
- [`GapTwo.Ladder.increase`](../Lean/Proofs/LadderStep.lean#L22)
- [`GapTwo.Ladder.descend`](../Lean/Proofs/LadderStep.lean#L28)
- [`GapTwo.Ladder.stitch`](../Lean/Proofs/LadderStep.lean#L45)

## moment-ladder-rate

**The cumulative factorial bound and the terminal sieve**

- [`GapTwo.Ladder.log_ratio`](../Lean/Proofs/LadderRate.lean#L24)
- [`GapTwo.Ladder.price_pos`](../Lean/Proofs/LadderRate.lean#L39)
- [`GapTwo.Ladder.next_term`](../Lean/Proofs/LadderRate.lean#L43)
- [`GapTwo.Ladder.price_step`](../Lean/Proofs/LadderRate.lean#L47)
- [`GapTwo.Ladder.inside`](../Lean/Proofs/LadderReserve.lean#L29)
- [`GapTwo.Ladder.power`](../Lean/Proofs/LadderReserve.lean#L34)
- [`GapTwo.Ladder.within`](../Lean/Proofs/LadderReserve.lean#L44)
- [`GapTwo.Ladder.forwards`](../Lean/Proofs/LadderReserve.lean#L57)
- [`GapTwo.Ladder.initial`](../Lean/Proofs/LadderFinal.lean#L26)
- [`GapTwo.Ladder.terminal_cap`](../Lean/Proofs/LadderFinal.lean#L43)
- [`GapTwo.Ladder.last_band`](../Lean/Proofs/LadderTerminal.lean#L21)
- [`GapTwo.Ladder.sky`](../Lean/Proofs/LadderTerminal.lean#L41)
- [`GapTwo.Ladder.uniform`](../Lean/Proofs/LadderTerminal.lean#L48)
- [`GapTwo.Ladder.constant_ratio`](../Lean/Proofs/LadderTerminal.lean#L54)

## moment-ladder-limit

**Arbitrarily slow growth and a fixed twelve-sum example**

- [`GapTwo.Ladder.ratio_fee`](../Lean/Proofs/LadderWindow.lean#L39)
- [`GapTwo.Ladder.lower`](../Lean/Proofs/LadderWindow.lean#L46)
- [`GapTwo.Ladder.implication`](../Lean/Proofs/LadderWindow.lean#L59)
- [`GapTwo.Ladder.five`](../Lean/Proofs/LadderTwelve.lean#L19)
- [`GapTwo.Ladder.twelve`](../Lean/Proofs/LadderTwelve.lean#L22)
- [`GapTwo.Ladder.twelve_rule`](../Lean/Proofs/LadderTwelve.lean#L28)
- [`GapTwo.Ladder.twelve_goal`](../Lean/Proofs/LadderTwelve.lean#L36)
- [`GapTwo.Ladder.free`](../Lean/Proofs/LadderSlow.lean#L22)
- [`GapTwo.Ladder.rows_grow`](../Lean/Proofs/LadderSlow.lean#L43)
- [`GapTwo.Ladder.fee_limit`](../Lean/Proofs/LadderSlow.lean#L49)
- [`GapTwo.Ladder.radius`](../Lean/Proofs/LadderLimit.lean#L21)
- [`GapTwo.Ladder.slow`](../Lean/Proofs/LadderLimit.lean#L35)

## sizes

**Selecting 34, 38 and 50 admissible shifts**

- [`Calculator.Selection.upper`](../Lean/Proofs/Selection.lean#L118)
- [`PrimeWindows.Gap.Extract.Sites38.select`](../Lean/Proofs/Selection38.lean#L402)
- [`PrimeWindows.Gap.Extract.Sites50.select`](../Lean/Proofs/Selection50.lean#L795)
- [`PrimeWindows.Gap.Extract.Single.same_size`](../Lean/Proofs/SingleBaseline.lean#L55)

## overlap

**Charging a triple overlap once**

- [`PrimeWindows.Gap.Extract.Overlap.funds`](../Lean/Proofs/Overlap.lean#L28)
- [`PrimeWindows.Gap.Extract.Overlap.forbidden`](../Lean/Proofs/Overlap.lean#L52)
- [`PrimeWindows.Gap.Extract.Sites50.select`](../Lean/Proofs/Selection50.lean#L795)
- [`PrimeWindows.Gap.Extract.Weighted50.select`](../Lean/Proofs/Weighted50.lean#L824)

## selection

**A set of 166 with no admissible 34-subset**

- [`Calculator.Selection.size`](../Lean/Proofs/Selection.lean#L95)
- [`Calculator.Selection.sample_check`](../Lean/Proofs/Selection.lean#L99)
- [`Calculator.Selection.obstruction`](../Lean/Proofs/Selection.lean#L101)
- [`Calculator.Selection.range_of_cutoffs`](../Lean/Proofs/Selection.lean#L110)

## widths

**Two minimum-diameter tests**

- [`PrimeWindows.Gap.width34`](../Lean/Proofs/GapNarrow.lean#L72)
- [`PrimeWindows.Gap.Extract.narrowSix`](../Lean/Proofs/GapSixWidth.lean#L27)
- [`PrimeWindows.Gap.Extract.least_six`](../Lean/Proofs/GapSixWidth.lean#L30)

## sieve50

**Two prime hits in each eligible progression**

- [`PrimeWindows.Gap.Dyadic.tagged`](../Lean/Proofs/AfterDyadic.lean#L27)
- [`PrimeWindows.Gap.Tagged.meets`](../Lean/Proofs/AfterDyadic.lean#L36)
- [`PrimeWindows.Gap.Excess.dyadic`](../Lean/Proofs/Progressions.lean#L29)
- [`PrimeWindows.Gap.same_wheel`](../Lean/Proofs/Progressions.lean#L26)
- [`PrimeWindows.Gap.fromBV`](../Lean/Proofs/Sieve50.lean#L20)
- [`PrimeWindows.Gap.positive50`](../Lean/Proofs/Certified.lean#L14)
- [`PrimeWindows.Gap.hits50`](../Lean/Proofs/Certified.lean#L17)
- [`PrimeWindows.Gap.all_lengths`](../Lean/Proofs/Certified.lean#L20)
- [`PrimeWindows.Gap.three_classes`](../Lean/Proofs/Certified.lean#L25)
- [`PrimeWindows.Gap.after_million`](../Lean/Proofs/Certified.lean#L32)
- [`PrimeWindows.Gap.explicit_million`](../Lean/Proofs/Certified.lean#L37)

## ford

**Transferring a fixed number of shifts to gap counts**

- [`PrimeWindows.Gap.Extract.Counts.fixed`](../Lean/Proofs/CountForms.lean#L44)
- [`PrimeWindows.Gap.Extract.Counts.scales`](../Lean/Proofs/CountForms.lean#L93)
- [`PrimeWindows.Gap.Extract.Counts.all_counts`](../Lean/Proofs/CountForms.lean#L101)
- [`PrimeWindows.Gap.Extract.Counts.million`](../Lean/Proofs/CountForms.lean#L111)

## threeclasses

**Three residue classes and the 50-shift bound**

- [`PrimeWindows.Gap.Extract.Modular.Triad.certificate`](../Lean/Proofs/TriadCount.lean#L50)
- [`PrimeWindows.Gap.Extract.Modular.Triad.ford`](../Lean/Proofs/TriadCount.lean#L82)
- [`Calculator.BenchSignals.three`](../Lean/Proofs/BenchSignals.lean#L38)

## mirror50

**A second fixed position bounds duplicate representations**

- [`PrimeWindows.Gap.Extract.Modular.Triad.balance`](../Lean/Proofs/TriadBudget.lean#L18)
- [`PrimeWindows.Gap.Extract.Modular.Triad.budget`](../Lean/Proofs/TriadBudget.lean#L58)
- [`PrimeWindows.Gap.Extract.Modular.Triad.mirror`](../Lean/Proofs/TriadMirror.lean#L24)
- [`PrimeWindows.Gap.Extract.Modular.Triad.refill`](../Lean/Proofs/TriadMirror.lean#L59)
- [`PrimeWindows.Gap.Extract.Modular.Triad.split_cover`](../Lean/Proofs/TriadFibres.lean#L46)
- [`PrimeWindows.Gap.Extract.Modular.Triad.choose_side`](../Lean/Proofs/TriadFibres.lean#L80)
- [`PrimeWindows.Gap.Extract.Modular.Triad.two_anchors`](../Lean/Proofs/TriadSwap.lean#L50)
- [`PrimeWindows.Gap.Extract.Modular.Triad.reflect_y`](../Lean/Proofs/TriadReject.lean#L13)
- [`PrimeWindows.Gap.Extract.Modular.Triad.reject`](../Lean/Proofs/TriadReject.lean#L46)
- [`PrimeWindows.Gap.Extract.Modular.Triad.all_cutoffs`](../Lean/Proofs/TriadResult.lean#L13)
- [`PrimeWindows.Gap.Extract.Modular.Triad.refined`](../Lean/Proofs/TriadResult.lean#L56)

## collisions50

**Coincident forbidden separations force four more shifts**

- [`PrimeWindows.Gap.Extract.Modular.Triad.smaller_price`](../Lean/Proofs/PairedShifts.lean#L106)
- [`PrimeWindows.Gap.Extract.Modular.Triad.force_net`](../Lean/Proofs/PairedShifts.lean#L118)
- [`PrimeWindows.Gap.Extract.Modular.Triad.net77`](../Lean/Proofs/PairedShifts.lean#L195)
- [`PrimeWindows.Gap.Extract.Modular.Triad.by_bins`](../Lean/Proofs/PairBudget.lean#L102)
- [`PrimeWindows.Gap.Extract.Modular.Triad.seed_mem`](../Lean/Proofs/PairBudget.lean#L191)
- [`PrimeWindows.Gap.Extract.Modular.Triad.extra77`](../Lean/Proofs/PairBudget.lean#L198)
- [`PrimeWindows.Gap.Extract.Modular.Triad.forced_more`](../Lean/Proofs/PairBudget.lean#L206)
- [`PrimeWindows.Gap.Extract.Modular.Triad.new_bin`](../Lean/Proofs/PairBudget.lean#L215)
- [`PrimeWindows.Gap.Extract.Modular.Triad.net_count`](../Lean/Proofs/PairBudget.lean#L227)
- [`PrimeWindows.Gap.Extract.Modular.Triad.net_million`](../Lean/Proofs/PairBudget.lean#L232)

## paired50

**Two translated copies force extra sizes in each residue class**

- [`PrimeWindows.Gap.Extract.Modular.Triad.folded`](../Lean/Proofs/PairedShifts.lean#L23)
- [`PrimeWindows.Gap.Extract.Modular.Triad.early`](../Lean/Proofs/PairedShifts.lean#L69)
- [`PrimeWindows.Gap.Extract.Modular.Triad.force`](../Lean/Proofs/PairedShifts.lean#L211)
- [`PrimeWindows.Gap.Extract.Modular.Triad.shift77`](../Lean/Proofs/PairedShifts.lean#L225)
- [`PrimeWindows.Gap.Extract.Modular.Triad.shift385`](../Lean/Proofs/PairedShifts.lean#L232)
- [`PrimeWindows.Gap.Extract.Modular.Triad.shift455`](../Lean/Proofs/PairedShifts.lean#L250)
- [`PrimeWindows.Gap.Extract.Modular.Triad.shift715`](../Lean/Proofs/PairedShifts.lean#L271)
- [`PrimeWindows.Gap.Extract.Modular.Triad.grid_bounds`](../Lean/Proofs/PairedResidues.lean#L21)
- [`PrimeWindows.Gap.Extract.Modular.Triad.distinct`](../Lean/Proofs/PairedResidues.lean#L69)
- [`PrimeWindows.Gap.Extract.Modular.Triad.occupied`](../Lean/Proofs/PairedResidues.lean#L98)
- [`PrimeWindows.Gap.Extract.Modular.Triad.endpoints`](../Lean/Proofs/PairBudget.lean#L15)
- [`PrimeWindows.Gap.Extract.Modular.Triad.crowded`](../Lean/Proofs/PairBudget.lean#L26)
- [`PrimeWindows.Gap.Extract.Modular.Triad.no_cover`](../Lean/Proofs/PairBudget.lean#L62)
- [`PrimeWindows.Gap.Extract.Modular.Triad.paired_bound`](../Lean/Proofs/PairBudget.lean#L128)
- [`PrimeWindows.Gap.Extract.Modular.Triad.paired_million`](../Lean/Proofs/PairBudget.lean#L138)
- [`PrimeWindows.Gap.Extract.Modular.Triad.rounded_bins`](../Lean/Proofs/PairBudget.lean#L152)
- [`PrimeWindows.Gap.Extract.Modular.Triad.all_paired`](../Lean/Proofs/PairBudget.lean#L163)
- [`PrimeWindows.Gap.paired_floor`](../Lean/Proofs/Certified.lean#L29)

## sixgrid50

**The shortest guaranteed multiple of six under the 50-shift rule**

- [`PrimeWindows.Gap.SixGrid.after`](../Lean/Proofs/SixGrid.lean#L43)
- [`PrimeWindows.Gap.SixGrid.least`](../Lean/Proofs/SixGrid.lean#L123)
- [`PrimeWindows.Gap.SixGrid.sharp`](../Lean/Proofs/SixGrid.lean#L151)

## barrier50

**The limit of an argument using only admissible differences**

- [`PrimeWindows.Gap.Extract.Barrier.all_large`](../Lean/Proofs/ResidueBarrier.lean#L54)
- [`PrimeWindows.Gap.Extract.Barrier.tally`](../Lean/Proofs/ResidueBarrier.lean#L17)
- [`PrimeWindows.Gap.Extract.Barrier.ceiling`](../Lean/Proofs/ResidueBarrier.lean#L59)
- [`PrimeWindows.Gap.Extract.Barrier.no_transfer`](../Lean/Proofs/ResidueBarrier.lean#L66)

## onemean

**One progression per pattern**

- [`PrimeWindows.Gap.OneProgression.available`](../Lean/Proofs/OneProgression.lean#L25)
- [`PrimeWindows.Gap.OneProgression.capture`](../Lean/Proofs/OneProgression.lean#L79)
- [`PrimeWindows.Gap.OneProgression.corollary`](../Lean/Proofs/OneProgression.lean#L116)

## skipseven

**Avoiding a specified residue**

- [`PrimeWindows.Gap.Extract.Modular.greedy`](../Lean/Proofs/ResidueCover.lean#L17)
- [`PrimeWindows.Gap.Extract.Modular.restricted`](../Lean/Proofs/ResidueCover.lean#L50)
- [`PrimeWindows.Gap.Extract.Modular.Last.pad`](../Lean/Proofs/LastMax.lean#L41)

## lastmax

**Maximum occupancy and the two bounds on gap frequencies**

- [`PrimeWindows.Gap.Extract.Modular.Last.vacancy`](../Lean/Proofs/LastMax.lean#L17)
- [`PrimeWindows.Gap.Extract.Modular.Last.row_limit`](../Lean/Proofs/LastMax.lean#L47)
- [`PrimeWindows.Gap.Extract.Modular.Last.max_gap`](../Lean/Proofs/LastPrices.lean#L17)
- [`PrimeWindows.Gap.Extract.Modular.Last.min_gap`](../Lean/Proofs/LastPrices.lean#L39)

## lastpick

**Two final choices force a counted difference**

- [`PrimeWindows.Gap.Extract.Modular.Last.fresh`](../Lean/Proofs/LastPick.lean#L17)
- [`PrimeWindows.Gap.Extract.Modular.Last.add_one`](../Lean/Proofs/LastPick.lean#L31)
- [`PrimeWindows.Gap.Extract.Modular.Last.pair`](../Lean/Proofs/LastPick.lean#L44)

## lastslice

**Signed differences of occupied classes**

- [`PrimeWindows.Gap.Extract.Modular.Last.adjacent`](../Lean/Proofs/LastSlice.lean#L35)
- [`PrimeWindows.Gap.Extract.Modular.Last.alone`](../Lean/Proofs/LastSlice.lean#L58)

## sevenclasses

**All final choices and the 34-shift bound**

- [`PrimeWindows.Gap.Extract.Modular.Last.overlap`](../Lean/Proofs/LastPrices.lean#L57)
- [`PrimeWindows.Gap.Extract.Modular.Last.deficit`](../Lean/Proofs/LastDeficit.lean#L15)
- [`PrimeWindows.Gap.Extract.Modular.Last.residual`](../Lean/Proofs/LastDeficit.lean#L40)
- [`PrimeWindows.Gap.Extract.Modular.Last.two_slices`](../Lean/Proofs/LastDeficit.lean#L53)
- [`PrimeWindows.Gap.Extract.Modular.Last.threshold`](../Lean/Proofs/LastCount.lean#L57)
- [`PrimeWindows.Gap.Extract.Modular.Last.result`](../Lean/Proofs/LastCount.lean#L69)
- [`PrimeWindows.Gap.last_million`](../Lean/Proofs/LastRows.lean#L13)
- [`PrimeWindows.Gap.Frequency.FullRoots.last_many`](../Lean/Proofs/LastRows.lean#L23)
- [`Calculator.BenchSignals.seven`](../Lean/Proofs/BenchSignals.lean#L23)

## focusstart

**Six required residue classes and the largest fiber**

- [`PrimeWindows.Gap.Extract.Modular.Last.budget`](../Lean/Proofs/LastPeak.lean#L18)
- [`PrimeWindows.Gap.Extract.Modular.Last.identity`](../Lean/Proofs/LastPeak.lean#L42)
- [`PrimeWindows.Gap.Extract.Modular.Last.top`](../Lean/Proofs/LastPeak.lean#L50)

## focussteps

**Successive lower bounds on the maximum**

- [`PrimeWindows.Gap.Extract.Modular.Last.outside`](../Lean/Proofs/LastFocus.lean#L16)
- [`PrimeWindows.Gap.Extract.Modular.Last.middle`](../Lean/Proofs/LastFocus.lean#L37)
- [`PrimeWindows.Gap.Extract.Modular.Last.improve`](../Lean/Proofs/LastFocus.lean#L51)
- [`PrimeWindows.Gap.Extract.Modular.Last.focus`](../Lean/Proofs/LastFocus.lean#L65)

## focuspair

**Bounding pairs of fibers at the maximizing shift**

- [`PrimeWindows.Gap.Extract.Modular.Last.either`](../Lean/Proofs/LastDouble.lean#L23)
- [`PrimeWindows.Gap.Extract.Modular.Last.combined_slices`](../Lean/Proofs/LastDouble.lean#L52)

## focusend

**Uniform count and sharper large-cutoff count**

- [`PrimeWindows.Gap.Extract.Modular.Last.alternatives`](../Lean/Proofs/LastCount.lean#L51)
- [`PrimeWindows.Gap.Extract.Modular.Last.uniform`](../Lean/Proofs/LastCount.lean#L61)
- [`PrimeWindows.Gap.Extract.Modular.Last.stronger`](../Lean/Proofs/LastCount.lean#L65)
- [`PrimeWindows.Gap.last_million`](../Lean/Proofs/LastRows.lean#L13)
- [`PrimeWindows.Gap.Frequency.FullRoots.last_many`](../Lean/Proofs/LastRows.lean#L23)
- [`Calculator.BenchSignals.seven`](../Lean/Proofs/BenchSignals.lean#L23)
- [`Calculator.BenchSignals.reference`](../Lean/Proofs/BenchSignals.lean#L68)
- [`Calculator.BenchSignals.released_rounding`](../Lean/Proofs/BenchSignals.lean#L63)

## lockpeak

**First and second largest class in the six-class cover**

- [`PrimeWindows.Gap.Extract.Modular.Last.balance`](../Lean/Proofs/LockBudget.lean#L20)
- [`PrimeWindows.Gap.Extract.Modular.Last.spent`](../Lean/Proofs/LockBudget.lean#L27)
- [`PrimeWindows.Gap.Extract.Modular.Last.one_fee`](../Lean/Proofs/LockBudget.lean#L33)
- [`PrimeWindows.Gap.Extract.Modular.Last.sum_fee`](../Lean/Proofs/LockBudget.lean#L44)
- [`PrimeWindows.Gap.Extract.Modular.Last.deposit`](../Lean/Proofs/LockBudget.lean#L65)
- [`PrimeWindows.Gap.Extract.Modular.Last.reverse_fee`](../Lean/Proofs/LockPeak.lean#L17)
- [`PrimeWindows.Gap.Extract.Modular.Last.peak28`](../Lean/Proofs/LockPeak.lean#L30)
- [`PrimeWindows.Gap.Extract.Modular.Last.peak69`](../Lean/Proofs/LockPeak.lean#L51)

## lockrates

**Numeric lower bounds away from one residue**

- [`PrimeWindows.Gap.Extract.Modular.Last.ceiling`](../Lean/Proofs/LockRates.lean#L17)
- [`PrimeWindows.Gap.Extract.Modular.Last.reserve`](../Lean/Proofs/LockRates.lean#L33)
- [`PrimeWindows.Gap.Extract.Modular.Last.floors`](../Lean/Proofs/LockRates.lean#L42)

## lockvoids

**Two vacant positions force another size**

- [`PrimeWindows.Gap.Extract.Modular.Last.missing`](../Lean/Proofs/LockVoids.lean#L19)
- [`PrimeWindows.Gap.Extract.Modular.Last.boxes`](../Lean/Proofs/LockVoids.lean#L48)
- [`PrimeWindows.Gap.Extract.Modular.Last.residual_pair`](../Lean/Proofs/LockVoids.lean#L57)
- [`PrimeWindows.Gap.Extract.Modular.Last.aim`](../Lean/Proofs/LockAdjacent.lean#L17)
- [`PrimeWindows.Gap.Extract.Modular.Last.two_voids`](../Lean/Proofs/LockAdjacent.lean#L27)
- [`PrimeWindows.Gap.Extract.Modular.Last.marked`](../Lean/Proofs/LockResult.lean#L16)
- [`PrimeWindows.Gap.Extract.Modular.Last.by_two_slots`](../Lean/Proofs/LastCount.lean#L14)
- [`PrimeWindows.Gap.Extract.Modular.Last.result`](../Lean/Proofs/LastCount.lean#L69)

## avoid

**Avoiding a prescribed list of differences**

- [`PrimeWindows.Gap.Extract.Modular.Last.accounting`](../Lean/Proofs/LastAccount.lean#L16)
- [`PrimeWindows.Gap.Extract.Modular.Next.three_exits`](../Lean/Proofs/NextCover.lean#L18)
- [`PrimeWindows.Gap.Extract.Modular.Next.extend`](../Lean/Proofs/NextCover.lean#L42)
- [`PrimeWindows.Gap.Extract.Modular.Next.thin`](../Lean/Proofs/NextPattern.lean#L20)
- [`PrimeWindows.Gap.Extract.Modular.Next.generate`](../Lean/Proofs/NextPattern.lean#L58)
- [`PrimeWindows.Gap.Extract.Modular.Next.million`](../Lean/Proofs/NextPattern.lean#L81)

## certify

**Testing a proposed pattern against an input list**

- [`PrimeWindows.Gap.Extract.Modular.Next.meaning`](../Lean/Proofs/NextCertificate.lean#L29)
- [`PrimeWindows.Gap.Extract.Modular.Next.certificate`](../Lean/Proofs/NextCertificate.lean#L19)

## adaptive

**What a successful reply contributes to the count**

- [`PrimeWindows.Gap.Extract.Modular.Next.accept`](../Lean/Proofs/NextChain.lean#L21)
- [`PrimeWindows.Gap.Extract.Modular.Next.fresh_question`](../Lean/Proofs/NextChain.lean#L37)
- [`PrimeWindows.Gap.Extract.Modular.Next.verified`](../Lean/Proofs/NextChain.lean#L49)
- [`PrimeWindows.Gap.Extract.Modular.Next.progress`](../Lean/Proofs/NextChain.lean#L63)
- [`PrimeWindows.Gap.Extract.Modular.Next.at_goal`](../Lean/Proofs/NextChain.lean#L74)
- [`PrimeWindows.Gap.Extract.Modular.Next.obstruction`](../Lean/Proofs/NextChain.lean#L82)

## uniformclasses

**Uniformity over the residue class**

- [`PrimeWindows.Gap.Frequency.uniform_index`](../Lean/Proofs/StartUniform.lean#L12)

## published

**Using a published mean as an input**

- [`PrimeWindows.Gap.Published.local_of_estimates`](../Lean/Proofs/PublishedGap.lean#L38)
- [`PrimeWindows.Gap.Published.consequences`](../Lean/Proofs/PublishedGap.lean#L56)
- [`PrimeWindows.Gap.OneProgression.corollary`](../Lean/Proofs/OneProgression.lean#L116)

## surplus34

**One weighted inequality for each pattern of 34 shifts**

- [`PrimeWindows.Gap.WindowSurplus.least`](../Lean/Proofs/WindowSurplus.lean#L26)
- [`PrimeWindows.Gap.WindowSurplus.saving_nonneg`](../Lean/Proofs/WindowSurplus.lean#L34)
- [`PrimeWindows.Gap.WindowSurplus.budget_identity`](../Lean/Proofs/WindowSurplus.lean#L40)
- [`PrimeWindows.Gap.WindowSurplus.sufficient`](../Lean/Proofs/WindowSurplus.lean#L46)
- [`PrimeWindows.Gap.WindowSurplus.tags`](../Lean/Proofs/WindowSurplus.lean#L68)
- [`PrimeWindows.Gap.WindowSurplus.of_limits`](../Lean/Proofs/WindowSurplus.lean#L75)
- [`PrimeWindows.Gap.WindowSurplus.results`](../Lean/Proofs/WindowSurplus.lean#L91)

## outer

**Bounding the outer quadratic form**

- [`PrimeWindows.Gap.Bare.Price.large_price`](../Lean/Proofs/GapEndpointAll.lean#L17)
- [`PrimeWindows.Gap.Frequency.stronger0`](../Lean/Proofs/StartTrial.lean#L68)
- [`PrimeWindows.Gap.Frequency.stronger`](../Lean/Proofs/StartTrial.lean#L75)

## strip

**A quantitative bound on the discarded strip**

- [`PrimeWindows.Gap.Frequency.toll_interval`](../Lean/Proofs/StripPrime.lean#L60)
- [`PrimeWindows.Gap.Frequency.scale_strip`](../Lean/Proofs/StripWeight.lean#L65)

## fulltable

**Regularity on the full grid**

- [`PrimeWindows.Gap.Frequency.FullRoots.legal`](../Lean/Proofs/FullLegal.lean#L54)
- [`PrimeWindows.Gap.Frequency.FullRoots.realize`](../Lean/Proofs/FullLegal.lean#L93)
- [`PrimeWindows.Gap.Frequency.FullRoots.hereditary`](../Lean/Proofs/FullStep.lean#L59)
- [`PrimeWindows.Gap.Frequency.FullRoots.insert_one`](../Lean/Proofs/FullInsert.lean#L17)
- [`PrimeWindows.Gap.Frequency.FullRoots.point_step`](../Lean/Proofs/FullInsert.lean#L62)
- [`PrimeWindows.Gap.Frequency.FullRoots.regular`](../Lean/Proofs/FullWeights.lean#L102)
- [`PrimeWindows.Gap.Frequency.FullRoots.coordinate`](../Lean/Proofs/FullCoordinates.lean#L19)
- [`PrimeWindows.Gap.Frequency.FullRoots.nodal`](../Lean/Proofs/FullCoordinates.lean#L51)
- [`PrimeWindows.Gap.Frequency.FullRoots.outer_valid`](../Lean/Proofs/FullProfile.lean#L35)

## rough

**Extracting starts free of small prime factors**

- [`PrimeWindows.Gap.Frequency.control_peak`](../Lean/Proofs/StartClean.lean#L57)
- [`PrimeWindows.Gap.Frequency.survive`](../Lean/Proofs/StartTransfer.lean#L25)
- [`PrimeWindows.Gap.Frequency.select`](../Lean/Proofs/StartRate.lean#L23)
- [`PrimeWindows.Gap.Frequency.follows`](../Lean/Proofs/StartRate.lean#L54)

## frequent

**From a positive excess to repeated gaps**

- [`PrimeWindows.Gap.Frequency.best_pair`](../Lean/Proofs/StartPairs.lean#L47)
- [`PrimeWindows.Gap.Frequency.from_net`](../Lean/Proofs/StartThreshold.lean#L28)
- [`PrimeWindows.Gap.Frequency.from_primary`](../Lean/Proofs/StartThreshold.lean#L58)
- [`PrimeWindows.Gap.Frequency.threshold`](../Lean/Proofs/StartThreshold.lean#L40)
- [`PrimeWindows.Gap.Frequency.FullRoots.frequency`](../Lean/Proofs/FullThreshold.lean#L32)
- [`PrimeWindows.Gap.Frequency.FullRoots.via_means`](../Lean/Proofs/FullThreshold.lean#L39)
- [`PrimeWindows.Gap.Frequency.FullRoots.via_joint`](../Lean/Proofs/FullThreshold.lean#L47)

## differences

**Arbitrary prime pairs and smooth differences**

- [`PrimeWindows.Gap.Differences.arbitrary`](../Lean/Proofs/DifferenceRows.lean#L48)
- [`PrimeWindows.Gap.Differences.five`](../Lean/Proofs/DifferenceRows.lean#L31)

## smooth

**Consecutive prime differences and a frequency implication**

- [`PrimeWindows.Gap.Differences.consecutive`](../Lean/Proofs/DifferenceRows.lean#L49)
- [`PrimeWindows.Gap.Differences.after_long`](../Lean/Proofs/DifferenceRows.lean#L50)
- [`PrimeWindows.Gap.Differences.frequency`](../Lean/Proofs/DifferenceRows.lean#L52)
- [`PrimeWindows.Gap.Erase.six_rows`](../Lean/Proofs/EraseSource.lean#L52)

## projection

**Losses in the projected score**

- [`PrimeWindows.Gap.Published.grid_terms`](../Lean/Proofs/PublishedScore.lean#L36)
- [`PrimeWindows.Gap.Published.credit_bound`](../Lean/Proofs/PublishedScore.lean#L49)
- [`PrimeWindows.Gap.Published.ordinary_bounds`](../Lean/Proofs/PublishedScore.lean#L60)

## border

**Quadratic comparisons on the boundary**

- [`PrimeWindows.Gap.Schur.zero_check`](../Lean/Proofs/GapBorder.lean#L31)
- [`PrimeWindows.Gap.Schur.single_check`](../Lean/Proofs/GapBorder.lean#L34)
- [`PrimeWindows.Gap.Schur.pair_check`](../Lean/Proofs/GapBorder.lean#L37)
- [`PrimeWindows.Gap.Schur.compare`](../Lean/Proofs/GapBorder.lean#L54)

## conserved

**Retaining part of the quadratic credit**

- [`PrimeWindows.Gap.Published.conserved`](../Lean/Proofs/PublishedScore.lean#L74)
- [`PrimeWindows.Gap.Published.loss`](../Lean/Proofs/PublishedScore.lean#L85)

## fiveintegrals

**Five integral enclosures and their numerical consequences**

- [`PrimeWindows.Gap.Renewal.coverage`](../Lean/Proofs/GapGridCuts.lean#L35)
- [`PrimeWindows.Gap.Renewal.bracket_ok`](../Lean/Proofs/GapGridCuts.lean#L46)
- [`PrimeWindows.Gap.Renewal.cover_band`](../Lean/Proofs/GapGridCuts.lean#L48)
- [`PrimeWindows.Gap.Renewal.Buchstab.all`](../Lean/Proofs/RenewalIntegral.lean#L67)
- [`PrimeWindows.Gap.Recompute.five_integrals`](../Lean/Proofs/IntegralScores.lean#L28)
- [`PrimeWindows.Gap.Recompute.original_targets`](../Lean/Proofs/IntegralScores.lean#L45)
- [`PrimeWindows.Gap.Recompute.refined_targets`](../Lean/Proofs/IntegralScores.lean#L51)

## density

**The tilted density comparison**

- [`PrimeWindows.Gap.Renewal.Buchstab.dominates`](../Lean/Proofs/TiltDensity.lean#L66)
- [`PrimeWindows.Gap.Renewal.Buchstab.together`](../Lean/Proofs/TiltConvolution.lean#L62)

## omitted

**Charging the omitted coordinate profiles**

- [`PrimeWindows.Gap.Renewal.Buchstab.profiles`](../Lean/Proofs/TiltColumn.lean#L49)
- [`PrimeWindows.Gap.Renewal.Buchstab.charge`](../Lean/Proofs/TiltProjection.lean#L16)
- [`PrimeWindows.Gap.Renewal.Omitted.charge16`](../Lean/Proofs/TiltSixteen.lean#L69)

## truncation

**A separate truncation bound**

- [`PrimeWindows.Gap.Recompute.trunc`](../Lean/Proofs/Truncation.lean#L48)
- [`PrimeWindows.Gap.Recompute.direct`](../Lean/Proofs/Truncation.lean#L59)

## scoresfromdata

**Converting score bounds to margins and loss**

- [`PrimeWindows.Gap.Recompute.scores_from_data`](../Lean/Proofs/ScoreProof.lean#L40)
- [`PrimeWindows.Gap.Recompute.saved`](../Lean/Proofs/ScoreProof.lean#L56)

## net

**A single pooled excess test**

- [`PrimeWindows.Gap.Frequency.earned`](../Lean/Proofs/StartMass.lean#L61)
- [`PrimeWindows.Gap.Frequency.from_net`](../Lean/Proofs/StartThreshold.lean#L28)

## selective

**Retaining the classes with positive surplus**

- [`PrimeWindows.Gap.Frequency.Selective.net_le`](../Lean/Proofs/ClassSurplus.lean#L28)
- [`PrimeWindows.Gap.Frequency.Selective.dominates`](../Lean/Proofs/ClassSurplus.lean#L35)
- [`PrimeWindows.Gap.Frequency.Selective.pay_useful`](../Lean/Proofs/ClassSurplus.lean#L44)
- [`PrimeWindows.Gap.Frequency.Selective.holds`](../Lean/Proofs/ClassSurplus.lean#L62)
- [`PrimeWindows.Gap.Frequency.Selective.max_value`](../Lean/Proofs/ClassChoose.lean#L21)
- [`PrimeWindows.Gap.Frequency.Selective.selected`](../Lean/Proofs/ClassChoose.lean#L28)

## portions

**Combining two tests on a subset of classes**

- [`PrimeWindows.Gap.Frequency.Selective.lower`](../Lean/Proofs/ClassChoose.lean#L38)
- [`PrimeWindows.Gap.Frequency.Selective.mass_share`](../Lean/Proofs/ClassChoose.lean#L50)
- [`PrimeWindows.Gap.Frequency.Selective.frequent`](../Lean/Proofs/ClassChoose.lean#L61)
- [`PrimeWindows.Gap.Frequency.Selective.under_joint`](../Lean/Proofs/ClassInput.lean#L26)
- [`PrimeWindows.Gap.Frequency.Selective.under_either`](../Lean/Proofs/ClassInput.lean#L35)
- [`PrimeWindows.Gap.Frequency.Selective.obtain_pair`](../Lean/Proofs/ClassInput.lean#L47)
- [`PrimeWindows.Gap.Frequency.Selective.full_grants`](../Lean/Proofs/ClassInput.lean#L55)
- [`PrimeWindows.Gap.Frequency.Selective.common_grants`](../Lean/Proofs/ClassInput.lean#L63)
- [`PrimeWindows.Gap.Frequency.Selective.by_portion`](../Lean/Proofs/ClassRows.lean#L24)
- [`PrimeWindows.Gap.Frequency.Selective.by_signal`](../Lean/Proofs/ClassRows.lean#L33)
- [`PrimeWindows.Gap.Frequency.Selective.capture`](../Lean/Proofs/ClassRows.lean#L37)
- [`PrimeWindows.Gap.Frequency.Selective.combined`](../Lean/Proofs/ClassRows.lean#L43)
- [`PrimeWindows.Gap.Frequency.Selective.via_mixture`](../Lean/Proofs/ClassRows.lean#L53)

## pertrial

**Optimizing auxiliary data separately at every translate**

- [`PrimeWindows.Gap.Frequency.Selective.bank_cap`](../Lean/Proofs/ClassMenu.lean#L34)
- [`PrimeWindows.Gap.Frequency.Selective.enter`](../Lean/Proofs/ClassMenu.lean#L40)
- [`PrimeWindows.Gap.Frequency.Selective.pay_bank`](../Lean/Proofs/ClassMenu.lean#L47)
- [`PrimeWindows.Gap.Frequency.Selective.credit`](../Lean/Proofs/ClassMenu.lean#L60)
- [`PrimeWindows.Gap.Frequency.Selective.by_bank`](../Lean/Proofs/ClassMenu.lean#L69)
- [`PrimeWindows.Gap.Frequency.Selective.per_class`](../Lean/Proofs/ClassMixture.lean#L22)
- [`PrimeWindows.Gap.Frequency.Selective.portions`](../Lean/Proofs/ClassMixture.lean#L38)
- [`PrimeWindows.Gap.Frequency.Selective.separate`](../Lean/Proofs/ClassMixture.lean#L58)
- [`PrimeWindows.Gap.Frequency.Selective.all_separate`](../Lean/Proofs/ClassMixture.lean#L70)

## moving

**Varying the pattern on the finite search space**

- [`PrimeWindows.Gap.Frequency.Selective.mem_pool`](../Lean/Proofs/NextLocal.lean#L22)
- [`PrimeWindows.Gap.Frequency.Selective.nonempty`](../Lean/Proofs/NextLocal.lean#L25)
- [`PrimeWindows.Gap.Frequency.Selective.one`](../Lean/Proofs/NextLocal.lean#L28)
- [`PrimeWindows.Gap.Frequency.Selective.size`](../Lean/Proofs/NextLocal.lean#L33)
- [`PrimeWindows.Gap.Frequency.Selective.blocked`](../Lean/Proofs/NextLocal.lean#L36)
- [`PrimeWindows.Gap.Frequency.Selective.zero`](../Lean/Proofs/NextLocal.lean#L43)
- [`PrimeWindows.Gap.Frequency.Selective.obstruction`](../Lean/Proofs/NextLocal.lean#L53)
- [`PrimeWindows.Gap.Frequency.Selective.adaptive`](../Lean/Proofs/NextAdaptive.lean#L21)
- [`PrimeWindows.Gap.Frequency.Selective.moves`](../Lean/Proofs/NextAdaptive.lean#L35)
- [`PrimeWindows.Gap.Frequency.Selective.by_moving`](../Lean/Proofs/NextAdaptive.lean#L43)
- [`PrimeWindows.Gap.Frequency.Selective.from_density`](../Lean/Proofs/NextAdaptive.lean#L47)

## bankfamily

**Pattern selection after optimizing weights**

- [`PrimeWindows.Gap.Frequency.Selective.ceiling_if_short`](../Lean/Proofs/ClassFeedback.lean#L27)
- [`PrimeWindows.Gap.Frequency.Selective.flexible_sizes`](../Lean/Proofs/ClassFeedback.lean#L48)
- [`PrimeWindows.Gap.Frequency.Selective.flexible_from_classes`](../Lean/Proofs/ClassFeedback.lean#L59)

## mixedterms

**Mixed terms and the moment identity**

- [`PrimeWindows.Gap.TrialBounds.cancel_limit`](../Lean/Proofs/RootCancel.lean#L46)
- [`PrimeWindows.Gap.TrialBounds.recover_moments`](../Lean/Proofs/RootTransfer.lean#L50)

## bareproduct

**A product comparison for the restricted profiles**

- [`PrimeWindows.Gap.RootBasis.elementary_eu`](../Lean/Proofs/RootTail.lean#L76)
- [`PrimeWindows.Gap.RootBasis.disputes`](../Lean/Proofs/RootDisputes.lean#L36)
- [`PrimeWindows.Gap.RootBasis.total_cost`](../Lean/Proofs/RootTickets.lean#L60)
- [`PrimeWindows.Gap.RootBasis.error_zero`](../Lean/Proofs/RootDecay.lean#L55)
- [`PrimeWindows.Gap.RootBasis.automatic`](../Lean/Proofs/RootAutomatic.lean#L53)

## triallimits

**Remaining analytic inputs of the score test**

- [`PrimeWindows.Gap.TrialBounds.reduced_three`](../Lean/Proofs/RootScores.lean#L23)
- [`PrimeWindows.Gap.TrialBounds.three`](../Lean/Proofs/TrialJoint.lean#L41)

## retained

**Two-hit mass after deletions**

- [`PrimeWindows.Gap.Frequency.earned`](../Lean/Proofs/StartMass.lean#L61)
- [`PrimeWindows.Gap.Frequency.joint`](../Lean/Proofs/StartJoint.lean#L76)
- [`PrimeWindows.Gap.Frequency.threshold`](../Lean/Proofs/StartThreshold.lean#L40)

## pairbudget

**A sufficient payment for an improved gap bound**

- [`PrimeWindows.Gap.Flanks.Approx.full_pairs`](../Lean/Proofs/LiveCap.lean#L41)
- [`PrimeWindows.Gap.Flanks.Approx.cost_floor`](../Lean/Proofs/LiveCap.lean#L74)
- [`PrimeWindows.Gap.Flanks.solve_with_pairs`](../Lean/Proofs/LiveCap.lean#L101)

## shared

**An exclusion budget with shared starts**

- [`PrimeWindows.Gap.Flanks.Witness.from_count`](../Lean/Proofs/GapSmoothBill.lean#L25)
- [`PrimeWindows.Gap.Flanks.Witness.updated_exclusion`](../Lean/Proofs/LiveCap.lean#L112)

## wheel

**Wheel classes and separation of starts**

- [`PrimeWindows.Gap.Flanks.wheel151`](../Lean/Proofs/GapWheel34.lean#L105)
- [`PrimeWindows.Gap.Flanks.slot_limit`](../Lean/Proofs/GapSlotLimit.lean#L17)
- [`PrimeWindows.Gap.Flanks.solve_budget`](../Lean/Proofs/GapSlotLimit.lean#L51)

## trace

**The price of preserving auxiliary inner products**

- [`PrimeWindows.Gap.Trace.Marginals.gram`](../Lean/Proofs/GapTraceFloor.lean#L30)
- [`PrimeWindows.Gap.Trace.Marginals.projection`](../Lean/Proofs/GapTraceFloor.lean#L47)
- [`PrimeWindows.Gap.Trace.Marginals.barrier`](../Lean/Proofs/GapTraceFloor.lean#L60)
- [`PrimeWindows.Gap.Trace.price`](../Lean/Proofs/GapTraceCost.lean#L41)
- [`PrimeWindows.Gap.Trace.ratios`](../Lean/Proofs/GapTraceCost.lean#L49)

## labels

**Counting starts with specified labels**

- [`PrimeWindows.Gap.Progression.Right.class_count`](../Lean/Proofs/GapBlockRoster.lean#L382)
- [`PrimeWindows.Gap.Progression.Bands.Measured.copies`](../Lean/Proofs/GapLabelFlow.lean#L18)
- [`PrimeWindows.Gap.Progression.Right.pooled`](../Lean/Proofs/GapLabelTotal.lean#L16)
- [`PrimeWindows.Gap.Progression.Right.every_fixed`](../Lean/Proofs/GapLabelCopies.lean#L80)

## dual

**Dualizing the absolute discrepancy**

- [`PrimeWindows.FixedShift.dual`](../Lean/Proofs/ShiftMarks.lean#L30)
- [`PrimeWindows.FixedShift.all_subfamilies`](../Lean/Proofs/ShiftMarks.lean#L37)
- [`PrimeWindows.FixedShift.zhu_sum`](../Lean/Proofs/ShiftMarks.lean#L47)

## grid

**The coefficient from four signed estimates**

- [`Calculator.PairPrice.integral`](../Lean/Proofs/PairPrice.lean#L330)
- [`Calculator.PairPrice.ceiling`](../Lean/Proofs/PairPrice.lean#L332)
- [`Calculator.PairPrice.transfer`](../Lean/Proofs/PairPrice.lean#L339)
- [`Calculator.TwinCharge.Alternative.better`](../Lean/Proofs/Reprice.lean#L40)
- [`Calculator.TwinCharge.Alternative.new_cap`](../Lean/Proofs/Reprice.lean#L47)

## finitewitness

**Strict improvement for a particular prime**

- [`Calculator.ChenCharge.Saving.prime`](../Lean/Proofs/ChenWitness.lean#L18)
- [`Calculator.ChenCharge.Saving.product`](../Lean/Proofs/ChenWitness.lean#L24)
- [`Calculator.ChenCharge.Saving.strict`](../Lean/Proofs/ChenWitness.lean#L48)

## signedcount

**Sign and multiplicity of factor counts**

- [`Calculator.ChenCharge.four_cost`](../Lean/Proofs/ChenFactors.lean#L70)
- [`Calculator.ChenCharge.finite`](../Lean/Proofs/ChenRows.lean#L40)
- [`Calculator.ChenCharge.decompose`](../Lean/Proofs/ChenRows.lean#L53)
- [`Calculator.ChenCharge.all_three`](../Lean/Proofs/ChenRows.lean#L86)

## exactmass

**A rational enclosure for the product mass**

- [`Calculator.PatternMass.exact_total`](../Lean/Proofs/MassExact.lean#L31)
- [`Calculator.PatternMass.proved`](../Lean/Proofs/MassExact.lean#L38)

## triplegrid

**The three meshes for ordered triples**

- [`PrimeWindows.Regions.UnionPrice.row12`](../Lean/Proofs/UnionTicks.lean#L215)
- [`PrimeWindows.Regions.UnionPrice.row13`](../Lean/Proofs/UnionTicks.lean#L307)
- [`PrimeWindows.Regions.UnionPrice.row14`](../Lean/Proofs/UnionTicks.lean#L335)
- [`PrimeWindows.Regions.UnionPrice.dense_cells`](../Lean/Proofs/UnionGain.lean#L25)
- [`PrimeWindows.Regions.UnionPrice.coefficients`](../Lean/Proofs/UnionGain.lean#L38)

## sixgrid

**The cells for six prime factors**

- [`PrimeWindows.Regions.Switch.counted`](../Lean/Proofs/SwitchCells.lean#L372)
- [`Calculator.Fan.pairwise`](../Lean/Proofs/FanGeometry.lean#L61)
- [`Calculator.Fan.audited`](../Lean/Proofs/FanGain.lean#L57)
- [`Calculator.Fan.gain`](../Lean/Proofs/FanGain.lean#L71)

## addedcharge

**Two disjoint reasons for a deduction**

- [`Calculator.ChenCharge.Coupon.exclusive`](../Lean/Proofs/CancelCharge.lean#L24)
- [`Calculator.ChenCharge.Coupon.saves`](../Lean/Proofs/CancelCharge.lean#L49)
- [`Calculator.ChenCharge.Coupon.charge`](../Lean/Proofs/CancelCharge.lean#L73)
- [`Calculator.ChenCharge.Coupon.absent`](../Lean/Proofs/CancelMarked.lean#L36)
- [`Calculator.ChenCharge.Coupon.short`](../Lean/Proofs/CancelMarked.lean#L53)
- [`Calculator.ChenCharge.Coupon.original`](../Lean/Proofs/CancelMarked.lean#L64)

## addedcells

**The additional six-factor sectors**

- [`PrimeWindows.Regions.Cancel.counted`](../Lean/Proofs/CancelCells.lean#L242)
- [`Calculator.Offset.pairwise`](../Lean/Proofs/CutChart.lean#L69)
- [`Calculator.Added.unique_site`](../Lean/Proofs/CancelIntegral.lean#L22)
- [`Calculator.Added.audited`](../Lean/Proofs/CancelIntegral.lean#L73)
- [`Calculator.Added.gain`](../Lean/Proofs/CancelIntegral.lean#L88)
- [`Calculator.Added.separate_old`](../Lean/Proofs/CancelLevel.lean#L22)
- [`Calculator.Added.choice`](../Lean/Proofs/CancelLevel.lean#L77)

## directgrid

**Direct price on the ordered triple mesh**

- [`PrimeWindows.Regions.SinglePrice.row12`](../Lean/Proofs/SingleTicks.lean#L410)
- [`PrimeWindows.Regions.SinglePrice.row13`](../Lean/Proofs/SingleTicks.lean#L602)
- [`PrimeWindows.Regions.SinglePrice.row14`](../Lean/Proofs/SingleTicks.lean#L650)
- [`PrimeWindows.Regions.SinglePrice.options`](../Lean/Proofs/SingleLedger.lean#L18)
- [`PrimeWindows.Regions.SinglePrice.dense_cells`](../Lean/Proofs/SingleFloor.lean#L27)

## stepintegral

**A lower sum for the switching credit**

- [`Calculator.SieveWindow.saving`](../Lean/Proofs/StepSum.lean#L38)
- [`Calculator.SieveWindow.gain`](../Lean/Proofs/StepEnvelope.lean#L59)

## paircharge

**Extra pairs on the rectangle**

- [`PrimeWindows.PairBand.rectangle`](../Lean/Proofs/PairBand.lean#L78)
- [`Calculator.TwinCharge.pair_iff`](../Lean/Proofs/PairReceipt.lean#L29)
- [`Calculator.TwinCharge.paired`](../Lean/Proofs/PairReceipt.lean#L40)
- [`Calculator.TwinCharge.cancellation`](../Lean/Proofs/PairCancellation.lean#L61)

## reprice

**The additional saving required on the pair side**

- [`Calculator.TwinCharge.original_goal`](../Lean/Proofs/PairPool.lean#L61)
- [`Calculator.TwinCharge.revised_goal`](../Lean/Proofs/PairPool.lean#L64)

## togetherprice

**Selecting a factor and checking the three modulus inequalities**

- [`Calculator.GroupPrice.active`](../Lean/Proofs/GroupGain.lean#L17)
- [`Calculator.GroupPrice.savings`](../Lean/Proofs/GroupGain.lean#L25)
- [`Calculator.GroupPrice.direct`](../Lean/Proofs/GroupGain.lean#L44)
- [`Calculator.GroupPrice.packing`](../Lean/Proofs/GroupPacking.lean#L21)
- [`Calculator.GroupPrice.packed`](../Lean/Proofs/GroupPacking.lean#L32)
- [`Calculator.GroupPrice.pick_one`](../Lean/Proofs/GroupPacking.lean#L37)
- [`Calculator.GroupPrice.selected`](../Lean/Proofs/GroupPacking.lean#L50)

## togethercell

**Summing disjoint tetrahedra inside ordered chambers**

- [`Calculator.GroupPrice.Tag.disjoint`](../Lean/Proofs/GroupDomain.lean#L52)
- [`Calculator.GroupPrice.Fits.determinant`](../Lean/Proofs/GroupVolume.lean#L15)
- [`Calculator.GroupPrice.price_cell`](../Lean/Proofs/GroupVolume.lean#L32)
- [`Calculator.GroupPrice.four_mul`](../Lean/Proofs/GroupHarmonic.lean#L13)
- [`Calculator.GroupPrice.Fits.pays`](../Lean/Proofs/GroupHarmonic.lean#L45)
- [`Calculator.GroupPrice.Fits.lower`](../Lean/Proofs/GroupAmount.lean#L30)
- [`Calculator.GroupPrice.Tree.safe`](../Lean/Proofs/GroupTree.lean#L27)
- [`Calculator.GroupPrice.certify`](../Lean/Proofs/GroupTree.lean#L60)
- [`Calculator.GroupPrice.separated`](../Lean/Proofs/GroupTotal.lean#L25)
- [`Calculator.GroupPrice.earned`](../Lean/Proofs/GroupTotal.lean#L41)
- [`Calculator.GroupPrice.size`](../Lean/Proofs/GroupTotal.lean#L29)
- [`Calculator.GroupPrice.valid02101`](../Lean/Proofs/Group02101.lean#L171)
- [`Calculator.GroupPrice.valid11101`](../Lean/Proofs/Group11101.lean#L129)
- [`Calculator.GroupPrice.valid10201`](../Lean/Proofs/Group10201.lean#L219)
- [`Calculator.GroupPrice.valid01201`](../Lean/Proofs/Group01201.lean#L103)
- [`Calculator.GroupPrice.valid03001`](../Lean/Proofs/Group03001.lean#L97)
- [`Calculator.GroupPrice.valid10111`](../Lean/Proofs/Group10111.lean#L107)
- [`Calculator.GroupPrice.valid02011`](../Lean/Proofs/Group02011.lean#L93)
- [`Calculator.GroupPrice.valid11011`](../Lean/Proofs/Group11011.lean#L55)
- [`Calculator.GroupPrice.valid01111`](../Lean/Proofs/Group01111.lean#L49)

## togetherSW

**Passing the prime interval estimate to the product of two primes**

- [`Calculator.Convolution.pull`](../Lean/Proofs/ConvolutionResidue.lean#L44)
- [`Calculator.Convolution.zero`](../Lean/Proofs/ConvolutionResidue.lean#L36)
- [`Calculator.Convolution.ratio`](../Lean/Proofs/ConvolutionResidue.lean#L25)
- [`Calculator.Convolution.Window.lawful`](../Lean/Proofs/ConvolutionFrame.lean#L38)
- [`Calculator.Convolution.Window.product`](../Lean/Proofs/ConvolutionFrame.lean#L65)
- [`Calculator.Convolution.Window.partition`](../Lean/Proofs/ConvolutionFrame.lean#L50)
- [`Calculator.Convolution.Window.grouped`](../Lean/Proofs/ConvolutionBound.lean#L30)
- [`Calculator.Convolution.Window.sw`](../Lean/Proofs/ConvolutionBound.lean#L55)

## togetherbound

**Passing from the local prices to the two twin bounds**

- [`Calculator.GroupPrice.saving`](../Lean/Proofs/GroupDensity.lean#L37)
- [`Calculator.GroupPrice.integrate`](../Lean/Proofs/GroupDensity.lean#L50)
- [`Calculator.GroupPrice.sum_prices`](../Lean/Proofs/GroupDensity.lean#L60)
- [`Calculator.GroupPrice.expense`](../Lean/Proofs/GroupTransfer.lean#L24)
- [`Calculator.GroupPrice.paid`](../Lean/Proofs/GroupTransfer.lean#L31)
- [`Calculator.GroupPrice.both_rates`](../Lean/Proofs/GroupTransfer.lean#L36)
- [`Calculator.GroupPrice.group_discount`](../Lean/Proofs/GroupResult.lean#L32)
- [`Calculator.GroupPrice.items`](../Lean/Proofs/GroupResult.lean#L24)
- [`Calculator.GroupPrice.upper`](../Lean/Proofs/GroupResult.lean#L42)
- [`Calculator.GroupPrice.only_initial`](../Lean/Proofs/GroupBudget.lean#L32)
- [`Calculator.GroupPrice.pool`](../Lean/Proofs/GroupBudget.lean#L44)
- [`Calculator.GroupPrice.limit`](../Lean/Proofs/GroupBudget.lean#L56)
- [`Calculator.GroupPrice.simple`](../Lean/Proofs/GroupBudget.lean#L64)
- [`Calculator.GroupPrice.undercount`](../Lean/Proofs/GroupBudget.lean#L67)

## exactpool

**Signed subtotal before rounding**

- [`Calculator.Switching.exact_signed`](../Lean/Proofs/SwitchPool.lean#L20)
- [`Calculator.Switching.price21_cut`](../Lean/Proofs/SwitchPool.lean#L39)
- [`Calculator.Switching.pool_from_two`](../Lean/Proofs/SwitchPool.lean#L46)

## jointprice

**The cost and credit on the supply side**

- [`Calculator.ChenCharge.required`](../Lean/Proofs/ChenThreshold.lean#L21)
- [`Calculator.ChenCharge.accept`](../Lean/Proofs/ChenThreshold.lean#L39)
- [`Calculator.ChenCharge.recovery`](../Lean/Proofs/ChenThreshold.lean#L69)
- [`Calculator.ChenCharge.route`](../Lean/Proofs/ChenRoute.lean#L26)

## common

**Charging the extra six-factor region separately**

- [`Calculator.Switching.live_pool`](../Lean/Proofs/SwitchPool.lean#L54)
- [`Calculator.ChenCharge.li_saving`](../Lean/Proofs/ChenShared.lean#L19)
- [`Calculator.ChenCharge.li_score`](../Lean/Proofs/ChenShared.lean#L24)
- [`Calculator.ChenCharge.li_pool`](../Lean/Proofs/ChenShared.lean#L30)
- [`Calculator.ChenCharge.shared`](../Lean/Proofs/ChenShared.lean#L48)

## addedprices

**Both prices and both exclusions**

- [`Calculator.Switching.More.by_cover`](../Lean/Proofs/CancelPrice.lean#L26)
- [`Calculator.Switching.More.refund`](../Lean/Proofs/CancelPrice.lean#L49)
- [`Calculator.Switching.More.admission`](../Lean/Proofs/CancelPrice.lean#L56)
- [`Calculator.Switching.More.cap`](../Lean/Proofs/CancelPrice.lean#L65)
- [`Calculator.Switching.More.enough`](../Lean/Proofs/CancelPrice.lean#L71)
- [`Calculator.Switching.More.joint`](../Lean/Proofs/CancelResult.lean#L28)
- [`Calculator.Switching.More.with_strips`](../Lean/Proofs/CancelResult.lean#L32)
- [`Calculator.Switching.More.by_rows`](../Lean/Proofs/SingleConclusion.lean#L19)
- [`Calculator.Switching.More.lighter`](../Lean/Proofs/SingleConclusion.lean#L24)
- [`Calculator.Switching.More.all_three`](../Lean/Proofs/SingleConclusion.lean#L32)

## supply

**Removing the two excluded strips**

- [`Calculator.Switching.stronger_strips`](../Lean/Proofs/SwitchPool.lean#L58)
- [`Calculator.ChenCharge.li_strips`](../Lean/Proofs/ChenShared.lean#L34)
- [`Calculator.SharpRows.retained`](../Lean/Proofs/SharpRows.lean#L31)
- [`Calculator.SharpRows.tight`](../Lean/Proofs/SharpRows.lean#L45)

## paircolumn

**The coefficient bound for an ordered pair**

- [`Calculator.Switching.unique`](../Lean/Proofs/SwitchColumn.lean#L19)
- [`Calculator.Switching.ranked`](../Lean/Proofs/SwitchColumn.lean#L41)
- [`Calculator.Switching.unit_column`](../Lean/Proofs/SwitchColumn.lean#L49)

## shortprime

**Locating the first prime in the switching range**

- [`Calculator.Switching.locate_source`](../Lean/Proofs/SwitchOrders.lean#L36)
- [`Calculator.Switching.prepare`](../Lean/Proofs/SwitchOrders.lean#L53)
- [`Calculator.Switching.before_test`](../Lean/Proofs/SwitchOrders.lean#L65)

## packing

**Packing the modulus into three groups**

- [`Calculator.Switching.selected`](../Lean/Proofs/SwitchSplit.lean#L71)
- [`Calculator.Switching.attach`](../Lean/Proofs/SwitchSystem.lean#L27)
- [`Calculator.Switching.fixed_branch`](../Lean/Proofs/SwitchSystem.lean#L49)
- [`Calculator.Switching.delayed_branch`](../Lean/Proofs/SwitchSystem.lean#L61)
- [`Calculator.Switching.flexible`](../Lean/Proofs/SwitchFlex.lean#L21)
- [`Calculator.Switching.delayed`](../Lean/Proofs/SwitchFlex.lean#L67)

## residue

**Separating the expected term and the discrepancy**

- [`Calculator.Switching.separate`](../Lean/Proofs/SwitchKernel.lean#L51)
- [`Calculator.Switching.price`](../Lean/Proofs/SwitchKernel.lean#L102)
- [`Calculator.Switching.Testable.sizes`](../Lean/Proofs/SwitchKernel.lean#L71)
- [`Calculator.Switching.decomposition`](../Lean/Proofs/SwitchPointwise.lean#L41)

## ledger

**From a box budget to the combined bound**

- [`Calculator.Switching.majorant`](../Lean/Proofs/SwitchRough.lean#L64)
- [`Calculator.Switching.pointwise`](../Lean/Proofs/SwitchPointwise.lean#L81)
- [`Calculator.Switching.uniform`](../Lean/Proofs/SwitchBudget.lean#L60)
- [`Calculator.Switching.from_budget`](../Lean/Proofs/SwitchBudget.lean#L80)

## combined

**The joint conditional calculation for E20 and E21**

- [`Calculator.Switching.price20`](../Lean/Proofs/SwitchBoth.lean#L49)
- [`Calculator.Switching.price21`](../Lean/Proofs/SwitchBoth.lean#L51)
- [`Calculator.Switching.together`](../Lean/Proofs/SwitchBoth.lean#L57)
- [`Calculator.Switching.joint`](../Lean/Proofs/SwitchWindow.lean#L19)

## clipfees

**Least nonnegative charges**

- [`Calculator.Switching.clipped`](../Lean/Proofs/SwitchClipping.lean#L43)
- [`Calculator.Switching.smaller`](../Lean/Proofs/SwitchClipping.lean#L62)
- [`Calculator.Switching.original_majorant`](../Lean/Proofs/SwitchClipping.lean#L67)
- [`Calculator.Switching.clean_cover`](../Lean/Proofs/SwitchClipBound.lean#L20)
- [`Calculator.Switching.min_fee`](../Lean/Proofs/SwitchChen.lean#L48)
- [`Calculator.Switching.comparison`](../Lean/Proofs/SwitchChen.lean#L59)

## clipsamples

**Examples with strictly smaller total costs**

- [`Calculator.Switching.Example.strict`](../Lean/Proofs/SwitchStrict.lean#L55)
- [`Calculator.Switching.Example.strict21`](../Lean/Proofs/SwitchBothStrict.lean#L28)
- [`Calculator.Switching.Example.total20`](../Lean/Proofs/SwitchWitnesses.lean#L34)
- [`Calculator.Switching.Example.total21`](../Lean/Proofs/SwitchWitnesses.lean#L35)

## clipprices

**Two sufficient pairs of estimates**

- [`Calculator.Switching.input20`](../Lean/Proofs/SwitchNet.lean#L21)
- [`Calculator.Switching.count_from_two`](../Lean/Proofs/SwitchNet.lean#L30)
- [`Calculator.Switching.clipped_of_parts`](../Lean/Proofs/SwitchClipBound.lean#L71)
- [`Calculator.Switching.fee_bound`](../Lean/Proofs/SwitchPool.lean#L30)
- [`Calculator.Switching.live_pool`](../Lean/Proofs/SwitchPool.lean#L54)

## cliprange

**Common range for the least factor**

- [`Calculator.Switching.min_window`](../Lean/Proofs/SwitchRange.lean#L18)
- [`Calculator.Switching.third`](../Lean/Proofs/SwitchRange.lean#L50)
- [`Calculator.Switching.min_window21`](../Lean/Proofs/SwitchRange.lean#L62)
- [`Calculator.Switching.same_range`](../Lean/Proofs/SwitchPlan.lean#L36)
- [`Calculator.Switching.access`](../Lean/Proofs/SwitchPlan.lean#L43)

## clipplan

**Computed remainder and signed boxes**

- [`Calculator.Switching.FeePlan.least`](../Lean/Proofs/SwitchPlan.lean#L75)
- [`Calculator.Switching.FeePlan.spans`](../Lean/Proofs/SwitchPlan.lean#L65)
- [`Calculator.Switching.FeePlan.screened`](../Lean/Proofs/SwitchPlan.lean#L79)
- [`Calculator.Switching.FeePlan.fee_cover`](../Lean/Proofs/SwitchPlan.lean#L88)

## allscales

**Uniform error bound including small scales**

- [`Calculator.Switching.small_boxes`](../Lean/Proofs/SwitchFinite.lean#L65)
- [`Calculator.Switching.reserve_scale`](../Lean/Proofs/SwitchScale.lean#L17)
- [`Calculator.Switching.low_scale`](../Lean/Proofs/SwitchScale.lean#L28)
- [`Calculator.Switching.high_scale`](../Lean/Proofs/SwitchScale.lean#L44)
- [`Calculator.Switching.all_scales`](../Lean/Proofs/SwitchScale.lean#L62)
- [`Calculator.Switching.normalized`](../Lean/Proofs/SwitchGlobal.lean#L23)

## bothplans

**Two alternative hypotheses for the four coefficients**

- [`Calculator.Switching.FeePlan.all_prices`](../Lean/Proofs/SwitchSigned.lean#L26)
- [`Calculator.Switching.FeePlan.from_route`](../Lean/Proofs/SwitchSigned.lean#L48)
- [`Calculator.Switching.FeePlan.upper`](../Lean/Proofs/SwitchSigned.lean#L58)
- [`Calculator.Switching.FeePlan.lower`](../Lean/Proofs/SwitchSigned.lean#L63)
- [`Calculator.Switching.Revised.detail`](../Lean/Proofs/SwitchJoint.lean#L22)
- [`Calculator.Switching.Revised.using_fees`](../Lean/Proofs/SwitchJoint.lean#L31)

## exits

**First omitted branches and the two different cutoffs**

- [`Calculator.Branch.first`](../Lean/Proofs/BranchExit.lean#L45)
- [`Calculator.Branch.sandwich`](../Lean/Proofs/BranchExit.lean#L63)
- [`Calculator.Branch.split_off`](../Lean/Proofs/BranchRefund.lean#L24)
- [`Calculator.Branch.Tree.slack`](../Lean/Proofs/BranchRefund.lean#L62)
- [`Calculator.Branch.Tree.high`](../Lean/Proofs/BranchRefund.lean#L69)

## mask

**Coprime correction for a nonnegative expansion**

- [`Calculator.Branch.Mask.first_exits`](../Lean/Proofs/BranchMask.lean#L60)
- [`Calculator.Branch.Mask.later`](../Lean/Proofs/BranchMask.lean#L71)
- [`Calculator.Branch.Mask.ratio`](../Lean/Proofs/BranchRatio.lean#L13)
- [`Calculator.Branch.Tree.coprime`](../Lean/Proofs/BranchRatio.lean#L52)
- [`Calculator.Branch.count`](../Lean/Proofs/BranchLoss.lean#L34)
- [`Calculator.Branch.Tree.penalty`](../Lean/Proofs/BranchLoss.lean#L62)

## driftbranch

**Uniform control on both supports and the original counts**

- [`Calculator.Branch.dominate`](../Lean/Proofs/BranchRough.lean#L38)
- [`Calculator.Branch.few`](../Lean/Proofs/BranchRough.lean#L57)
- [`Calculator.Branch.lower_carrier`](../Lean/Proofs/BranchRough.lean#L66)
- [`Calculator.Branch.drift`](../Lean/Proofs/BranchDrift.lean#L24)
- [`Calculator.Branch.uniform`](../Lean/Proofs/BranchDrift.lean#L35)
- [`Calculator.Branch.Task.bound`](../Lean/Proofs/BranchLoad.lean#L38)
- [`Calculator.Branch.clipped_eq`](../Lean/Proofs/BranchLoad.lean#L57)
- [`Calculator.Branch.raw`](../Lean/Proofs/BranchSources.lean#L40)
- [`Calculator.Branch.charge_eq`](../Lean/Proofs/BranchSources.lean#L75)

## compiled

**From selections of primes to one modulus**

- [`Calculator.Branch.Tree.sub`](../Lean/Proofs/BranchCompile.lean#L48)
- [`Calculator.Branch.applied`](../Lean/Proofs/BranchCompile.lean#L68)
- [`Calculator.Branch.Tree.realize`](../Lean/Proofs/BranchDivisor.lean#L30)
- [`Calculator.Branch.residue_eq`](../Lean/Proofs/BranchDivisor.lean#L40)
- [`Calculator.Branch.mean_eq`](../Lean/Proofs/BranchDivisor.lean#L50)
- [`Calculator.Branch.point`](../Lean/Proofs/BranchDivisor.lean#L60)

## centred

**Transfer of the centred error to both final bounds**

- [`Calculator.Branch.bound_boxes`](../Lean/Proofs/BranchTransfer.lean#L21)
- [`Calculator.Branch.from_tree`](../Lean/Proofs/BranchTransfer.lean#L46)
- [`Calculator.Branch.triples`](../Lean/Proofs/BranchResults.lean#L39)
- [`Calculator.Branch.pairs`](../Lean/Proofs/BranchResults.lean#L45)
- [`Calculator.Branch.joint`](../Lean/Proofs/BranchResults.lean#L49)
- [`Calculator.Branch.Sieve.clean`](../Lean/Proofs/BranchProgram.lean#L37)
- [`Calculator.Branch.error_eq`](../Lean/Proofs/BranchProgram.lean#L59)
- [`Calculator.Branch.no_boundary`](../Lean/Proofs/BranchProgram.lean#L67)
- [`Calculator.Branch.both`](../Lean/Proofs/BranchJoint.lean#L40)

## screen

**A finite bound on accepted composites**

- [`ShiftTransfer.false_pairs`](../Lean/Proofs/ShiftTransfer.lean#L96)
- [`SingleBase.Pom.from_two_and_three`](../Lean/Proofs/PairSupply.lean#L51)
- [`ShiftTest.Facts.count23`](../Lean/Proofs/FactTwoBases.lean#L43)

## windowtest

**Strict cutoffs and the ten-interval test**

- [`Calculator.Switching.Revised.rates`](../Lean/Proofs/SwitchJoint.lean#L43)
- [`Calculator.Switching.Revised.room`](../Lean/Proofs/SwitchJoint.lean#L48)
- [`Calculator.Switching.Revised.joint`](../Lean/Proofs/SwitchJoint.lean#L52)
- [`Calculator.Switching.Revised.ticks`](../Lean/Proofs/SwitchJoint.lean#L58)
- [`Calculator.Switching.Revised.finite_ticks`](../Lean/Proofs/SwitchJoint.lean#L70)
- [`Calculator.Switching.Revised.ten`](../Lean/Proofs/SwitchJoint.lean#L82)
- [`Calculator.Switching.Revised.Switched.margin`](../Lean/Proofs/SwitchJoint.lean#L89)
- [`Calculator.Switching.Revised.Switched.reduced_joint`](../Lean/Proofs/SwitchJoint.lean#L93)
- [`Calculator.Switching.Revised.Switched.reduced_ticks`](../Lean/Proofs/SwitchJoint.lean#L99)
- [`Calculator.Switching.Revised.Switched.reduced_finite_ticks`](../Lean/Proofs/SwitchJoint.lean#L111)

## togetherwindow

**Effect of the grouped bound on the interval comparison**

- [`Calculator.GroupPrice.linked`](../Lean/Proofs/GroupWindow.lean#L52)
- [`Calculator.GroupPrice.margin`](../Lean/Proofs/GroupWindow.lean#L18)
- [`Calculator.GroupPrice.reduced_joint`](../Lean/Proofs/GroupWindow.lean#L22)
- [`Calculator.GroupPrice.reduced_ticks`](../Lean/Proofs/GroupWindow.lean#L28)
- [`Calculator.GroupPrice.reduced_finite_ticks`](../Lean/Proofs/GroupWindow.lean#L40)

## addedwindow

**Window after the second cancellation**

- [`Calculator.GroupPrice.Bonus.margin`](../Lean/Proofs/CancelWindow.lean#L22)
- [`Calculator.GroupPrice.Bonus.other`](../Lean/Proofs/CancelWindow.lean#L62)
- [`Calculator.GroupPrice.Bonus.reduced_joint`](../Lean/Proofs/CancelWindow.lean#L26)
- [`Calculator.GroupPrice.Bonus.reduced_ticks`](../Lean/Proofs/CancelWindow.lean#L32)
- [`Calculator.GroupPrice.Bonus.reduced_finite_ticks`](../Lean/Proofs/CancelWindow.lean#L44)
- [`Calculator.GroupPrice.Bonus.linked`](../Lean/Proofs/CancelWindow.lean#L56)
- [`Calculator.BenchSignals.inputs_live`](../Lean/Proofs/PaperPrices.lean#L15)
- [`Calculator.BenchSignals.displayed`](../Lean/Proofs/PaperPrices.lean#L19)
- [`Calculator.BenchSignals.carried`](../Lean/Proofs/PaperPrices.lean#L26)

## diagnostic

**The elementary rejection test at three**

- [`Calculator.three_rejected`](../Lean/Proofs/Export.lean#L254)
- [`Calculator.triple_floor`](../Lean/Proofs/Export.lean#L279)
- [`Calculator.triple_test`](../Lean/Proofs/Export.lean#L322)

## saturated

**The divisor estimate for a varying base**

- [`SingleBase.Pom.Saturate.half_price`](../Lean/Proofs/SaturatedMass.lean#L89)
- [`SingleBase.Pom.Saturate.new_full`](../Lean/Proofs/SaturatedProof.lean#L149)

## fermat

**The estimates for a fixed base and a growing range**

- [`SingleBase.Pom.Saturate.upper`](../Lean/Proofs/FermatColumns.lean#L30)
- [`SingleBase.Pom.Saturate.both`](../Lean/Proofs/FermatColumns.lean#L63)

## packed

**Errors in disjoint intervals**

- [`PrimeWindows.Gap.one_charge`](../Lean/Proofs/GapDisjoint.lean#L34)
- [`PrimeWindows.Gap.base_two_errors`](../Lean/Proofs/GapDisjoint.lean#L76)
- [`PrimeWindows.Gap.changed_packed`](../Lean/Proofs/GapPacked.lean#L42)
- [`PrimeWindows.Gap.weighted_packed`](../Lean/Proofs/GapPacked.lean#L64)
- [`SingleBase.PrimeTickets.errors64`](../Lean/Proofs/SixtyFour.lean#L96)

## brun

**The two finite endpoints**

- [`PrimeWindows.Brun.paid_book`](../Lean/Proofs/BrunConnect.lean#L83)
- [`PrimeWindows.Brun.interval_bound`](../Lean/Proofs/BrunLedger.lean#L21)
- [`PrimeWindows.Brun.width_comparison`](../Lean/Proofs/BrunWidth.lean#L21)

## decimal

**A finite sum cannot equal the proposed decimal**

- [`PrimeWindows.Brun.Impossible.no_decimal`](../Lean/Proofs/BrunDecimal.lean#L70)
- [`PrimeWindows.Brun.Impossible.positive_width`](../Lean/Proofs/BrunDecimal.lean#L81)

## increment

**The reciprocal sum over the last two decades**

- [`PrimeWindows.Brun.block_estimate`](../Lean/Proofs/BrunInputs.lean#L24)
- [`PrimeWindows.Brun.shifted`](../Lean/Proofs/BrunInputs.lean#L48)
- [`PrimeWindows.Brun.estimated_gains`](../Lean/Proofs/BrunInputs.lean#L74)

## directcredit

**The credit for overlap with the weighted series**

- [`PrimeWindows.Brun.Endpoint.all_credits`](../Lean/Proofs/DirectCredit.lean#L36)
- [`PrimeWindows.Brun.Endpoint.tighter`](../Lean/Proofs/DirectCredit.lean#L55)
- [`PrimeWindows.Brun.Endpoint.tighter_upper`](../Lean/Proofs/DirectCredit.lean#L71)
- [`PrimeWindows.Brun.Endpoint.saving`](../Lean/Proofs/DirectCredit.lean#L76)

## direct

**The counts-only upper estimate**

- [`Table19.endpointFull0`](../Lean/Proofs/DirectTotal.lean#L26)
- [`Table19.endpointFull1`](../Lean/Proofs/DirectTotal.lean#L136)
- [`PrimeWindows.Brun.Endpoint.upper_receipt`](../Lean/Proofs/DirectLedger.lean#L30)
- [`PrimeWindows.Brun.Endpoint.direct_bound`](../Lean/Proofs/DirectTarget.lean#L18)
- [`PrimeWindows.Brun.Endpoint.count_only`](../Lean/Proofs/DirectTarget.lean#L37)

## runninghigh

**Charging one-sided discrepancies**

- [`PrimeWindows.Brun.Running.upper_balance`](../Lean/Proofs/BrunFlowHigh.lean#L72)
- [`PrimeWindows.Brun.Running.from_counts`](../Lean/Proofs/BrunHighTarget.lean#L52)
- [`PrimeWindows.Brun.Running.upper_target`](../Lean/Proofs/BrunHighTarget.lean#L63)

## repair

**The cost of incorrect block counts**

- [`PrimeWindows.Brun.Repair.padded`](../Lean/Proofs/BrunPadding.lean#L19)
- [`PrimeWindows.Brun.Repair.corrected`](../Lean/Proofs/BrunPadding.lean#L39)
- [`PrimeWindows.Brun.Repair.supplement`](../Lean/Proofs/BrunPadPrice.lean#L39)
- [`PrimeWindows.Brun.Running.too_few`](../Lean/Proofs/BrunFlowEntries.lean#L38)
- [`PrimeWindows.Brun.Running.too_many`](../Lean/Proofs/BrunFlowEntries.lean#L19)

## runninglow

**Position and count discrepancies together**

- [`PrimeWindows.Brun.Running.telescope`](../Lean/Proofs/BrunFlowTelescopes.lean#L70)
- [`PrimeWindows.Brun.Running.invoice_low`](../Lean/Proofs/BrunFlowLow.lean#L66)
- [`PrimeWindows.Brun.Running.signed`](../Lean/Proofs/BrunTrade.lean#L43)
- [`PrimeWindows.Brun.Running.trade`](../Lean/Proofs/BrunTrade.lean#L57)
- [`PrimeWindows.Brun.Running.joint`](../Lean/Proofs/BrunJoint.lean#L37)
- [`PrimeWindows.Brun.Running.balanced`](../Lean/Proofs/BrunJoint.lean#L28)
- [`PrimeWindows.Brun.Running.compensated`](../Lean/Proofs/BrunJoint.lean#L43)

## rounding

**Compensated addition of the starting sum**

- [`PrimeWindows.Brun.Compensated.run_error`](../Lean/Proofs/BrunRound.lean#L83)
- [`PrimeWindows.Brun.Compensated.twin_operand`](../Lean/Proofs/BrunOperand.lean#L53)
- [`PrimeWindows.Brun.Compensated.stable`](../Lean/Proofs/BrunBuckets.lean#L33)
- [`PrimeWindows.Brun.Compensated.reading`](../Lean/Proofs/BrunBuckets.lean#L74)
- [`PrimeWindows.Brun.Sample.precise`](../Lean/Proofs/BrunRead.lean#L16)

## driftcuts

**The six exact integer thresholds for the tests**

- [`Calculator.BenchSignals.lower_display`](../Lean/Proofs/CertifiedSignals.lean#L18)
- [`Calculator.BenchSignals.upper_display`](../Lean/Proofs/CertifiedSignals.lean#L30)
- [`Calculator.BenchSignals.exact_display`](../Lean/Proofs/CertifiedSignals.lean#L39)
- [`Calculator.BenchSignals.lower_cuts`](../Lean/Proofs/SignalEdges.lean#L13)
- [`Calculator.BenchSignals.upper_cuts`](../Lean/Proofs/SignalEdges.lean#L33)

## rightsum

**Price at the right endpoint of a block**

- [`Table19.rightTotalFull0`](../Lean/Proofs/RightTotal.lean#L26)
- [`Table19.rightTotalFull1`](../Lean/Proofs/RightTotal.lean#L136)
- [`PrimeWindows.Brun.Running.Extra.passage`](../Lean/Proofs/RightFloor.lean#L48)
- [`PrimeWindows.Brun.Running.Extra.lower_balance`](../Lean/Proofs/RightCarry.lean#L43)
- [`PrimeWindows.Brun.Running.Extra.abs_bound`](../Lean/Proofs/RightCarry.lean#L55)
- [`PrimeWindows.Brun.Running.Extra.accurate`](../Lean/Proofs/RightCarry.lean#L64)
- [`PrimeWindows.Brun.Running.Extra.paired`](../Lean/Proofs/RightBound.lean#L23)
- [`PrimeWindows.Brun.Running.Extra.extra`](../Lean/Proofs/RightBound.lean#L38)
- [`PrimeWindows.Brun.Running.Extra.numeric`](../Lean/Proofs/RightBound.lean#L50)
- [`PrimeWindows.Brun.Running.Extra.improve_only`](../Lean/Proofs/RightJoint.lean#L44)
- [`PrimeWindows.Brun.Running.Extra.without_positions`](../Lean/Proofs/RightJoint.lean#L25)

## rightex

**How many additional twin pairs buy the original lower bound**

- [`PrimeWindows.Brun.Running.Extra.slope`](../Lean/Proofs/RightThreshold.lean#L26)
- [`PrimeWindows.Brun.Running.Extra.iff_cost`](../Lean/Proofs/RightThreshold.lean#L17)
- [`PrimeWindows.Brun.Running.Extra.exact_headroom`](../Lean/Proofs/RightThreshold.lean#L37)
- [`PrimeWindows.Brun.Running.Extra.common_margin`](../Lean/Proofs/RightJoint.lean#L34)

## rightobserved

**Twenty further blocks and the effect of count errors**

- [`PrimeWindows.Brun.Running.Extra.inclusive`](../Lean/Proofs/RightSegments.lean#L15)
- [`PrimeWindows.Brun.Running.Extra.credits`](../Lean/Proofs/RightSegments.lean#L34)
- [`PrimeWindows.Brun.Running.Extra.segment`](../Lean/Proofs/RightPrecision.lean#L19)
- [`PrimeWindows.Brun.Running.Extra.add_counts`](../Lean/Proofs/RightPrecision.lean#L30)
- [`PrimeWindows.Brun.Running.Extra.add_moments`](../Lean/Proofs/RightPrecision.lean#L38)
- [`PrimeWindows.Brun.Running.Extra.reserve_both`](../Lean/Proofs/RightPrecision.lean#L44)
- [`PrimeWindows.Brun.Running.Extra.run_length`](../Lean/Proofs/RightObserved.lean#L24)
- [`PrimeWindows.Brun.Running.Extra.run_sum`](../Lean/Proofs/RightObserved.lean#L25)
- [`PrimeWindows.Brun.Running.Extra.run_value`](../Lean/Proofs/RightObserved.lean#L26)
- [`PrimeWindows.Brun.Running.Extra.extra_bound`](../Lean/Proofs/RightObserved.lean#L28)
- [`PrimeWindows.Brun.Running.Extra.extended`](../Lean/Proofs/RightObserved.lean#L33)
- [`PrimeWindows.Brun.Running.Extra.moments`](../Lean/Proofs/RightObserved.lean#L41)
- [`PrimeWindows.Brun.Running.Extra.price_crossings`](../Lean/Proofs/RightObserved.lean#L48)
- [`PrimeWindows.Brun.Running.Extra.two_ends`](../Lean/Proofs/RightObserved.lean#L55)

## livetests

**Sensitivity of the two endpoints and grouped product calculation**

- [`Calculator.BenchSignals.individual`](../Lean/Proofs/MeasuredSignals.lean#L19)
- [`Calculator.BenchSignals.by_total`](../Lean/Proofs/MeasuredSignals.lean#L27)
- [`Calculator.BenchSignals.different_tail`](../Lean/Proofs/MeasuredSignals.lean#L36)
- [`Calculator.BenchSignals.with_totals`](../Lean/Proofs/MeasuredSignals.lean#L45)
- [`Calculator.BenchSignals.new_tail`](../Lean/Proofs/MeasuredSignals.lean#L55)
- [`Calculator.BenchSignals.grouped`](../Lean/Proofs/MeasuredSignals.lean#L59)
- [`Calculator.BenchSignals.concrete`](../Lean/Proofs/MeasuredSignals.lean#L62)

## primeproduct

**Normalization from the twin prime product**

- [`PrimeWindows.Brun.Pole.Gu.atom_min`](../Lean/Proofs/PrimeEuler.lean#L20)
- [`PrimeWindows.Brun.Pole.Gu.cap`](../Lean/Proofs/PrimeEuler.lean#L37)
- [`PrimeWindows.Brun.Pole.Gu.rising`](../Lean/Proofs/PrimeEuler.lean#L34)
- [`PrimeWindows.Brun.Pole.Gu.normal_limit`](../Lean/Proofs/PrimeEuler.lean#L66)
- [`PrimeWindows.Brun.Pole.Gu.reciprocal`](../Lean/Proofs/PrimeIdentity.lean#L18)
- [`PrimeWindows.Brun.Pole.Gu.small_wheel`](../Lean/Proofs/PrimeIdentity.lean#L29)
- [`PrimeWindows.Brun.Pole.Gu.product_limit`](../Lean/Proofs/PrimeIdentity.lean#L54)

## primeinteger

**Integer proof of the normalizing constant**

- [`PrimeWindows.Brun.Pole.Product.prime`](../Lean/Proofs/PrimeNorm.lean#L25)
- [`PrimeWindows.Brun.Pole.Product.block224`](../Lean/Proofs/PrimeNorm.lean#L712)
- [`PrimeWindows.Brun.Pole.Gu.advance_one`](../Lean/Proofs/PrimeCertified.lean#L17)
- [`PrimeWindows.Brun.Pole.Gu.walk`](../Lean/Proofs/PrimeCertified.lean#L35)
- [`PrimeWindows.Brun.Pole.Gu.forward`](../Lean/Proofs/PrimeCertified.lean#L45)
- [`PrimeWindows.Brun.Pole.Gu.ratio_limit`](../Lean/Proofs/PrimeCertified.lean#L58)
- [`PrimeWindows.Brun.Pole.Gu.twin_upper`](../Lean/Proofs/PrimeCertified.lean#L69)
- [`PrimeWindows.Brun.Pole.Gu.normalization`](../Lean/Proofs/PrimeCertified.lean#L66)

## wheelfactors

**Removing primes one at a time**

- [`PrimeWindows.Brun.Pole.Gu.Wheel.public_bound`](../Lean/Proofs/WheelWeights.lean#L48)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.end_value`](../Lean/Proofs/WheelWeights.lean#L79)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.at_z`](../Lean/Proofs/WheelLimit.lean#L43)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.erasure`](../Lean/Proofs/WheelShift.lean#L15)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.shifted`](../Lean/Proofs/WheelShift.lean#L35)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.advance`](../Lean/Proofs/WheelShift.lean#L60)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.next_res`](../Lean/Proofs/WheelBudget.lean#L31)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.split_charge`](../Lean/Proofs/WheelBudget.lean#L49)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.extend`](../Lean/Proofs/WheelUnion.lean#L15)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.push`](../Lean/Proofs/WheelUnion.lean#L35)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.all_primes`](../Lean/Proofs/WheelUnion.lean#L56)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.single`](../Lean/Proofs/WheelUnion.lean#L65)

## wheelmult

**Bounding the total multiplier at every cutoff**

- [`PrimeWindows.Brun.Pole.Product.part32`](../Lean/Proofs/WheelBill.lean#L118)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.mulUp`](../Lean/Proofs/WheelFinite.lean#L39)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.bill_cert`](../Lean/Proofs/WheelFinite.lean#L87)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.first_part`](../Lean/Proofs/WheelFinite.lean#L97)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.step_decay`](../Lean/Proofs/WheelAllCutoffs.lean#L15)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.decay`](../Lean/Proofs/WheelAllCutoffs.lean#L33)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.at_most`](../Lean/Proofs/WheelAllCutoffs.lean#L52)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.uniform_error`](../Lean/Proofs/WheelOutput.lean#L22)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.rate`](../Lean/Proofs/WheelOutput.lean#L37)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.scale_both`](../Lean/Proofs/WheelOutput.lean#L62)

## wheelodd

**Small and large arguments of the initial sum**

- [`PrimeWindows.Brun.Pole.Gu.Wheel.unitSum`](../Lean/Proofs/WheelLogSeries.lean#L38)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.remove_factor`](../Lean/Proofs/WheelLogSeries.lean#L51)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.corr_lb`](../Lean/Proofs/WheelOdd.lean#L17)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.corr_ub`](../Lean/Proofs/WheelOdd.lean#L35)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.odd_error`](../Lean/Proofs/WheelOdd.lean#L65)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.dev210`](../Lean/Proofs/WheelTiny.lean#L37)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.tiny`](../Lean/Proofs/WheelTiny.lean#L53)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.A_bounds`](../Lean/Proofs/WheelLarge.lean#L23)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.harmonic_est`](../Lean/Proofs/WheelLarge.lean#L49)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.far`](../Lean/Proofs/WheelLarge.lean#L66)

## wheelgrid

**Outward rounding and coverage of the 2000 intervals**

- [`PrimeWindows.Brun.Pole.Gu.Wheel.Grid.every`](../Lean/Proofs/WheelCells.lean#L189)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.Grid.fst_bound`](../Lean/Proofs/WheelFixed.lean#L23)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.Grid.mul_scale`](../Lean/Proofs/WheelFixed.lean#L30)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.Grid.div_scale`](../Lean/Proofs/WheelFixed.lean#L44)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.Grid.exp_bounds`](../Lean/Proofs/WheelGridExp.lean#L26)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.Grid.coords`](../Lean/Proofs/WheelGridExp.lean#L64)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.Grid.terminal`](../Lean/Proofs/WheelGridSum.lean#L68)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.Grid.enclose`](../Lean/Proofs/WheelGridSum.lean#L82)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.Grid.both_costs`](../Lean/Proofs/WheelGridSum.lean#L100)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.Grid.enclosure`](../Lean/Proofs/WheelGridWidth.lean#L23)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.Grid.constant_test`](../Lean/Proofs/WheelGridWidth.lean#L38)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.Grid.root_test`](../Lean/Proofs/WheelGridWidth.lean#L48)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.Grid.coverage`](../Lean/Proofs/WheelMiddle.lean#L17)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.Grid.middle`](../Lean/Proofs/WheelMiddle.lean#L37)

## wheelsum

**Summing the initial errors over integers coprime to 210**

- [`PrimeWindows.Brun.Pole.Gu.Wheel.slow`](../Lean/Proofs/WheelSlope.lean#L36)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.top`](../Lean/Proofs/WheelSlope.lean#L59)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.coupon`](../Lean/Proofs/WheelCap.lean#L51)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.periodic`](../Lean/Proofs/WheelSpacing.lean#L21)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.few`](../Lean/Proofs/WheelSpacing.lean#L29)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.place`](../Lean/Proofs/WheelSpacing.lean#L61)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.bill_step`](../Lean/Proofs/WheelPotential.lean#L26)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.later`](../Lean/Proofs/WheelPotential.lean#L41)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.initial_small`](../Lean/Proofs/WheelUniform.lean#L35)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.initial_large`](../Lean/Proofs/WheelUniform.lean#L45)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.uniform_start`](../Lean/Proofs/WheelUniform.lean#L68)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.weight_lower`](../Lean/Proofs/WheelUniform.lean#L84)
- [`PrimeWindows.Brun.Pole.Gu.Wheel.weight_upper`](../Lean/Proofs/WheelUniform.lean#L85)

## wheelbound

**Combining the two unconditional weight estimates with the remaining inputs**

- [`PrimeWindows.Brun.Pole.Gu.estimated`](../Lean/Proofs/BrunWithoutWeights.lean#L17)
- [`PrimeWindows.Brun.Pole.Gu.upper_no_moments`](../Lean/Proofs/BrunWithoutWeights.lean#L21)
- [`PrimeWindows.Brun.Pole.Gu.upper_on_drift`](../Lean/Proofs/BrunWithoutWeights.lean#L28)
- [`PrimeWindows.Brun.Pole.Gu.two_ends`](../Lean/Proofs/BrunWithoutWeights.lean#L33)
- [`PrimeWindows.Brun.Pole.Gu.clean_upper`](../Lean/Proofs/BrunWithoutWeights.lean#L40)

## component

**Principal integral and weighted square sums**

- [`PrimeWindows.Brun.Pole.principal`](../Lean/Proofs/PoleExplicit.lean#L23)
- [`PrimeWindows.Brun.Pole.principal_integral`](../Lean/Proofs/PoleExplicit.lean#L48)
- [`PrimeWindows.Brun.Pole.analytic`](../Lean/Proofs/PoleExplicit.lean#L81)
- [`PrimeWindows.Brun.Pole.Entry.local_bound`](../Lean/Proofs/PoleZeros.lean#L45)
- [`PrimeWindows.Brun.Pole.Entry.subtotal`](../Lean/Proofs/PoleZeros.lean#L60)
- [`PrimeWindows.Brun.Pole.Entry.total`](../Lean/Proofs/PoleZeros.lean#L69)
- [`PrimeWindows.Brun.Pole.zero_bound`](../Lean/Proofs/PoleZeros.lean#L83)
- [`PrimeWindows.Brun.Pole.Columns.partial`](../Lean/Proofs/PoleCover.lean#L32)
- [`PrimeWindows.Brun.Pole.Columns.pass`](../Lean/Proofs/PoleCover.lean#L67)
- [`PrimeWindows.Brun.Pole.series`](../Lean/Proofs/PoleCover.lean#L86)

## unramped

**Rational majorants for the two exponents**

- [`PrimeWindows.Brun.Pole.diff_qt`](../Lean/Proofs/PoleRule.lean#L25)
- [`PrimeWindows.Brun.Pole.Dominates.integral`](../Lean/Proofs/PoleLaplace.lean#L33)
- [`PrimeWindows.Brun.Pole.laplace`](../Lean/Proofs/PoleLaplace.lean#L64)
- [`PrimeWindows.Brun.Pole.compare`](../Lean/Proofs/PolePrice.lean#L58)
- [`PrimeWindows.Brun.Pole.uncut`](../Lean/Proofs/PolePrice.lean#L75)
- [`PrimeWindows.Brun.Pole.before_ramp`](../Lean/Proofs/PolePrice.lean#L79)

## rampprice

**Credit for the first part of the integral**

- [`PrimeWindows.Brun.Pole.lower`](../Lean/Proofs/PoleTangent.lean#L22)
- [`PrimeWindows.Brun.Pole.tangent`](../Lean/Proofs/PoleTangent.lean#L44)
- [`PrimeWindows.Brun.Pole.weighted`](../Lean/Proofs/PoleTangent.lean#L57)
- [`PrimeWindows.Brun.Pole.center`](../Lean/Proofs/PoleRamp.lean#L27)
- [`PrimeWindows.Brun.Pole.credit`](../Lean/Proofs/PoleRamp.lean#L45)
- [`PrimeWindows.Brun.Pole.tail_discounts`](../Lean/Proofs/PoleRamp.lean#L57)
- [`PrimeWindows.Brun.Pole.pole_bound`](../Lean/Proofs/PoleRamp.lean#L77)

## pricescaled

**Discounted integral and proof of both endpoints**

- [`PrimeWindows.Brun.Pole.Gu.rescale`](../Lean/Proofs/PrimeScale.lean#L16)
- [`PrimeWindows.Brun.Pole.Gu.tightened`](../Lean/Proofs/PrimeScale.lean#L39)
- [`PrimeWindows.Brun.Pole.Gu.sharp_tail`](../Lean/Proofs/PrimeTotals.lean#L19)
- [`PrimeWindows.Brun.Pole.Gu.liability`](../Lean/Proofs/PrimeTotals.lean#L28)
- [`PrimeWindows.Brun.Pole.Gu.floor_only`](../Lean/Proofs/PrimeTotals.lean#L36)
- [`PrimeWindows.Brun.Pole.Gu.both_inputs`](../Lean/Proofs/PrimeTotals.lean#L42)
- [`PrimeWindows.Brun.Pole.Gu.proof_tail`](../Lean/Proofs/PrimeCertified.lean#L73)
- [`PrimeWindows.Brun.Pole.Gu.with_product`](../Lean/Proofs/PrimeCertified.lean#L81)

## polejoint

**Revised error allowances for the combined bound**

- [`PrimeWindows.Brun.Pole.allowance`](../Lean/Proofs/PoleTarget.lean#L20)
- [`PrimeWindows.Brun.Pole.liable`](../Lean/Proofs/PoleTarget.lean#L26)
- [`PrimeWindows.Brun.Pole.both_prices`](../Lean/Proofs/PoleTarget.lean#L38)
- [`PrimeWindows.Brun.Pole.old_margin`](../Lean/Proofs/PoleTarget.lean#L49)
- [`PrimeWindows.Brun.Pole.joint_price`](../Lean/Proofs/PoleTarget.lean#L55)

## tensor

**Conductor weight, nonnegativity and summability**

- [`PrimeWindows.Brun.Pole.Gu.tensor`](../Lean/Proofs/ConductorSquare.lean#L36)
- [`PrimeWindows.Brun.Pole.Gu.selected`](../Lean/Proofs/ConductorLocal.lean#L44)
- [`PrimeWindows.Brun.Pole.Gu.wheel_twin`](../Lean/Proofs/ConductorLocal.lean#L69)
- [`PrimeWindows.Brun.Pole.Gu.expand`](../Lean/Proofs/ConductorAtoms.lean#L28)
- [`PrimeWindows.Brun.Pole.Gu.close`](../Lean/Proofs/ConductorAtoms.lean#L55)
- [`PrimeWindows.Brun.Pole.Gu.form_small`](../Lean/Proofs/ConductorUniform.lean#L51)
- [`PrimeWindows.Brun.Pole.Gu.price_log`](../Lean/Proofs/ConductorLog.lean#L36)
- [`PrimeWindows.Brun.Pole.Gu.sums`](../Lean/Proofs/ConductorSum.lean#L66)
- [`PrimeWindows.Brun.Pole.Gu.convergent`](../Lean/Proofs/ConductorPrice.lean#L22)

## payment

**Loss inside the square at a twin prime**

- [`PrimeWindows.Brun.Pole.Gu.geom`](../Lean/Proofs/ConductorDecay.lean#L22)
- [`PrimeWindows.Brun.Pole.Gu.rare`](../Lean/Proofs/ConductorDecay.lean#L49)
- [`PrimeWindows.Brun.Pole.Gu.total_tail`](../Lean/Proofs/ConductorDecay.lean#L60)
- [`PrimeWindows.Brun.Pole.Gu.transfer`](../Lean/Proofs/ConductorSeries.lean#L70)
- [`PrimeWindows.Brun.Pole.Gu.compare`](../Lean/Proofs/ConductorMass.lean#L46)
- [`PrimeWindows.Brun.Pole.Gu.square_limit`](../Lean/Proofs/ConductorMass.lean#L63)
- [`PrimeWindows.Brun.Pole.Gu.paid`](../Lean/Proofs/ConductorCover.lean#L17)
- [`PrimeWindows.Brun.Pole.Gu.cover_twins`](../Lean/Proofs/ConductorPass.lean#L37)
- [`PrimeWindows.Brun.Pole.Gu.from_sieve`](../Lean/Proofs/ConductorPass.lean#L53)

## scale

**Pointwise coverage of each member of a twin pair**

- [`PrimeWindows.Brun.Pole.eta_bounds`](../Lean/Proofs/PoleScale.lean#L25)
- [`PrimeWindows.Brun.Pole.half`](../Lean/Proofs/PoleScale.lean#L51)
- [`PrimeWindows.Brun.Pole.base_square`](../Lean/Proofs/PoleSquare.lean#L18)
- [`PrimeWindows.Brun.Pole.chord`](../Lean/Proofs/PoleSquare.lean#L29)
- [`PrimeWindows.Brun.Pole.unit_price`](../Lean/Proofs/PoleSquare.lean#L67)
- [`PrimeWindows.Brun.Pole.pays`](../Lean/Proofs/PoleSupport.lean#L24)
- [`PrimeWindows.Brun.Pole.cover`](../Lean/Proofs/PoleSupport.lean#L45)
- [`PrimeWindows.Brun.Pole.from_weights`](../Lean/Proofs/PoleSupport.lean#L53)

## bothG

**Bounds using the two scales of the same series**

- [`PrimeWindows.Brun.Pole.Gu.tail`](../Lean/Proofs/ConductorPrice.lean#L33)
- [`PrimeWindows.Brun.Pole.Gu.brun_price`](../Lean/Proofs/ConductorPrice.lean#L38)
- [`PrimeWindows.Brun.Pole.Gu.half_scale`](../Lean/Proofs/ConductorHalf.lean#L17)
- [`PrimeWindows.Brun.Pole.Gu.integ`](../Lean/Proofs/ConductorHalf.lean#L36)
- [`PrimeWindows.Brun.Pole.Gu.half_bound`](../Lean/Proofs/ConductorHalf.lean#L51)
- [`PrimeWindows.Brun.Pole.Gu.complex_sum`](../Lean/Proofs/ConductorZeros.lean#L25)
- [`PrimeWindows.Brun.Pole.Gu.explicit_price`](../Lean/Proofs/ConductorZeros.lean#L63)

## momentprice

**Combining the errors in three cumulative position sums**

- [`PrimeWindows.Brun.Running.combined_low`](../Lean/Proofs/BrunMomentPrice.lean#L26)
- [`PrimeWindows.Brun.Running.combined_high`](../Lean/Proofs/BrunMomentPrice.lean#L48)
- [`PrimeWindows.Brun.Running.budget_lower`](../Lean/Proofs/BrunDigitTargets.lean#L16)
- [`PrimeWindows.Brun.Running.budget_upper`](../Lean/Proofs/BrunDigitTargets.lean#L48)

## digitcosts

**Sufficient leading digits for each endpoint**

- [`PrimeWindows.Brun.Running.losses`](../Lean/Proofs/BrunDigits.lean#L45)
- [`PrimeWindows.Brun.Running.twelve`](../Lean/Proofs/BrunDigitCosts.lean#L16)
- [`PrimeWindows.Brun.Running.eleven`](../Lean/Proofs/BrunDigitCosts.lean#L19)
- [`PrimeWindows.Brun.Running.nine`](../Lean/Proofs/BrunDigitCosts.lean#L22)
- [`PrimeWindows.Brun.Running.mixed`](../Lean/Proofs/BrunDigitCosts.lean#L25)
- [`PrimeWindows.Brun.Running.usual`](../Lean/Proofs/BrunDigitTargets.lean#L25)
- [`PrimeWindows.Brun.Running.four_levels`](../Lean/Proofs/BrunDigitTargets.lean#L33)
- [`PrimeWindows.Brun.Running.nine_enough`](../Lean/Proofs/BrunDigitTargets.lean#L60)
- [`PrimeWindows.Brun.Running.low34`](../Lean/Proofs/BrunDigitOpt.lean#L32)
- [`PrimeWindows.Brun.Running.low30`](../Lean/Proofs/BrunDigitOpt.lean#L39)
- [`PrimeWindows.Brun.Running.high24`](../Lean/Proofs/BrunDigitOpt.lean#L47)
- [`PrimeWindows.Brun.Running.same_report`](../Lean/Proofs/BrunDigitOpt.lean#L53)

## digitmin

**Minimum total precision for independent intervals**

- [`PrimeWindows.Brun.Running.cheaper`](../Lean/Proofs/BrunDigitOrder.lean#L42)
- [`PrimeWindows.Brun.Running.need34`](../Lean/Proofs/BrunDigitLimits.lean#L15)
- [`PrimeWindows.Brun.Running.need30`](../Lean/Proofs/BrunDigitLimits.lean#L39)
- [`PrimeWindows.Brun.Running.need24`](../Lean/Proofs/BrunDigitLimits.lean#L71)
- [`PrimeWindows.Brun.Running.minima`](../Lean/Proofs/BrunDigitOpt.lean#L18)

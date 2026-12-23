# Proof coverage of the original 19 comparisons

The first six rows are the research priorities. E1 and E2 separate cited data from the Lean deductions using them. I did not repeat the prime enumeration. It makes no claim of priority. The first number in a data-dependent row is a target under the specified conditions. In particular, checking arithmetic on a table does not certify the census of primes in that table. A finite pattern alone does not imply a theorem on arbitrarily late prime gaps.

[Lean statements and axiom reports](statements.txt) · [Lean audit](../calculator/ClaimAudit.lean) · [Structured list](claims.json) · [Additional assumptions in the recursive calculation](../calculator/requirements.json)

| Row | Earlier target | What is checked | Scope and missing inputs |
|---|---|---|---|
| [E1](#e1) | 1.84180169704896 | Data | Two programs agree on 41,389,777,370 pairs in 20 extra blocks through 10^19 + 60×10^12. With those counts as lower bounds, the starting sum ≥ 1.834700669441 and the original counts give 1.84180170074071235 without positions. The earlier target allows weighted running overcounts of 1,845,876,176. Accuracy of the data remains external. |
| [E2](#e2) | 2.0760116452 | Data and series | Both weight estimates are proved for all scales. The starting sum ≤ 1.834700669442, the original counts, the explicit formula with the zero-location input and two square-sum bounds remain. Exact counts give 2.07599605616941. Adding the position sums and the tighter starting interval gives 2.07599605158322. The former target allows weighted undercounts of 7,794,515,295,843. |
| [E20](#e20) | 3.1858547324 | Transfer | With the original signed estimates and a grouped-product estimate the proved implication gives 3.185724292952299. Improved signed estimates give 3.185136280952299. Both need the prime sums. The grouped integral saving 0.00331179270298 is proved. A new sieve route proves pointwise coverage and that the coprimality correction is negligible, leaving progression estimates, a density and aggregate error budget. |
| [E21](#e21) | 1.2881656798 | Transfer | The direct calculation gives 1.288202979676815 using only prime neighbors for the triple estimate. With the further subtraction it gives 1.288597718360015. Both require the signed estimates, the single-divisor estimate, the price of the remaining products after the enlarged cancellation, and their respective triple estimates. The two integral bounds and finite nonduplication are proved. |
| [E10](#e10) | > c log x | Transfer | A positive mean surplus on arbitrarily late intervals suffices. One may optimize the auxiliary weights separately at every translate for a fixed first profile. A fixed positive fraction of eligible classes may choose independent secondary columns, masks and probes. No such uniform surplus has been established here for primes. |
| [E8](#e8) | 5555 | [3,509 proved in Lean](../calculator/recurrence/Certified.lean) | 3,509 sizes recur after arbitrarily long gaps. At 34 marks Lean checks the reduction to one inequality per pattern. The count of 5,596 uses the weighted estimate of Song and Yue, Lemma 3.1115. |
| [E7](#e7) | 181 for 34 | Proved | For 34 shifts, 181 suffices versus 187 by single deletions. For 38, 207 improves the cited 211. For 50, a weighted deletion with triples gives 291 instead of 295. |
| [E26](#e26) | base 2 | Proved | For log log log x ≥ 4096 the theorem gives the stronger bound with 25(log x)^2 in the denominator. |
| [E27](#e27) | bases through exp((log x/256)^2) | Proved | The proved range goes through exp((log x/20)^2) under the same size condition. |
| [E9](#e9) | 324a | [510a proved in Lean](../calculator/recurrence/SixGrid.lean) | For every positive integer a, one qualifying gap is a multiple of 6a and at most 510a. This is sharp for the 50-mark difference property. The bound 324a uses the 34-shift estimate in E8. The rate needs E10. |
| [E12](#e12) | 37-smooth, width 1320 | Cited progression | For arbitrary pairs use Song and Yue, Theorem 3.1116. For consecutive primes after arbitrarily long gaps use their Lemma 3.1115 as in E8. Checked all 561 differences of the pattern. The rate needs E10. The E16 inputs for one prescribed class sequence per pattern also suffice for the consecutive claim. |
| [E13](#e13) | 41-smooth, width 1080 | Cited progression | For arbitrary pairs use Song and Yue, Theorem 3.1116. For consecutive primes after arbitrarily long gaps use their Lemma 3.1115 as in E8. Checked all 561 differences of the pattern. The rate needs E10. The E16 inputs for one prescribed class sequence per pattern also suffice for the consecutive claim. |
| [E14](#e14) | 43-smooth, width 456 | Cited progression | For arbitrary pairs use Song and Yue, Theorem 3.1116. For consecutive primes after arbitrarily long gaps use their Lemma 3.1115 as in E8. Checked all 561 differences of the pattern. The rate needs E10. The E16 inputs for one prescribed class sequence per pattern also suffice for the consecutive claim. |
| [E15](#e15) | 47-smooth, width 336 | Cited progression | For arbitrary pairs use Song and Yue, Theorem 3.1116. For consecutive primes after arbitrarily long gaps use their Lemma 3.1115 as in E8. Checked all 561 differences of the pattern. The rate needs E10. The E16 inputs for one prescribed class sequence per pattern also suffice for the consecutive claim. |
| [E16](#e16) | 26.01456 ppm | Conditional score | The margin exceeds 26.01468994 ppm given the first-block estimate, the profile and loss bounds and the signed prime-hit bound. The product comparison now follows in Lean for bounded profiles on distinct tuples on 34 shifts with squarefree products at most x^(1/3) and coprime to the wheel. |
| [E17](#e17) | 26.05109 ppm | Conditional score | The revised margin exceeds 26.05122716 ppm under E16’s other inputs. Both mixed terms vanish by the new product proof. |
| [E18](#e18) | loss < 0.999968087 | Conditional score | E16 and the insertion bound on the score before losses give a loss fraction below 0.99996808629. |
| [E22](#e22) | 0.353001359 | Transfer | The direct E21 inputs and the exclusion bound at 3/4 give 0.353038660935258. The stronger E21 inputs give 0.353433399618458 with the same exclusion. |
| [E23](#e23) | 0.007616538 | Transfer | The direct E21 inputs and the exclusion bound at 3372/5000 give 0.007653837892488. The stronger E21 inputs give 0.008048576575688 with the same exclusion. |

## Propositions

An arrow in a Lean proposition can indicate an input. A theorem can use only the usual logical axioms and still require an unproved estimate. The input predicates are defined in the linked code.

### E1

Two programs agree on 41,389,777,370 pairs in 20 extra blocks through 10^19 + 60×10^12. With those counts as lower bounds, the starting sum ≥ 1.834700669441 and the original counts give 1.84180170074071235 without positions. The earlier target allows weighted running overcounts of 1,845,876,176. Accuracy of the data remains external.

```lean
PrimeWindows.Brun.lower19 : PrimeWindows.Brun.Prefix17 →
  PrimeWindows.Brun.Moments →
    PrimeWindows.Brun.Census (PrimeWindows.Brun.expand Table19.dFull0) →
      PrimeWindows.Brun.Census (PrimeWindows.Brun.expand Table19.dFull1) →
        184180169704896 / 10 ^ 14 < PrimeWindows.Brun.brun

@PrimeWindows.Brun.increment : ∀ {xs ys : List PrimeWindows.Brun.Row},
  PrimeWindows.Brun.Covers (10 ^ 17) (10 ^ 18) xs →
    PrimeWindows.Brun.Covers (10 ^ 18) (10 ^ 19) ys →
      PrimeWindows.Brun.moment xs = PrimeWindows.Brun.first.mass →
        PrimeWindows.Brun.moment ys = PrimeWindows.Brun.second.mass →
          PrimeWindows.Brun.Paid PrimeWindows.Brun.first xs →
            PrimeWindows.Brun.Paid PrimeWindows.Brun.second ys →
              71010272869044313303331e-25 + 321062292067807212167e-30 ≤
                PrimeWindows.Brun.partialSum (10 ^ 19) - PrimeWindows.Brun.partialSum (10 ^ 17)

@PrimeWindows.Brun.Impossible.no_decimal : ∀ {b : ℕ}, 5 ≤ b → ∀ (k j : ℕ), PrimeWindows.Brun.partialSum b ≠ ↑k / 10 ^ j

PrimeWindows.Brun.Impossible.positive_width : PrimeWindows.Brun.partialSum (10 ^ 19) ∉
  Set.Icc PrimeWindows.Brun.left19 PrimeWindows.Brun.left19

PrimeWindows.Brun.shifted : PrimeWindows.Brun.Positions →
  PrimeWindows.Brun.Census (PrimeWindows.Brun.expand Table19.dFull0) →
    PrimeWindows.Brun.Census (PrimeWindows.Brun.expand Table19.dFull1) →
      PrimeWindows.Brun.partialSum (10 ^ 17) + 7101027607966723398140312167e-30 ≤ PrimeWindows.Brun.brun ∧
        PrimeWindows.Brun.brun ≤
          PrimeWindows.Brun.partialSum (10 ^ 17) + PrimeWindows.Brun.common + 6858298990889135581357196149e-30

PrimeWindows.Brun.estimated_gains : ∀ (t r : ℝ),
  t + 7101027607966723398140312167e-30 - (t + 71010272869044313303331e-25) = 321062292067807212167e-30 ∧
    PrimeWindows.Brun.gu r - PrimeWindows.Brun.fine r = 29881239926453955572803851e-30

PrimeWindows.Brun.control : PrimeWindows.Brun.Positions →
  PrimeWindows.Brun.Census (PrimeWindows.Brun.expand Table19.dFull0) →
    PrimeWindows.Brun.Census (PrimeWindows.Brun.expand Table19.dFull1) → PrimeWindows.Brun.controlled

PrimeWindows.Brun.lower_one_side : PrimeWindows.Brun.controlled →
  PrimeWindows.Brun.prefixLo → PrimeWindows.Brun.lowerTarget

@PrimeWindows.Brun.Compensated.run_error : ∀ {w : List ℝ} {s c : ℝ},
  PrimeWindows.Brun.Compensated.Run w s c → w.length ≤ 10 ^ 16 → (∀ x ∈ w, 0 ≤ x) → |s - w.sum| ≤ 12 / 10 ^ 15 * w.sum

@PrimeWindows.Brun.Compensated.twin_operand : ∀ {a b r s x : ℝ},
  0 < a →
    0 < b →
      PrimeWindows.Brun.Compensated.Reciprocal a r →
        PrimeWindows.Brun.Compensated.Reciprocal b s →
          PrimeWindows.Brun.Compensated.R (r + s) x →
            PrimeWindows.Brun.Compensated.Close (1 / 10 ^ 15) (1 / a + 1 / b) x

@PrimeWindows.Brun.Compensated.stable : ∀ {k : ℕ} {xs : List ℝ} {y : ℝ},
  PrimeWindows.Brun.Compensated.Layer k xs y →
    k ≤ 8 → PrimeWindows.Brun.Compensated.Close (PrimeWindows.Brun.Compensated.allowance k) xs.sum y

PrimeWindows.Brun.Compensated.reading : PrimeWindows.Brun.Compensated.Reported →
  1.8347006694411 < PrimeWindows.Brun.partialSum (10 ^ 17) ∧ PrimeWindows.Brun.partialSum (10 ^ 17) < 1.8347006694417

PrimeWindows.Brun.Endpoint.prefix_bounds : PrimeWindows.Brun.Compensated.Reported → PrimeWindows.Brun.Prefix17

PrimeWindows.Brun.Endpoint.prefix_target : PrimeWindows.Brun.Compensated.Reported →
  PrimeWindows.Brun.Positions →
    PrimeWindows.Brun.Census (PrimeWindows.Brun.expand Table19.dFull0) →
      PrimeWindows.Brun.Census (PrimeWindows.Brun.expand Table19.dFull1) →
        1.84180169704906 < PrimeWindows.Brun.brun ∧
          (PrimeWindows.Brun.common ≤ 0.2344526767 → PrimeWindows.Brun.brun < 2.0760116452)

@PrimeWindows.Brun.Sample.payment : ∀ {u v a b l h : ℕ} {s : PrimeWindows.checks.Book},
  PrimeWindows.checks.Checked u v s a b l h →
    ∀ {f : PrimeWindows.Brun.Sample.Pick},
      PrimeWindows.Brun.Sample.Uses f (PrimeWindows.Brun.expand s) →
        0 < u →
          ↑l ≤
            ↑PrimeWindows.Brun.K *
              (↑u ^ 2 * (PrimeWindows.Brun.partialSum b - PrimeWindows.Brun.partialSum a) +
                ↑(PrimeWindows.Brun.Sample.sumOf f (PrimeWindows.Brun.expand s)))

PrimeWindows.Brun.Sample.accurate : PrimeWindows.Brun.Sample.Four →
  1.8347006694412 < PrimeWindows.Brun.partialSum (10 ^ 17) ∧ PrimeWindows.Brun.partialSum (10 ^ 17) < 1.8347006694416

@PrimeWindows.Brun.Sample.segment_bound : ∀ {s : PrimeWindows.checks.Book} {u v a b l h m : ℕ},
  PrimeWindows.checks.Checked u v s a b l h →
    0 < u →
      PrimeWindows.Brun.Sample.oneSided s m →
        ↑l ≤ ↑PrimeWindows.Brun.K * (↑u ^ 2 * (PrimeWindows.Brun.partialSum b - PrimeWindows.Brun.partialSum a) + ↑m)

@PrimeWindows.Brun.Sample.below : ∀ {s t : PrimeWindows.checks.Book},
  PrimeWindows.Brun.FirstVerified s →
    PrimeWindows.Brun.SecondVerified t →
      ∀ {r : ℝ} {a b : ℕ},
        r ≤ PrimeWindows.Brun.partialSum (10 ^ 17) →
          PrimeWindows.Brun.Sample.oneSided s a →
            PrimeWindows.Brun.Sample.oneSided t b →
              PrimeWindows.Brun.Sample.enough r a b → 1.84180169704896 < PrimeWindows.Brun.brun

PrimeWindows.Brun.Sample.ten_digits : PrimeWindows.Brun.Sample.Four →
  PrimeWindows.Brun.Sample.oneSided Table19.dFull0 (7790106476 * 10 ^ 23) →
    PrimeWindows.Brun.Sample.oneSided Table19.dFull1 (6982857338 * 10 ^ 25) → 1.84180169704896 < PrimeWindows.Brun.brun

PrimeWindows.Brun.Sample.twelve_digits : PrimeWindows.Brun.Prefix17 →
  PrimeWindows.Brun.Sample.oneSided Table19.dFull0 (779010647594 * 10 ^ 21) →
    PrimeWindows.Brun.Sample.oneSided Table19.dFull1 (698285733749 * 10 ^ 23) →
      1.84180169704896 < PrimeWindows.Brun.brun

PrimeWindows.Brun.Repair.room_first : PrimeWindows.Brun.Repair.Room Table19.dFull0

PrimeWindows.Brun.Repair.room_second : PrimeWindows.Brun.Repair.Room Table19.dFull1

@PrimeWindows.Brun.Repair.padded : ∀ {n m w a q : ℕ},
  m ≤ n →
    160 * n ≤ w →
      PrimeWindows.Brun.Repair.Balanced m a (a + w) (PrimeWindows.Brun.radial PrimeWindows.Brun.lanes m) q →
        PrimeWindows.Brun.Repair.Balanced n a (a + w) (PrimeWindows.Brun.radial PrimeWindows.Brun.lanes n)
          (q + (n - m) * PrimeWindows.Brun.Repair.fill a n)

@PrimeWindows.Brun.Repair.paid : ∀ {a t w n j : ℕ},
  100000 ≤ a →
    a ≤ j →
      j + w ≤ 10 * a →
        160 * n ≤ w →
          54 * a ≤ 10 * t →
            have q := { start := j, stop := j + w, count := n };
            ↑(PrimeWindows.Brun.Row.score PrimeWindows.Brun.lanes t q) ≤
              ↑PrimeWindows.Brun.K *
                (↑t ^ 2 * (PrimeWindows.Brun.partialSum q.stop - PrimeWindows.Brun.partialSum q.start) + ↑q.moment +
                  ↑(PrimeWindows.Brun.Repair.surplus q) * (↑t ^ 2 * PrimeWindows.Brun.Repair.fee a))

PrimeWindows.Brun.Repair.cost : PrimeWindows.Brun.Repair.upperMoments →
  7101027607966723398140312167e-30 ≤
    PrimeWindows.Brun.partialSum (10 ^ 19) - PrimeWindows.Brun.partialSum (10 ^ 17) +
      2.069 / 10 ^ 18 * ↑(PrimeWindows.Brun.Repair.over Table19.dFull0 Table19.dFull1)

PrimeWindows.Brun.Repair.ordinary : PrimeWindows.Brun.Repair.upperMoments →
  1.834700669441 ≤ PrimeWindows.Brun.partialSum (10 ^ 17) →
    PrimeWindows.Brun.Repair.over Table19.dFull0 Table19.dFull1 ≤ 3249 → 1.84180169704896 < PrimeWindows.Brun.brun

PrimeWindows.Brun.Repair.four : PrimeWindows.Brun.Repair.upperMoments →
  PrimeWindows.Brun.Sample.Four →
    PrimeWindows.Brun.Repair.over Table19.dFull0 Table19.dFull1 ≤ 101248 → 1.84180169704896 < PrimeWindows.Brun.brun

@PrimeWindows.Brun.Running.telescope : ∀ {f : ℕ → ℝ} {d : ℝ} {a b t u l h : ℕ} {s : PrimeWindows.checks.Book},
  PrimeWindows.checks.Checked t u s a b l h →
    0 < t →
      PrimeWindows.Brun.Running.Tracks f d (PrimeWindows.Brun.expand s) →
        PrimeWindows.Brun.Repair.Room s →
          ↑l + PrimeWindows.Brun.Running.deposit t d f b ≤
            PrimeWindows.Brun.Running.value t b - PrimeWindows.Brun.Running.value t a +
              PrimeWindows.Brun.Running.deposit t d f a

@PrimeWindows.Brun.Running.trade : ∀ {d e i j : ℝ},
  PrimeWindows.Brun.Repair.upperMoments →
    PrimeWindows.Brun.Running.Budget (10 ^ 17) Table19.dFull0 d i →
      PrimeWindows.Brun.Running.Budget (10 ^ 18) Table19.dFull1 e j →
        (1.834700669441 ≤ PrimeWindows.Brun.partialSum (10 ^ 17) →
            PrimeWindows.Brun.Running.price d e i j ≤ 6723.398 → 1.84180169704896 < PrimeWindows.Brun.brun) ∧
          (PrimeWindows.Brun.Sample.Four →
            PrimeWindows.Brun.Running.price d e i j ≤ 209483.398 → 1.84180169704896 < PrimeWindows.Brun.brun)

@PrimeWindows.Brun.Running.tariffs : ∀ {d e : ℝ},
  (10 * d + e ≤ 88801 → PrimeWindows.Brun.Running.price d e d e ≤ 209483.398) ∧
    (10 * d + e ≤ 142215 → PrimeWindows.Brun.Running.price d e 0 0 ≤ 209483.398)

@PrimeWindows.Brun.Running.combine : ∀ {d e i j : ℝ},
  PrimeWindows.Brun.Repair.upperMoments →
    PrimeWindows.Brun.Prefix17 →
      PrimeWindows.Brun.smoothHi →
        PrimeWindows.Brun.Running.Budget (10 ^ 17) Table19.dFull0 d i →
          PrimeWindows.Brun.Running.Budget (10 ^ 18) Table19.dFull1 e j →
            PrimeWindows.Brun.Running.price d e i j ≤ 6723.398 → PrimeWindows.Brun.Running.Both

@PrimeWindows.Brun.Running.joint : ∀ {d e : ℝ},
  PrimeWindows.Brun.Repair.upperMoments →
    PrimeWindows.Brun.Prefix17 →
      PrimeWindows.Brun.smoothHi →
        PrimeWindows.Brun.Running.Margin (10 ^ 17) Table19.dFull0 d →
          PrimeWindows.Brun.Running.Margin (10 ^ 18) Table19.dFull1 e →
            0 ≤ d → 0 ≤ e → 10 * d + e ≤ 2850 → PrimeWindows.Brun.Running.Both

@PrimeWindows.Brun.Running.balanced : ∀ {d e : ℝ},
  PrimeWindows.Brun.Repair.upperMoments →
    PrimeWindows.Brun.Prefix17 →
      PrimeWindows.Brun.smoothHi →
        PrimeWindows.Brun.Running.EndOK (10 ^ 17) Table19.dFull0 d →
          PrimeWindows.Brun.Running.EndOK (10 ^ 18) Table19.dFull1 e →
            0 ≤ d → 0 ≤ e → 10 * d + e ≤ 4564 → PrimeWindows.Brun.Running.Both

@PrimeWindows.Brun.Running.compensated : ∀ {d e i j : ℝ},
  PrimeWindows.Brun.Repair.upperMoments →
    PrimeWindows.Brun.Sample.Four →
      PrimeWindows.Brun.smoothHi →
        PrimeWindows.Brun.Running.Budget (10 ^ 17) Table19.dFull0 d i →
          PrimeWindows.Brun.Running.Budget (10 ^ 18) Table19.dFull1 e j →
            PrimeWindows.Brun.Running.price d e i j ≤ 209483.398 → PrimeWindows.Brun.Running.Both

@Calculator.BenchSignals.lower_display : ∀ {s d e i j : ℝ},
  PrimeWindows.Brun.Repair.upperMoments →
    s ≤ PrimeWindows.Brun.partialSum (10 ^ 17) →
      PrimeWindows.Brun.Running.Budget (10 ^ 17) Table19.dFull0 d i →
        PrimeWindows.Brun.Running.Budget (10 ^ 18) Table19.dFull1 e j →
          Calculator.BenchSignals.lowerDrift s
              (Calculator.BenchSignals.chargeDrift (Calculator.BenchSignals.drift d e)
                (Calculator.BenchSignals.drift i j)) ≤
            PrimeWindows.Brun.brun

Calculator.BenchSignals.lower_cuts : ∀ (n : ℕ),
  (1.84180169704896 < Calculator.BenchSignals.lowerDrift 1.834700669441 (Calculator.BenchSignals.chargeDrift ↑n ↑n) ↔
      n ≤ 2850) ∧
    (1.84180169704896 < Calculator.BenchSignals.lowerDrift 1.834700669441 (Calculator.BenchSignals.chargeDrift (↑n) 0) ↔
        n ≤ 4564) ∧
      (1.84180169704896 <
            Calculator.BenchSignals.lowerDrift 1.83470066944120276 (Calculator.BenchSignals.chargeDrift ↑n ↑n) ↔
          n ≤ 88801) ∧
        (1.84180169704896 <
            Calculator.BenchSignals.lowerDrift 1.83470066944120276 (Calculator.BenchSignals.chargeDrift (↑n) 0) ↔
          n ≤ 142215)

@PrimeWindows.Brun.Running.usual : ∀ {d e : ℝ},
  PrimeWindows.Brun.Running.Budget (10 ^ 17) Table19.dFull0 d d →
    PrimeWindows.Brun.Running.Budget (10 ^ 18) Table19.dFull1 e e →
      1.834700669441 ≤ PrimeWindows.Brun.partialSum (10 ^ 17) →
        PrimeWindows.Brun.Running.Digits 12 12 12 → 10 * d + e ≤ 1147 → 1.84180169704896 < PrimeWindows.Brun.brun

@PrimeWindows.Brun.Running.four_levels : ∀ {d e : ℝ},
  PrimeWindows.Brun.Running.Budget (10 ^ 17) Table19.dFull0 d d →
    PrimeWindows.Brun.Running.Budget (10 ^ 18) Table19.dFull1 e e →
      PrimeWindows.Brun.Sample.Four →
        PrimeWindows.Brun.Running.Digits 11 11 11 → 10 * d + e ≤ 71183 → 1.84180169704896 < PrimeWindows.Brun.brun

@PrimeWindows.Brun.Running.low34 : ∀ {d e : ℝ},
  PrimeWindows.Brun.Running.Budget (10 ^ 17) Table19.dFull0 d d →
    PrimeWindows.Brun.Running.Budget (10 ^ 18) Table19.dFull1 e e →
      1.834700669441 ≤ PrimeWindows.Brun.partialSum (10 ^ 17) →
        PrimeWindows.Brun.Running.Digits 10 12 12 → 10 * d + e ≤ 274 → 1.84180169704896 < PrimeWindows.Brun.brun

@PrimeWindows.Brun.Running.low30 : ∀ {d e : ℝ},
  PrimeWindows.Brun.Running.Budget (10 ^ 17) Table19.dFull0 d d →
    PrimeWindows.Brun.Running.Budget (10 ^ 18) Table19.dFull1 e e →
      PrimeWindows.Brun.Sample.Four →
        PrimeWindows.Brun.Running.Digits 9 11 10 → 10 * d + e ≤ 10811 → 1.84180169704896 < PrimeWindows.Brun.brun

@PrimeWindows.Brun.Running.losses : ∀ {i j k : ℕ},
  PrimeWindows.Brun.Running.Digits i j k →
    PrimeWindows.Brun.Running.lowCost ≤ PrimeWindows.Brun.Running.lowerPenalty i j k ∧
      PrimeWindows.Brun.Running.highCost ≤ PrimeWindows.Brun.Running.upperPenalty i j k

PrimeWindows.Brun.Running.minima : IsLeast
    {n | ∃ i j k, i + j + k = n ∧ PrimeWindows.Brun.Running.lowerPenalty i j k < 6723.398140312167} 34 ∧
  IsLeast {n | ∃ i j k, i + j + k = n ∧ PrimeWindows.Brun.Running.lowerPenalty i j k < 209483.398140312167} 30 ∧
    IsLeast {n | ∃ i j k, i + j + k = n ∧ PrimeWindows.Brun.Running.upperPenalty i j k < 7251703.101726405791} 24

PrimeWindows.Brun.Running.same_report : PrimeWindows.Brun.Prefix17 →
  PrimeWindows.Brun.smoothHi →
    PrimeWindows.Brun.Census (PrimeWindows.Brun.expand Table19.dFull0) →
      PrimeWindows.Brun.Census (PrimeWindows.Brun.expand Table19.dFull1) →
        PrimeWindows.Brun.Running.Digits 10 12 12 →
          1.84180169704896 < PrimeWindows.Brun.brun ∧ PrimeWindows.Brun.brun < 2.07601163765

@PrimeWindows.Brun.Running.Extra.passage : ∀ {a b n : ℕ} {f : ℕ → ℝ} {d : ℝ},
  0 < a →
    a ≤ b →
      PrimeWindows.Brun.Running.Step f { start := a, stop := b, count := n } →
        0 ≤ d + f a →
          ↑(2 * 10 ^ 30 * n / b) ≤
            PrimeWindows.Brun.Running.Extra.balance d f b - PrimeWindows.Brun.Running.Extra.balance d f a

@PrimeWindows.Brun.Running.Extra.lower_balance : ∀ {d : ℝ} {u v a b l h : ℕ} {s : PrimeWindows.checks.Book},
  PrimeWindows.checks.Checked u v s a b l h →
    PrimeWindows.Brun.Running.Extra.Over a s d →
      ↑(PrimeWindows.checks.rightPrice s) ≤
        ↑PrimeWindows.Brun.K *
          (PrimeWindows.Brun.partialSum b - PrimeWindows.Brun.partialSum a +
            d * PrimeWindows.Brun.Running.Extra.price a)

@PrimeWindows.Brun.Running.Extra.paired : ∀ {d e : ℝ} {s t : PrimeWindows.checks.Book},
  PrimeWindows.Brun.FirstVerified s →
    PrimeWindows.Brun.SecondVerified t →
      PrimeWindows.checks.rightPrice s = 3747754111101069318182838153 →
        PrimeWindows.checks.rightPrice t = 3353268910681884672624816261 →
          PrimeWindows.Brun.Running.Extra.Over (10 ^ 17) s d →
            PrimeWindows.Brun.Running.Extra.Over (10 ^ 18) t e →
              PrimeWindows.Brun.partialSum (10 ^ 17) + PrimeWindows.Brun.Running.Extra.coarse -
                  PrimeWindows.Brun.Running.Extra.totalCost d e ≤
                PrimeWindows.Brun.partialSum (10 ^ 19)

@PrimeWindows.Brun.Running.Extra.extra : ∀ {n : ℕ},
  n ≤ PrimeWindows.Brun.Running.Extra.nPairs →
    PrimeWindows.Brun.partialSum (10 ^ 19) + PrimeWindows.Brun.Running.Extra.earned n ≤ PrimeWindows.Brun.brun

PrimeWindows.Brun.Running.Extra.slope : ∀ (D : ℝ),
  PrimeWindows.Brun.Running.Extra.cost D = 22931022815.35734200370036758 + 10.00006 * D

PrimeWindows.Brun.Running.Extra.exact_headroom : ∀ (n : ℕ),
  PrimeWindows.Brun.Running.Extra.target < PrimeWindows.Brun.Running.Extra.offer n 1485526895 ↔ 37786380897 ≤ n

@PrimeWindows.Brun.Running.Extra.from_reports : ∀ {d e : ℝ},
  PrimeWindows.Brun.Running.Extra.Over (10 ^ 17) Table19.dFull0 d →
    PrimeWindows.Brun.Running.Extra.Over (10 ^ 18) Table19.dFull1 e → PrimeWindows.Brun.Running.Extra.interval d e

PrimeWindows.Brun.Running.Extra.without_positions : PrimeWindows.Brun.Census (PrimeWindows.Brun.expand Table19.dFull0) →
  PrimeWindows.Brun.Census (PrimeWindows.Brun.expand Table19.dFull1) →
    1.834700669441 ≤ PrimeWindows.Brun.partialSum (10 ^ 17) →
      (22931022816 ≤ PrimeWindows.Brun.Running.Extra.nPairs → 1.84180169704896 < PrimeWindows.Brun.brun) ∧
        (37686311347 ≤ PrimeWindows.Brun.Running.Extra.nPairs → 1.84180170 < PrimeWindows.Brun.brun)

@PrimeWindows.Brun.Running.Extra.common_margin : ∀ {d e : ℝ},
  PrimeWindows.Brun.Running.Margin (10 ^ 17) Table19.dFull0 d →
    PrimeWindows.Brun.Running.Margin (10 ^ 18) Table19.dFull1 e →
      0 ≤ d →
        0 ≤ e →
          PrimeWindows.Brun.Prefix17 →
            PrimeWindows.Brun.smoothHi →
              (10 * d + e ≤ 1485526895 →
                  37786380897 ≤ PrimeWindows.Brun.Running.Extra.nPairs →
                    1.84180169704896 < PrimeWindows.Brun.brun ∧ PrimeWindows.Brun.brun < 2.0760116452) ∧
                (10 * d + e ≤ 526895 →
                  22936291797 ≤ PrimeWindows.Brun.Running.Extra.nPairs →
                    1.84180169704896 < PrimeWindows.Brun.brun ∧ PrimeWindows.Brun.brun < 2.07601164223)

@PrimeWindows.Brun.Running.Extra.improve_only : ∀ {d e : ℝ},
  PrimeWindows.Brun.Running.Extra.Over (10 ^ 17) Table19.dFull0 d →
    PrimeWindows.Brun.Running.Extra.Over (10 ^ 18) Table19.dFull1 e →
      ∀ n ≤ PrimeWindows.Brun.Running.Extra.nPairs,
        PrimeWindows.Brun.partialSum (10 ^ 17) + PrimeWindows.Brun.Running.Extra.coarse +
              PrimeWindows.Brun.Running.Extra.earned n -
            2 * (10 * d + e) / 10 ^ 18 ≤
          PrimeWindows.Brun.brun

@PrimeWindows.Brun.Pole.joint_price : ∀ {d e : ℝ} (w : PrimeWindows.Brun.Pole.Columns),
  w.Covers →
    ∀ {b : ℝ},
      PrimeWindows.Brun.Pole.minB ≤ b →
        ∀ (spec : (k : ℕ) → PrimeWindows.Brun.Pole.Spectral b (w.total k)),
          PrimeWindows.Brun.Prefix17 →
            PrimeWindows.Brun.Running.Margin (10 ^ 17) Table19.dFull0 d →
              PrimeWindows.Brun.Running.Margin (10 ^ 18) Table19.dFull1 e →
                0 ≤ d →
                  0 ≤ e →
                    10 * d + e ≤ 1485526895 →
                      37786380897 ≤ PrimeWindows.Brun.Running.Extra.nPairs →
                        1.84180169704896 < PrimeWindows.Brun.brun ∧ PrimeWindows.Brun.brun < 2.075996117

@PrimeWindows.Brun.Running.Extra.inclusive : ∀ {x a b : ℕ},
  4 < a → a % 6 = 4 → PrimeWindows.Brun.TwinsAt x → (x ∈ PrimeWindows.Brun.centers a b ↔ a ≤ x - 1 ∧ x + 1 ≤ b)

@PrimeWindows.Brun.Running.Extra.joined_count : ∀ {a b c : ℕ},
  a ≤ b →
    b ≤ c →
      (PrimeWindows.Brun.centers a b).card + (PrimeWindows.Brun.centers b c).card = (PrimeWindows.Brun.centers a c).card

@PrimeWindows.Brun.Running.Extra.credits : ∀ {w a : ℕ} {ns : List ℕ},
  PrimeWindows.Brun.Running.Extra.floors w a ns →
    0 < a →
      ns.sum ≤ (PrimeWindows.Brun.centers a (a + w * ns.length)).card ∧
        ↑(PrimeWindows.checks.lowerRows w a ns) ≤
          ↑PrimeWindows.Brun.K * (PrimeWindows.Brun.partialSum (a + w * ns.length) - PrimeWindows.Brun.partialSum a)

@PrimeWindows.Brun.Running.Extra.segment : ∀ {ns : List ℕ},
  PrimeWindows.Brun.Running.Extra.recorded ns →
    ns.length = 20 →
      ns.sum ≤ PrimeWindows.Brun.Running.Extra.nPairs ∧
        PrimeWindows.Brun.partialSum (10 ^ 19) + ↑(PrimeWindows.Brun.Running.Extra.exactTotal ns) / 10 ^ 30 ≤
          PrimeWindows.Brun.partialSum PrimeWindows.Brun.Running.Extra.stop

@PrimeWindows.Brun.Running.Extra.add_counts : ∀ {ns : List ℕ},
  PrimeWindows.Brun.Running.Extra.recorded ns →
    ns.length = 20 →
      1.834700669441 ≤ PrimeWindows.Brun.partialSum (10 ^ 17) →
        ∀ {d e : ℝ},
          PrimeWindows.Brun.Running.Extra.Over (10 ^ 17) Table19.dFull0 d →
            PrimeWindows.Brun.Running.Extra.Over (10 ^ 18) Table19.dFull1 e →
              1.834700669441 + PrimeWindows.Brun.Running.Extra.coarse +
                    ↑(PrimeWindows.Brun.Running.Extra.exactTotal ns) / 10 ^ 30 -
                  2 * (10 * d + e) / 10 ^ 18 ≤
                PrimeWindows.Brun.partialSum PrimeWindows.Brun.Running.Extra.stop

@PrimeWindows.Brun.Running.Extra.add_moments : ∀ {ns : List ℕ},
  PrimeWindows.Brun.Running.Extra.recorded ns →
    ns.length = 20 →
      1.834700669441 ≤ PrimeWindows.Brun.partialSum (10 ^ 17) →
        PrimeWindows.Brun.Positions →
          PrimeWindows.Brun.Census (PrimeWindows.Brun.expand Table19.dFull0) →
            PrimeWindows.Brun.Census (PrimeWindows.Brun.expand Table19.dFull1) →
              1.841801697048966723398140312167 + ↑(PrimeWindows.Brun.Running.Extra.exactTotal ns) / 10 ^ 30 ≤
                PrimeWindows.Brun.partialSum PrimeWindows.Brun.Running.Extra.stop

@PrimeWindows.Brun.Running.Extra.reserve_both : ∀ {ns : List ℕ},
  PrimeWindows.Brun.Running.Extra.recorded ns →
    ns.length = 20 →
      PrimeWindows.Brun.Prefix17 →
        ∀ {d e : ℝ},
          0 ≤ d →
            0 ≤ e →
              PrimeWindows.Brun.Running.Margin (10 ^ 17) Table19.dFull0 d →
                PrimeWindows.Brun.Running.Margin (10 ^ 18) Table19.dFull1 e →
                  PrimeWindows.Brun.common ≤ 0.23443714806741 →
                    1.834700669441 + PrimeWindows.Brun.Running.Extra.coarse +
                            ↑(PrimeWindows.Brun.Running.Extra.exactTotal ns) / 10 ^ 30 -
                          2 * (10 * d + e) / 10 ^ 18 ≤
                        PrimeWindows.Brun.brun ∧
                      PrimeWindows.Brun.brun ≤ 2.075996113596356209851500326200 + 2 * (10 * d + e) / 999999999999999990

PrimeWindows.Brun.Running.Extra.run_length : PrimeWindows.Brun.Running.Extra.survey.length = 20

PrimeWindows.Brun.Running.Extra.run_sum : PrimeWindows.Brun.Running.Extra.survey.sum = 41389777370

PrimeWindows.Brun.Running.Extra.run_value : PrimeWindows.Brun.Running.Extra.exactTotal
    PrimeWindows.Brun.Running.Extra.survey =
  8277929398455539665796

PrimeWindows.Brun.Running.Extra.extra_bound : PrimeWindows.Brun.Running.Extra.recorded
    PrimeWindows.Brun.Running.Extra.survey →
  41389777370 ≤ PrimeWindows.Brun.Running.Extra.nPairs

@PrimeWindows.Brun.Running.Extra.extended : ∀ {d e : ℝ},
  PrimeWindows.Brun.Running.Extra.recorded PrimeWindows.Brun.Running.Extra.survey →
    1.834700669441 ≤ PrimeWindows.Brun.partialSum (10 ^ 17) →
      PrimeWindows.Brun.Running.Extra.Over (10 ^ 17) Table19.dFull0 d →
        PrimeWindows.Brun.Running.Extra.Over (10 ^ 18) Table19.dFull1 e →
          1.841801700740712352446347320210 - 2 * (10 * d + e) / 10 ^ 18 ≤
            PrimeWindows.Brun.partialSum PrimeWindows.Brun.Running.Extra.stop

PrimeWindows.Brun.Running.Extra.moments : PrimeWindows.Brun.Running.Extra.recorded
    PrimeWindows.Brun.Running.Extra.survey →
  1.834700669441 ≤ PrimeWindows.Brun.partialSum (10 ^ 17) →
    PrimeWindows.Brun.Positions →
      PrimeWindows.Brun.Census (PrimeWindows.Brun.expand Table19.dFull0) →
        PrimeWindows.Brun.Census (PrimeWindows.Brun.expand Table19.dFull1) →
          1.841801705326896121853679977963 ≤ PrimeWindows.Brun.partialSum PrimeWindows.Brun.Running.Extra.stop

@PrimeWindows.Brun.Running.Extra.price_crossings : ∀ {d e : ℝ},
  PrimeWindows.Brun.Running.Extra.recorded PrimeWindows.Brun.Running.Extra.survey →
    1.834700669441 ≤ PrimeWindows.Brun.partialSum (10 ^ 17) →
      PrimeWindows.Brun.Running.Extra.Over (10 ^ 17) Table19.dFull0 d →
        PrimeWindows.Brun.Running.Extra.Over (10 ^ 18) Table19.dFull1 e →
          (10 * d + e ≤ 1845876176 → 1.84180169704896 < PrimeWindows.Brun.brun) ∧
            (10 * d + e ≤ 370356176 → 1.84180170 < PrimeWindows.Brun.brun)

@PrimeWindows.Brun.Running.Extra.two_ends : ∀ {d e : ℝ},
  PrimeWindows.Brun.Running.Extra.recorded PrimeWindows.Brun.Running.Extra.survey →
    PrimeWindows.Brun.Prefix17 →
      0 ≤ d →
        0 ≤ e →
          PrimeWindows.Brun.Running.Margin (10 ^ 17) Table19.dFull0 d →
            PrimeWindows.Brun.Running.Margin (10 ^ 18) Table19.dFull1 e →
              PrimeWindows.Brun.common ≤ 0.23443714806741 →
                (10 * d + e ≤ 1845876176 →
                    1.84180169704896 < PrimeWindows.Brun.brun ∧ PrimeWindows.Brun.brun < 2.075996117289) ∧
                  (10 * d + e ≤ 370356176 →
                    1.84180170 < PrimeWindows.Brun.brun ∧ PrimeWindows.Brun.brun < 2.075996114338)

PrimeWindows.Brun.Pole.Gu.both_inputs : PrimeWindows.Brun.Prefix17 →
  PrimeWindows.Brun.Census (PrimeWindows.Brun.expand Table19.dFull0) →
    PrimeWindows.Brun.Census (PrimeWindows.Brun.expand Table19.dFull1) →
      PrimeWindows.Brun.Running.Extra.recorded PrimeWindows.Brun.Running.Extra.survey →
        PrimeWindows.Brun.common ≤ 0.234437090640462104 →
          (1.84180170074071235 < PrimeWindows.Brun.brun ∧ PrimeWindows.Brun.brun < 2.07599605616941) ∧
            (PrimeWindows.Brun.Positions →
              1.84180170532689612 < PrimeWindows.Brun.brun ∧ PrimeWindows.Brun.brun < 2.07599605158322)
```

### E2

Both weight estimates are proved for all scales. The starting sum ≤ 1.834700669442, the original counts, the explicit formula with the zero-location input and two square-sum bounds remain. Exact counts give 2.07599605616941. Adding the position sums and the tighter starting interval gives 2.07599605158322. The former target allows weighted undercounts of 7,794,515,295,843.

```lean
PrimeWindows.Brun.refined_upper : PrimeWindows.Brun.Prefix17 →
  PrimeWindows.Brun.Moments →
    PrimeWindows.Brun.Census (PrimeWindows.Brun.expand Table19.dFull0) →
      PrimeWindows.Brun.Census (PrimeWindows.Brun.expand Table19.dFull1) →
        PrimeWindows.Brun.TailInput → PrimeWindows.Brun.brun < 20760116452 / 10 ^ 10

PrimeWindows.Brun.exact_cut : ∀ (r : ℝ), PrimeWindows.Brun.fine r < 2.0760116452 ↔ r < 0.234452676767110864418642803851

PrimeWindows.Brun.uniform : PrimeWindows.Brun.Prefix17 →
  PrimeWindows.Brun.Moments →
    PrimeWindows.Brun.Census (PrimeWindows.Brun.expand Table19.dFull0) →
      PrimeWindows.Brun.Census (PrimeWindows.Brun.expand Table19.dFull1) →
        PrimeWindows.Brun.brun ≤ PrimeWindows.Brun.fine PrimeWindows.Brun.common ∧
          PrimeWindows.Brun.brun + 29881239926453955572803851e-30 ≤ PrimeWindows.Brun.gu PrimeWindows.Brun.common

PrimeWindows.Brun.credit_only : 1841801728583884083884851725930 / 10 ^ 30 -
    ↑(PrimeWindows.checks.reprice Table19.dFull1) / 10 ^ 30 =
  1.841558968432889135581357196149

PrimeWindows.Brun.add_terms : PrimeWindows.Brun.prefixHi → PrimeWindows.Brun.smoothHi → PrimeWindows.Brun.jointHi

PrimeWindows.Brun.upper_joint : PrimeWindows.Brun.controlled → PrimeWindows.Brun.jointHi → PrimeWindows.Brun.upperTarget

PrimeWindows.Brun.estimated_gains : ∀ (t r : ℝ),
  t + 7101027607966723398140312167e-30 - (t + 71010272869044313303331e-25) = 321062292067807212167e-30 ∧
    PrimeWindows.Brun.gu r - PrimeWindows.Brun.fine r = 29881239926453955572803851e-30

@PrimeWindows.Brun.Compensated.run_error : ∀ {w : List ℝ} {s c : ℝ},
  PrimeWindows.Brun.Compensated.Run w s c → w.length ≤ 10 ^ 16 → (∀ x ∈ w, 0 ≤ x) → |s - w.sum| ≤ 12 / 10 ^ 15 * w.sum

@PrimeWindows.Brun.Compensated.twin_operand : ∀ {a b r s x : ℝ},
  0 < a →
    0 < b →
      PrimeWindows.Brun.Compensated.Reciprocal a r →
        PrimeWindows.Brun.Compensated.Reciprocal b s →
          PrimeWindows.Brun.Compensated.R (r + s) x →
            PrimeWindows.Brun.Compensated.Close (1 / 10 ^ 15) (1 / a + 1 / b) x

@PrimeWindows.Brun.Compensated.stable : ∀ {k : ℕ} {xs : List ℝ} {y : ℝ},
  PrimeWindows.Brun.Compensated.Layer k xs y →
    k ≤ 8 → PrimeWindows.Brun.Compensated.Close (PrimeWindows.Brun.Compensated.allowance k) xs.sum y

PrimeWindows.Brun.Compensated.reading : PrimeWindows.Brun.Compensated.Reported →
  1.8347006694411 < PrimeWindows.Brun.partialSum (10 ^ 17) ∧ PrimeWindows.Brun.partialSum (10 ^ 17) < 1.8347006694417

PrimeWindows.Brun.Endpoint.prefix_bounds : PrimeWindows.Brun.Compensated.Reported → PrimeWindows.Brun.Prefix17

PrimeWindows.Brun.Endpoint.prefix_target : PrimeWindows.Brun.Compensated.Reported →
  PrimeWindows.Brun.Positions →
    PrimeWindows.Brun.Census (PrimeWindows.Brun.expand Table19.dFull0) →
      PrimeWindows.Brun.Census (PrimeWindows.Brun.expand Table19.dFull1) →
        1.84180169704906 < PrimeWindows.Brun.brun ∧
          (PrimeWindows.Brun.common ≤ 0.2344526767 → PrimeWindows.Brun.brun < 2.0760116452)

@PrimeWindows.Brun.Endpoint.direct_estimate : ∀ {u v a b l h : ℕ} {s : PrimeWindows.checks.Book},
  PrimeWindows.checks.Checked u v s a b l h →
    10 ^ 17 ≤ a →
      b ≤ PrimeWindows.checks.Y →
        ↑PrimeWindows.Brun.K * (PrimeWindows.Brun.Endpoint.val b - PrimeWindows.Brun.Endpoint.val a) +
            ↑(PrimeWindows.checks.direct s).2 ≤
          ↑(PrimeWindows.checks.direct s).1 +
            ↑PrimeWindows.Brun.Endpoint.unit * ↑(PrimeWindows.Brun.Endpoint.missedIn (PrimeWindows.Brun.expand s))

PrimeWindows.Brun.Endpoint.direct_bound : PrimeWindows.Brun.brun ≤
  PrimeWindows.Brun.common + PrimeWindows.Brun.partialSum (10 ^ 17) +
    PrimeWindows.Brun.Endpoint.extraCap
      ↑(PrimeWindows.Brun.Endpoint.missedIn (PrimeWindows.Brun.expand Table19.dFull0) +
          PrimeWindows.Brun.Endpoint.missedIn (PrimeWindows.Brun.expand Table19.dFull1))

PrimeWindows.Brun.Endpoint.can_miss : PrimeWindows.Brun.Endpoint.extraCap 148552689 + 1.834700669442 + 0.2344526767 <
    2.0760116452 ∧
  2.0760116452 < PrimeWindows.Brun.Endpoint.extraCap 148552690 + 1.834700669442 + 0.2344526767

PrimeWindows.Brun.Endpoint.tolerant : PrimeWindows.Brun.Endpoint.highStart →
  PrimeWindows.Brun.smoothHi →
    PrimeWindows.Brun.Endpoint.missedIn (PrimeWindows.Brun.expand Table19.dFull0) +
          PrimeWindows.Brun.Endpoint.missedIn (PrimeWindows.Brun.expand Table19.dFull1) ≤
        148552689 →
      PrimeWindows.Brun.upperTarget

PrimeWindows.Brun.Endpoint.count_only : PrimeWindows.Brun.Endpoint.highStart →
  PrimeWindows.Brun.Census (PrimeWindows.Brun.expand Table19.dFull0) →
    PrimeWindows.Brun.Census (PrimeWindows.Brun.expand Table19.dFull1) →
      PrimeWindows.Brun.brun ≤ PrimeWindows.Brun.common + 1.841558965528946209851500326200 ∧
        (PrimeWindows.Brun.common ≤ 0.2344526767 → PrimeWindows.Brun.brun < 2.07601164223)

PrimeWindows.Brun.Endpoint.measured : PrimeWindows.Brun.Compensated.Reported →
  PrimeWindows.Brun.smoothHi →
    PrimeWindows.Brun.Endpoint.missedIn (PrimeWindows.Brun.expand Table19.dFull0) +
          PrimeWindows.Brun.Endpoint.missedIn (PrimeWindows.Brun.expand Table19.dFull1) ≤
        148552689 →
      PrimeWindows.Brun.upperTarget

@PrimeWindows.Brun.Endpoint.all_credits : ∀ {u v a b l h : ℕ} {s : PrimeWindows.checks.Book},
  PrimeWindows.checks.Checked u v s a b l h →
    PrimeWindows.Brun.Census (PrimeWindows.Brun.expand s) →
      b ≤ PrimeWindows.checks.Y →
        ↑(PrimeWindows.checks.direct s).2 ≤
          ↑PrimeWindows.Brun.K * (PrimeWindows.Brun.paidSum b - PrimeWindows.Brun.paidSum a)

PrimeWindows.Brun.Endpoint.saving : ∀ (t : ℝ),
  PrimeWindows.Brun.gu t - (t + 1.841558960942748296898273594209) = 29888730067292638656405791e-30 ∧
    PrimeWindows.Brun.fine t - (t + 1.841558960942748296898273594209) = 7490140838683083601940e-30

PrimeWindows.Brun.Endpoint.tighter : PrimeWindows.Brun.Prefix17 →
  PrimeWindows.Brun.Positions →
    PrimeWindows.Brun.Census (PrimeWindows.Brun.expand Table19.dFull0) →
      PrimeWindows.Brun.Census (PrimeWindows.Brun.expand Table19.dFull1) →
        PrimeWindows.Brun.brun ≤ PrimeWindows.Brun.common + 1.841558960942748296898273594209

PrimeWindows.Brun.Endpoint.tighter_upper : PrimeWindows.Brun.Prefix17 →
  PrimeWindows.Brun.Positions →
    PrimeWindows.Brun.Census (PrimeWindows.Brun.expand Table19.dFull0) →
      PrimeWindows.Brun.Census (PrimeWindows.Brun.expand Table19.dFull1) →
        PrimeWindows.Brun.smoothHi → PrimeWindows.Brun.brun < 2.07601163765

@PrimeWindows.Brun.Running.upper_balance : ∀ {d : ℝ} {f : ℕ → ℝ} {u v a b l h : ℕ} {s : PrimeWindows.checks.Book},
  PrimeWindows.checks.Checked u v s a b l h →
    b ≤ PrimeWindows.checks.Y →
      f a = 0 →
        0 ≤ d →
          PrimeWindows.Brun.Running.Ahead f d (PrimeWindows.Brun.expand s) →
            ↑PrimeWindows.Brun.K * (PrimeWindows.Brun.Endpoint.val b - PrimeWindows.Brun.Endpoint.val a) +
                ↑(PrimeWindows.checks.direct s).2 ≤
              ↑(PrimeWindows.checks.direct s).1 + d * (↑PrimeWindows.Brun.K * PrimeWindows.Brun.Endpoint.ceilingAt a)

@PrimeWindows.Brun.Running.from_counts : ∀ {d e : ℝ},
  PrimeWindows.Brun.Running.Under (10 ^ 17) Table19.dFull0 d →
    PrimeWindows.Brun.Running.Under (10 ^ 18) Table19.dFull1 e →
      PrimeWindows.Brun.brun ≤
        PrimeWindows.Brun.common + PrimeWindows.Brun.Running.billHigh (PrimeWindows.Brun.partialSum (10 ^ 17)) d e

@PrimeWindows.Brun.Running.upper_target : ∀ {d e : ℝ},
  PrimeWindows.Brun.Running.Under (10 ^ 17) Table19.dFull0 d →
    PrimeWindows.Brun.Running.Under (10 ^ 18) Table19.dFull1 e →
      PrimeWindows.Brun.Endpoint.highStart →
        PrimeWindows.Brun.smoothHi →
          (10 * d + e ≤ 1485526895 → PrimeWindows.Brun.brun < 2.0760116452) ∧
            (10 * d + e ≤ 526895 → PrimeWindows.Brun.brun < 2.07601164223)

@PrimeWindows.Brun.Running.combine : ∀ {d e i j : ℝ},
  PrimeWindows.Brun.Repair.upperMoments →
    PrimeWindows.Brun.Prefix17 →
      PrimeWindows.Brun.smoothHi →
        PrimeWindows.Brun.Running.Budget (10 ^ 17) Table19.dFull0 d i →
          PrimeWindows.Brun.Running.Budget (10 ^ 18) Table19.dFull1 e j →
            PrimeWindows.Brun.Running.price d e i j ≤ 6723.398 → PrimeWindows.Brun.Running.Both

@PrimeWindows.Brun.Running.joint : ∀ {d e : ℝ},
  PrimeWindows.Brun.Repair.upperMoments →
    PrimeWindows.Brun.Prefix17 →
      PrimeWindows.Brun.smoothHi →
        PrimeWindows.Brun.Running.Margin (10 ^ 17) Table19.dFull0 d →
          PrimeWindows.Brun.Running.Margin (10 ^ 18) Table19.dFull1 e →
            0 ≤ d → 0 ≤ e → 10 * d + e ≤ 2850 → PrimeWindows.Brun.Running.Both

@PrimeWindows.Brun.Running.balanced : ∀ {d e : ℝ},
  PrimeWindows.Brun.Repair.upperMoments →
    PrimeWindows.Brun.Prefix17 →
      PrimeWindows.Brun.smoothHi →
        PrimeWindows.Brun.Running.EndOK (10 ^ 17) Table19.dFull0 d →
          PrimeWindows.Brun.Running.EndOK (10 ^ 18) Table19.dFull1 e →
            0 ≤ d → 0 ≤ e → 10 * d + e ≤ 4564 → PrimeWindows.Brun.Running.Both

@PrimeWindows.Brun.Running.compensated : ∀ {d e i j : ℝ},
  PrimeWindows.Brun.Repair.upperMoments →
    PrimeWindows.Brun.Sample.Four →
      PrimeWindows.Brun.smoothHi →
        PrimeWindows.Brun.Running.Budget (10 ^ 17) Table19.dFull0 d i →
          PrimeWindows.Brun.Running.Budget (10 ^ 18) Table19.dFull1 e j →
            PrimeWindows.Brun.Running.price d e i j ≤ 209483.398 → PrimeWindows.Brun.Running.Both

@Calculator.BenchSignals.upper_display : ∀ {s t d e : ℝ},
  PrimeWindows.Brun.partialSum (10 ^ 17) ≤ s →
    PrimeWindows.Brun.common ≤ t →
      PrimeWindows.Brun.Running.Under (10 ^ 17) Table19.dFull0 d →
        PrimeWindows.Brun.Running.Under (10 ^ 18) Table19.dFull1 e →
          PrimeWindows.Brun.brun ≤ Calculator.BenchSignals.upperDrift s t d e

Calculator.BenchSignals.exact_display : PrimeWindows.Brun.Prefix17 →
  PrimeWindows.Brun.Positions →
    PrimeWindows.Brun.Census (PrimeWindows.Brun.expand Table19.dFull0) →
      PrimeWindows.Brun.Census (PrimeWindows.Brun.expand Table19.dFull1) →
        ∀ {t : ℝ},
          PrimeWindows.Brun.common ≤ t →
            PrimeWindows.Brun.brun ≤ Calculator.full PrimeWindows.Brun.right19 Calculator.BenchSignals.directDiscount t

Calculator.BenchSignals.upper_cuts : ∀ (a b : ℕ),
  (Calculator.BenchSignals.upperDrift 1.834700669442 0.2344526767 ↑a ↑b < 2.0760116452 ↔ 10 * a + b ≤ 1485526895) ∧
    (Calculator.BenchSignals.upperDrift 1.834700669442 0.2344526767 ↑a ↑b < 2.07601164223 ↔ 10 * a + b ≤ 526895)

PrimeWindows.Brun.Running.nine_enough : PrimeWindows.Brun.Endpoint.highStart →
  PrimeWindows.Brun.Census (PrimeWindows.Brun.expand Table19.dFull0) →
    PrimeWindows.Brun.Census (PrimeWindows.Brun.expand Table19.dFull1) →
      PrimeWindows.Brun.smoothHi → PrimeWindows.Brun.Running.Digits 9 9 9 → PrimeWindows.Brun.brun < 2.07601163765

PrimeWindows.Brun.Running.high24 : PrimeWindows.Brun.Endpoint.highStart →
  PrimeWindows.Brun.Census (PrimeWindows.Brun.expand Table19.dFull0) →
    PrimeWindows.Brun.Census (PrimeWindows.Brun.expand Table19.dFull1) →
      PrimeWindows.Brun.smoothHi → PrimeWindows.Brun.Running.Digits 7 8 9 → PrimeWindows.Brun.brun < 2.07601163765

@PrimeWindows.Brun.Running.losses : ∀ {i j k : ℕ},
  PrimeWindows.Brun.Running.Digits i j k →
    PrimeWindows.Brun.Running.lowCost ≤ PrimeWindows.Brun.Running.lowerPenalty i j k ∧
      PrimeWindows.Brun.Running.highCost ≤ PrimeWindows.Brun.Running.upperPenalty i j k

PrimeWindows.Brun.Running.minima : IsLeast
    {n | ∃ i j k, i + j + k = n ∧ PrimeWindows.Brun.Running.lowerPenalty i j k < 6723.398140312167} 34 ∧
  IsLeast {n | ∃ i j k, i + j + k = n ∧ PrimeWindows.Brun.Running.lowerPenalty i j k < 209483.398140312167} 30 ∧
    IsLeast {n | ∃ i j k, i + j + k = n ∧ PrimeWindows.Brun.Running.upperPenalty i j k < 7251703.101726405791} 24

PrimeWindows.Brun.Running.same_report : PrimeWindows.Brun.Prefix17 →
  PrimeWindows.Brun.smoothHi →
    PrimeWindows.Brun.Census (PrimeWindows.Brun.expand Table19.dFull0) →
      PrimeWindows.Brun.Census (PrimeWindows.Brun.expand Table19.dFull1) →
        PrimeWindows.Brun.Running.Digits 10 12 12 →
          1.84180169704896 < PrimeWindows.Brun.brun ∧ PrimeWindows.Brun.brun < 2.07601163765

@PrimeWindows.Brun.Pole.joint_price : ∀ {d e : ℝ} (w : PrimeWindows.Brun.Pole.Columns),
  w.Covers →
    ∀ {b : ℝ},
      PrimeWindows.Brun.Pole.minB ≤ b →
        ∀ (spec : (k : ℕ) → PrimeWindows.Brun.Pole.Spectral b (w.total k)),
          PrimeWindows.Brun.Prefix17 →
            PrimeWindows.Brun.Running.Margin (10 ^ 17) Table19.dFull0 d →
              PrimeWindows.Brun.Running.Margin (10 ^ 18) Table19.dFull1 e →
                0 ≤ d →
                  0 ≤ e →
                    10 * d + e ≤ 1485526895 →
                      37786380897 ≤ PrimeWindows.Brun.Running.Extra.nPairs →
                        1.84180169704896 < PrimeWindows.Brun.brun ∧ PrimeWindows.Brun.brun < 2.075996117

@PrimeWindows.Brun.Pole.laplace : ∀ {j : ℕ},
  0 < j →
    ∀ (p : PrimeWindows.Brun.Pole.Rule j) {a U : ℝ},
      0 < a →
        0 < U →
          PrimeWindows.Brun.Pole.Dominates (fun t => Real.exp (-t / a) * PrimeWindows.Brun.Pole.v U t ^ j)
            (PrimeWindows.Brun.Pole.majorant p a U)

@PrimeWindows.Brun.Pole.uncut : ∀ {L : ℝ},
  0 ≤ L → ∫ (t : ℝ) in 0..L, PrimeWindows.Brun.Pole.factor t ≤ -PrimeWindows.Brun.Pole.primitive 0

@PrimeWindows.Brun.Pole.tangent : ∀ {t : ℝ}, 0 ≤ t → PrimeWindows.Brun.Pole.line t ≤ PrimeWindows.Brun.Pole.factor t

PrimeWindows.Brun.Pole.center : ∀ (a b : ℝ),
  ∫ (t : ℝ) in 0..PrimeWindows.Brun.Pole.h,
      (1 - PrimeWindows.Brun.cubic (t / PrimeWindows.Brun.Pole.h)) * (a + b * (t - PrimeWindows.Brun.Pole.m)) =
    PrimeWindows.Brun.Pole.h / 2 * a

@PrimeWindows.Brun.Pole.pole_bound : ∀ {L : ℝ},
  PrimeWindows.Brun.Pole.h ≤ L →
    8 * PrimeWindows.Brun.Pole.C * ∫ (t : ℝ) in 0..L, PrimeWindows.Brun.Pole.discounted t < 0.2294533693877

@PrimeWindows.Brun.Pole.Entry.total : ∀ {ι : Type u_1} (t : ι → PrimeWindows.Brun.Pole.Entry) {a b : ℝ} {u : ℂ},
  HasSum (fun i => (t i).left) a → HasSum (fun i => (t i).right) b → HasSum (fun i => (t i).z) u → ‖u‖ ^ 2 ≤ a * b

@PrimeWindows.Brun.Pole.zero_bound : ∀ {ι : Type u_1} (t : ι → PrimeWindows.Brun.Pole.Entry) {a b : ℝ} {u : ℂ},
  HasSum (fun i => (t i).left) a →
    HasSum (fun i => (t i).right) b →
      HasSum (fun i => (t i).z) u →
        a ≤ PrimeWindows.Brun.Pole.capA →
          b ≤ PrimeWindows.Brun.Pole.capB → PrimeWindows.Brun.Pole.budget * ‖u‖ < 498377867971e-14

@PrimeWindows.Brun.Pole.principal_integral : ∀ {b L : ℝ} {G : ℝ → ℝ},
  PrimeWindows.Brun.Pole.minB ≤ b →
    PrimeWindows.Brun.Pole.h ≤ L →
      (∀ (t : ℝ), 0 ≤ t → G t ≤ PrimeWindows.Brun.Pole.halfCap b t) →
        IntervalIntegrable (PrimeWindows.Brun.Pole.polar b G) MeasureTheory.volume 0 L →
          ∫ (t : ℝ) in 0..L, PrimeWindows.Brun.Pole.polar b G t < 0.2294533693877

@PrimeWindows.Brun.Pole.analytic : ∀ {b T : ℝ},
  PrimeWindows.Brun.Pole.minB ≤ b → ∀ (w : PrimeWindows.Brun.Pole.Spectral b T), T ≤ 0.23443714806741

PrimeWindows.Brun.Pole.Columns.pass : ∀ (w : PrimeWindows.Brun.Pole.Columns),
  w.Covers → ∀ {M : ℝ}, (∀ (k : ℕ), w.total k ≤ M) → PrimeWindows.Brun.common ≤ M

PrimeWindows.Brun.Pole.series : ∀ (w : PrimeWindows.Brun.Pole.Columns),
  w.Covers →
    ∀ {b : ℝ},
      PrimeWindows.Brun.Pole.minB ≤ b →
        ∀ (spec : (k : ℕ) → PrimeWindows.Brun.Pole.Spectral b (w.total k)), PrimeWindows.Brun.common ≤ 0.23443714806741

@PrimeWindows.Brun.Pole.allowance : ∀ {d e u v k : ℝ},
  u ≤ 1.834700669442 →
    v ≤ 0.23443714806741 →
      0 ≤ e →
        k ≤ v + PrimeWindows.Brun.Running.billHigh u d e →
          k ≤ 2.075996113596356209851500326200 + 2 * (10 * d + e) / 999999999999999990

@PrimeWindows.Brun.Pole.liable : ∀ {d e : ℝ},
  PrimeWindows.Brun.Running.Under (10 ^ 17) Table19.dFull0 d →
    PrimeWindows.Brun.Running.Under (10 ^ 18) Table19.dFull1 e →
      PrimeWindows.Brun.Endpoint.highStart →
        PrimeWindows.Brun.common ≤ 0.23443714806741 →
          (10 * d + e ≤ 7765801821895 → PrimeWindows.Brun.brun < 2.0760116452) ∧
            (10 * d + e ≤ 1943201821895 → PrimeWindows.Brun.brun < 2.076) ∧
              (10 * d + e ≤ 201821895 → PrimeWindows.Brun.brun < 2.075996114) ∧
                (10 * d + e ≤ 1821895 → PrimeWindows.Brun.brun < 2.0759961136) ∧
                  (10 * d + e ≤ 1895 → PrimeWindows.Brun.brun < 2.07599611359636)

PrimeWindows.Brun.Pole.both_prices : ∀ (w : PrimeWindows.Brun.Pole.Columns),
  w.Covers →
    ∀ {b : ℝ},
      PrimeWindows.Brun.Pole.minB ≤ b →
        ∀ (spec : (k : ℕ) → PrimeWindows.Brun.Pole.Spectral b (w.total k)),
          PrimeWindows.Brun.Prefix17 →
            PrimeWindows.Brun.Census (PrimeWindows.Brun.expand Table19.dFull0) →
              PrimeWindows.Brun.Census (PrimeWindows.Brun.expand Table19.dFull1) →
                PrimeWindows.Brun.brun < 2.07599611359636 ∧
                  (PrimeWindows.Brun.Positions → PrimeWindows.Brun.brun < 2.07599610901016)

@PrimeWindows.Brun.Pole.old_margin : ∀ {d e : ℝ} (w : PrimeWindows.Brun.Pole.Columns),
  w.Covers →
    ∀ {b : ℝ},
      PrimeWindows.Brun.Pole.minB ≤ b →
        ∀ (spec : (k : ℕ) → PrimeWindows.Brun.Pole.Spectral b (w.total k)),
          PrimeWindows.Brun.Endpoint.highStart →
            PrimeWindows.Brun.Running.Under (10 ^ 17) Table19.dFull0 d →
              PrimeWindows.Brun.Running.Under (10 ^ 18) Table19.dFull1 e →
                10 * d + e ≤ 7765801821895 → PrimeWindows.Brun.brun < 2.0760116452

PrimeWindows.Brun.Pole.eta_bounds : 2.16805922 ≤ PrimeWindows.Brun.Pole.eta ∧
  PrimeWindows.Brun.Pole.s ≤
    PrimeWindows.Brun.Pole.U - PrimeWindows.Brun.Pole.V + 4 * Real.log 2 - PrimeWindows.Brun.Pole.eta

@PrimeWindows.Brun.Pole.half : ∀ {t b z : ℝ},
  0 < b →
    z / b ≤
        (PrimeWindows.Brun.Pole.V + t + PrimeWindows.Brun.Pole.eta - 4 * Real.log 2 +
            PrimeWindows.Brun.Pole.r * Real.exp (-t / 8)) /
          4 →
      z ≤ PrimeWindows.Brun.Pole.halfCap b t

@PrimeWindows.Brun.Pole.base_square : ∀ {t : ℝ},
  0 ≤ t →
    (PrimeWindows.Brun.Pole.U + t) ^ 3 ≤
      (PrimeWindows.Brun.Pole.V + t) * (PrimeWindows.Brun.Pole.V + t + PrimeWindows.Brun.Pole.lowEta) ^ 2

@PrimeWindows.Brun.Pole.chord : ∀ {y : ℝ},
  0 ≤ y → y ≤ 1 → 1 ≤ (1 + PrimeWindows.Brun.Pole.eps * y) * (1 - PrimeWindows.Brun.Pole.k * y) ^ 2

@PrimeWindows.Brun.Pole.unit_price : ∀ {t b G S : ℝ},
  0 ≤ t →
    0 < b →
      (PrimeWindows.Brun.Pole.V + t + PrimeWindows.Brun.Pole.eta) / 4 -
            PrimeWindows.Brun.Pole.edge * Real.exp (-t / 8) ≤
          G / b →
        (G - PrimeWindows.Brun.Pole.leak * b * Real.exp (-t / 8)) ^ 2 ≤ S → 1 ≤ PrimeWindows.Brun.Pole.scale b t * S

@PrimeWindows.Brun.Pole.pays : ∀ {b : ℝ} {f : ℕ → ℕ → ℝ} {p : ℕ},
  0 < b →
    PrimeWindows.Brun.Pole.Supports b f p →
      ∃ y, Filter.Tendsto (fun k => f k p) Filter.atTop (nhds y) ∧ PrimeWindows.Brun.paidAt p ≤ y

@PrimeWindows.Brun.Pole.cover : ∀ {b : ℝ} {w : PrimeWindows.Brun.Pole.Columns},
  PrimeWindows.Brun.Pole.minB ≤ b → PrimeWindows.Brun.Pole.RawCover b w → w.Covers

@PrimeWindows.Brun.Pole.from_weights : ∀ {b : ℝ},
  PrimeWindows.Brun.Pole.minB ≤ b →
    ∀ (w : PrimeWindows.Brun.Pole.Columns),
      PrimeWindows.Brun.Pole.RawCover b w →
        ∀ (spec : (k : ℕ) → PrimeWindows.Brun.Pole.Spectral b (w.total k)), PrimeWindows.Brun.common ≤ 0.23443714806741

PrimeWindows.Brun.Pole.Gu.tensor : ∀ (s t : Finset ℕ) (a : ℕ → ℝ) (u w : ℕ → ℕ → ℝ) (c : ℕ → ℝ),
  (∀ i ∈ s, 0 ≤ c i) → PrimeWindows.Brun.Pole.Gu.column s t a u ^ 2 ≤ PrimeWindows.Brun.Pole.Gu.form s t a u w c

PrimeWindows.Brun.Pole.Gu.selected : ∀ (p q d e : ℕ) {l : ℕ},
  2 < l →
    l ∣ d →
      l ∣ e →
        PrimeWindows.Brun.Pole.Gu.mainEntry p q l d * PrimeWindows.Brun.Pole.Gu.mainEntry p q l e +
            PrimeWindows.Brun.Pole.Gu.diag p l *
              (PrimeWindows.Brun.Pole.Gu.extraEntry l d * PrimeWindows.Brun.Pole.Gu.extraEntry l e) =
          (1 - (PrimeWindows.Brun.Pole.Gu.kappa l - 1) * PrimeWindows.Brun.Pole.Gu.ratio p q l) /
            PrimeWindows.Brun.Pole.Gu.kappa l

@PrimeWindows.Brun.Pole.Gu.wheel_twin : ∀ {p q : ℕ},
  Nat.Prime p → Nat.Prime q → 7 < p → 7 < q → PrimeWindows.Brun.Pole.Gu.wheel p q = 1

PrimeWindows.Brun.Pole.Gu.expand : ∀ (p q : ℕ) {d N : ℕ},
  0 < d →
    d < N →
      PrimeWindows.Brun.Pole.Gu.value (PrimeWindows.Brun.Pole.Gu.ratio p q) d =
        ∏ l ∈ PrimeWindows.Brun.Pole.Gu.blocks N, PrimeWindows.Brun.Pole.Gu.mainEntry p q l d

@PrimeWindows.Brun.Pole.Gu.close : ∀ {p q d : ℕ},
  Nat.Prime p →
    Nat.Prime q →
      d < p →
        d < q →
          PrimeWindows.Brun.Pole.Gu.value (PrimeWindows.Brun.Pole.Gu.ratio p q) d =
            PrimeWindows.Brun.Pole.Gu.value PrimeWindows.Brun.Pole.Gu.uniform d

PrimeWindows.Brun.Pole.Gu.geom : ∀ (v : ℝ),
  (1 - PrimeWindows.Brun.Pole.Gu.r0 v)⁻¹ ≤ 1 + 2 * PrimeWindows.Brun.Pole.Gu.z v

@PrimeWindows.Brun.Pole.Gu.rare : ∀ {d : ℕ} {v : ℝ},
  PrimeWindows.Brun.Pole.V ≤ v → Real.exp v ≤ ↑d + 2 → v + 40 ≤ ↑d / (2 * PrimeWindows.Brun.Pole.Gu.z v)

@PrimeWindows.Brun.Pole.Gu.total_tail : ∀ {b v : ℝ},
  PrimeWindows.Brun.Pole.minB ≤ b →
    PrimeWindows.Brun.Pole.V ≤ v →
      2 * Real.exp (-(v + 40)) * (1 - PrimeWindows.Brun.Pole.Gu.r0 v)⁻¹ ≤
        PrimeWindows.Brun.Pole.leak * b * Real.exp (-(v - PrimeWindows.Brun.Pole.V) / 8)

@PrimeWindows.Brun.Pole.Gu.transfer : ∀ {p q : ℕ} {b v : ℝ},
  Nat.Prime p →
    Nat.Prime q →
      p ≤ q + 2 →
        PrimeWindows.Brun.Pole.V ≤ v →
          Real.exp v = ↑p →
            PrimeWindows.Brun.Pole.minB ≤ b →
              PrimeWindows.Brun.Pole.Gu.G v PrimeWindows.Brun.Pole.Gu.uniform -
                  PrimeWindows.Brun.Pole.leak * b * Real.exp (-(v - PrimeWindows.Brun.Pole.V) / 8) ≤
                PrimeWindows.Brun.Pole.Gu.G v (PrimeWindows.Brun.Pole.Gu.ratio p q)

PrimeWindows.Brun.Pole.Gu.compare : ∀ (b : ℝ) (p q N : ℕ),
  PrimeWindows.Brun.Pole.Gu.sqr b p q N ≤ PrimeWindows.Brun.Pole.Gu.full b p q N

PrimeWindows.Brun.Pole.Gu.square_limit : ∀ (p q : ℕ),
  Filter.Tendsto
    (fun N =>
      PrimeWindows.Brun.Pole.Gu.column (PrimeWindows.Brun.Pole.Gu.blocks N) (Finset.range N)
          (PrimeWindows.Brun.Pole.Gu.base (Real.log ↑p)) (PrimeWindows.Brun.Pole.Gu.mainEntry p q) ^
        2)
    Filter.atTop (nhds (PrimeWindows.Brun.Pole.Gu.G (Real.log ↑p) (PrimeWindows.Brun.Pole.Gu.ratio p q) ^ 2))

@PrimeWindows.Brun.Pole.Gu.paid : ∀ {b : ℝ} {p q : ℕ},
  PrimeWindows.Brun.Pole.minB ≤ b →
    PrimeWindows.Brun.Pole.Gu.Lower b →
      Nat.Prime p →
        Nat.Prime q → p ≤ q + 2 → PrimeWindows.Brun.Pole.Supports b (fun N n => PrimeWindows.Brun.Pole.Gu.sqr b n q N) p

@PrimeWindows.Brun.Pole.Gu.cover_twins : ∀ {b : ℝ},
  PrimeWindows.Brun.Pole.minB ≤ b →
    PrimeWindows.Brun.Pole.Gu.Lower b →
      ∀ (s : ∀ (N : ℕ), Summable (PrimeWindows.Brun.Pole.Gu.sieve b N)),
        PrimeWindows.Brun.Pole.RawCover b (PrimeWindows.Brun.Pole.Gu.twinColumns s)

@PrimeWindows.Brun.Pole.Gu.from_sieve : ∀ {b : ℝ},
  PrimeWindows.Brun.Pole.minB ≤ b →
    PrimeWindows.Brun.Pole.Gu.Lower b →
      (∀ (N : ℕ), Summable (PrimeWindows.Brun.Pole.Gu.sieve b N)) →
        ∀ (spec : (N : ℕ) → PrimeWindows.Brun.Pole.Spectral b (∑' (p : ℕ), PrimeWindows.Brun.Pole.Gu.sieve b N p)),
          PrimeWindows.Brun.common ≤ 0.23443714806741

PrimeWindows.Brun.Pole.Gu.form_small : ∀ (N p q : ℕ),
  PrimeWindows.Brun.Pole.Gu.form (PrimeWindows.Brun.Pole.Gu.blocks N) (Finset.range N)
      (PrimeWindows.Brun.Pole.Gu.base (Real.log ↑p)) (PrimeWindows.Brun.Pole.Gu.mainEntry p q)
      PrimeWindows.Brun.Pole.Gu.extraEntry (PrimeWindows.Brun.Pole.Gu.diag p) ≤
    PrimeWindows.Brun.Pole.Gu.budgetN N

@PrimeWindows.Brun.Pole.Gu.price_log : ∀ {n : ℕ}, 3 ≤ ↑n → 1 / ↑n / Real.log ↑n ^ 2 ≤ PrimeWindows.Brun.Pole.Gu.debit n

PrimeWindows.Brun.Pole.Gu.sums : ∀ (b : ℝ), Summable (PrimeWindows.Brun.Pole.Gu.scalar b)

PrimeWindows.Brun.Pole.Gu.convergent : ∀ (b : ℝ) (N : ℕ), Summable (PrimeWindows.Brun.Pole.Gu.sieve b N)

@PrimeWindows.Brun.Pole.Gu.tail : ∀ {b : ℝ},
  PrimeWindows.Brun.Pole.minB ≤ b →
    PrimeWindows.Brun.Pole.Gu.Lower b →
      ∀ (hx : PrimeWindows.Brun.Pole.Gu.Transform b), PrimeWindows.Brun.common ≤ 0.23443714806741

@PrimeWindows.Brun.Pole.Gu.brun_price : ∀ {b : ℝ},
  PrimeWindows.Brun.Pole.minB ≤ b →
    PrimeWindows.Brun.Pole.Gu.Lower b →
      ∀ (hx : PrimeWindows.Brun.Pole.Gu.Transform b),
        PrimeWindows.Brun.Prefix17 →
          PrimeWindows.Brun.Census (PrimeWindows.Brun.expand Table19.dFull0) →
            PrimeWindows.Brun.Census (PrimeWindows.Brun.expand Table19.dFull1) →
              PrimeWindows.Brun.brun < 2.07599611359636 ∧
                (PrimeWindows.Brun.Positions → PrimeWindows.Brun.brun < 2.07599610901016)

PrimeWindows.Brun.Pole.Gu.half_scale : ∀ (v : ℝ),
  PrimeWindows.Brun.Pole.Gu.z (v - 4 * Real.log 2) = PrimeWindows.Brun.Pole.Gu.z v / 2

PrimeWindows.Brun.Pole.Gu.integ : ∀ (b : ℝ) (N : ℕ) {L : ℝ},
  PrimeWindows.Brun.Pole.h ≤ L →
    IntervalIntegrable (PrimeWindows.Brun.Pole.polar b (PrimeWindows.Brun.Pole.Gu.gHalf N)) MeasureTheory.volume 0 L

@PrimeWindows.Brun.Pole.Gu.half_bound : ∀ {b : ℝ},
  PrimeWindows.Brun.Pole.minB ≤ b →
    PrimeWindows.Brun.Pole.Gu.Upper b →
      ∀ (N : ℕ) (t : ℝ), 0 ≤ t → PrimeWindows.Brun.Pole.Gu.gHalf N t ≤ PrimeWindows.Brun.Pole.halfCap b t

@PrimeWindows.Brun.Pole.Gu.complex_sum : ∀ {e : ℕ → PrimeWindows.Brun.Pole.Entry},
  PrimeWindows.Brun.Pole.Gu.SquareSums e → Summable fun i => (e i).z

@PrimeWindows.Brun.Pole.Gu.explicit_price : ∀ {b : ℝ},
  PrimeWindows.Brun.Pole.minB ≤ b →
    PrimeWindows.Brun.Pole.Gu.Lower b →
      PrimeWindows.Brun.Pole.Gu.Upper b →
        ∀ {e : ℕ → ℕ → PrimeWindows.Brun.Pole.Entry},
          PrimeWindows.Brun.Pole.Gu.Formula b e →
            (∀ (N : ℕ), PrimeWindows.Brun.Pole.Gu.SquareSums (e N)) →
              PrimeWindows.Brun.Prefix17 →
                PrimeWindows.Brun.Census (PrimeWindows.Brun.expand Table19.dFull0) →
                  PrimeWindows.Brun.Census (PrimeWindows.Brun.expand Table19.dFull1) →
                    PrimeWindows.Brun.brun < 2.07599611359636 ∧
                      (PrimeWindows.Brun.Positions → PrimeWindows.Brun.brun < 2.07599610901016)

@PrimeWindows.Brun.Running.Extra.two_ends : ∀ {d e : ℝ},
  PrimeWindows.Brun.Running.Extra.recorded PrimeWindows.Brun.Running.Extra.survey →
    PrimeWindows.Brun.Prefix17 →
      0 ≤ d →
        0 ≤ e →
          PrimeWindows.Brun.Running.Margin (10 ^ 17) Table19.dFull0 d →
            PrimeWindows.Brun.Running.Margin (10 ^ 18) Table19.dFull1 e →
              PrimeWindows.Brun.common ≤ 0.23443714806741 →
                (10 * d + e ≤ 1845876176 →
                    1.84180169704896 < PrimeWindows.Brun.brun ∧ PrimeWindows.Brun.brun < 2.075996117289) ∧
                  (10 * d + e ≤ 370356176 →
                    1.84180170 < PrimeWindows.Brun.brun ∧ PrimeWindows.Brun.brun < 2.075996114338)

@PrimeWindows.Brun.Pole.Product.prime : ∀ {p : ℕ},
  PrimeWindows.Brun.Pole.Product.passes p → 8 ≤ p → p < 2250000 → Nat.Prime p

PrimeWindows.Brun.Pole.Product.block224 : PrimeWindows.Brun.Pole.Product.advance 224 = 103549419852719087024

PrimeWindows.Brun.Pole.Gu.normal_limit : Filter.Tendsto (fun n => 8 / 35 * PrimeWindows.Brun.Pole.Gu.prefixP n)
  Filter.atTop (nhds PrimeWindows.Brun.Pole.Gu.normal)

@PrimeWindows.Brun.Pole.Gu.reciprocal : ∀ {p : ℕ},
  8 ≤ p → PrimeWindows.Brun.Pole.Gu.atom p * PrimeWindows.Brun.Pole.Gu.localTwin p = 1

PrimeWindows.Brun.Pole.Gu.small_wheel : ∀ (n : ℕ),
  8 ≤ n →
    8 / 35 * PrimeWindows.Brun.Pole.Gu.prefixP n * PrimeWindows.Brun.Pole.Gu.twinProduct n =
      PrimeWindows.Brun.Pole.delta

PrimeWindows.Brun.Pole.Gu.normal_pos : 0 < PrimeWindows.Brun.Pole.Gu.normal

PrimeWindows.Brun.Pole.Gu.product_limit : Filter.Tendsto PrimeWindows.Brun.Pole.Gu.twinProduct Filter.atTop
  (nhds (PrimeWindows.Brun.Pole.delta / PrimeWindows.Brun.Pole.Gu.normal))

@PrimeWindows.Brun.Pole.Gu.advance_one : ∀ {p : ℕ},
  8 ≤ p → p < 2250000 → ∀ (z : ℕ), ↑(PrimeWindows.Brun.Pole.Product.single z p) ≤ ↑z * PrimeWindows.Brun.Pole.Gu.atom p

@PrimeWindows.Brun.Pole.Gu.walk : ∀ {s n a : ℕ},
  8 ≤ s →
    s + n ≤ 2250000 →
      ↑a ≤ 10 ^ 20 * PrimeWindows.Brun.Pole.Gu.prefixP s →
        ↑(PrimeWindows.Brun.Pole.Product.run s a n) ≤ 10 ^ 20 * PrimeWindows.Brun.Pole.Gu.prefixP (s + n)

PrimeWindows.Brun.Pole.Gu.forward : ∀ n ≤ 224,
  ↑(PrimeWindows.Brun.Pole.Product.advance n) ≤ 10 ^ 20 * PrimeWindows.Brun.Pole.Gu.prefixP (8 + 10000 * n)

PrimeWindows.Brun.Pole.Gu.ratio_limit : PrimeWindows.Brun.Pole.delta / 1.320323669553 ≤ PrimeWindows.Brun.Pole.Gu.normal

PrimeWindows.Brun.Pole.Gu.normalization : PrimeWindows.Brun.Pole.minB ≤ PrimeWindows.Brun.Pole.Gu.normal

PrimeWindows.Brun.Pole.Gu.twin_upper : PrimeWindows.Brun.Pole.delta / PrimeWindows.Brun.Pole.Gu.normal ≤ 1.320323669553

@PrimeWindows.Brun.Pole.Gu.rescale : ∀ {b L : ℝ} {G : ℝ → ℝ},
  PrimeWindows.Brun.Pole.minB ≤ b →
    PrimeWindows.Brun.Pole.h ≤ L →
      (∀ (t : ℝ), 0 ≤ t → G t ≤ PrimeWindows.Brun.Pole.halfCap b t) →
        IntervalIntegrable (PrimeWindows.Brun.Pole.polar b G) MeasureTheory.volume 0 L →
          ∫ (t : ℝ) in 0..L, PrimeWindows.Brun.Pole.polar b G t < PrimeWindows.Brun.Pole.minB / b * 0.2294533693877

@PrimeWindows.Brun.Pole.Gu.tightened : ∀ {b T : ℝ},
  PrimeWindows.Brun.Pole.minB ≤ b →
    PrimeWindows.Brun.Pole.delta / b ≤ 1.320323669553 →
      ∀ (w : PrimeWindows.Brun.Pole.Spectral b T), T ≤ 0.234437090640462104

@PrimeWindows.Brun.Pole.Gu.sharp_tail : ∀ {b : ℝ},
  PrimeWindows.Brun.Pole.minB ≤ b →
    PrimeWindows.Brun.Pole.delta / b ≤ 1.320323669553 →
      PrimeWindows.Brun.Pole.Gu.Lower b →
        ∀ (hx : PrimeWindows.Brun.Pole.Gu.Transform b), PrimeWindows.Brun.common ≤ 0.234437090640462104

@PrimeWindows.Brun.Pole.Gu.liability : ∀ {d e : ℝ},
  PrimeWindows.Brun.Running.Under (10 ^ 17) Table19.dFull0 d →
    PrimeWindows.Brun.Running.Under (10 ^ 18) Table19.dFull1 e →
      PrimeWindows.Brun.Endpoint.highStart →
        PrimeWindows.Brun.common ≤ 0.234437090640462104 →
          PrimeWindows.Brun.brun ≤ 2.075996056169408313851500326200 + 2 * (10 * d + e) / 999999999999999990

@PrimeWindows.Brun.Pole.Gu.floor_only : ∀ {d e : ℝ},
  PrimeWindows.Brun.Running.Under (10 ^ 17) Table19.dFull0 d →
    PrimeWindows.Brun.Running.Under (10 ^ 18) Table19.dFull1 e →
      PrimeWindows.Brun.Endpoint.highStart →
        PrimeWindows.Brun.common ≤ 0.234437090640462104 →
          10 * d + e ≤ 7794515295843 → PrimeWindows.Brun.brun < 2.0760116452

PrimeWindows.Brun.Pole.Gu.proof_tail : PrimeWindows.Brun.Pole.Gu.Lower PrimeWindows.Brun.Pole.Gu.normal →
  PrimeWindows.Brun.Pole.Gu.Upper PrimeWindows.Brun.Pole.Gu.normal →
    ∀ {e : ℕ → ℕ → PrimeWindows.Brun.Pole.Entry},
      PrimeWindows.Brun.Pole.Gu.Formula PrimeWindows.Brun.Pole.Gu.normal e →
        (∀ (N : ℕ), PrimeWindows.Brun.Pole.Gu.SquareSums (e N)) → PrimeWindows.Brun.common ≤ 0.234437090640462104

PrimeWindows.Brun.Pole.Gu.with_product : PrimeWindows.Brun.Pole.Gu.Lower PrimeWindows.Brun.Pole.Gu.normal →
  PrimeWindows.Brun.Pole.Gu.Upper PrimeWindows.Brun.Pole.Gu.normal →
    ∀ {e : ℕ → ℕ → PrimeWindows.Brun.Pole.Entry},
      PrimeWindows.Brun.Pole.Gu.Formula PrimeWindows.Brun.Pole.Gu.normal e →
        (∀ (N : ℕ), PrimeWindows.Brun.Pole.Gu.SquareSums (e N)) →
          PrimeWindows.Brun.Prefix17 →
            PrimeWindows.Brun.Census (PrimeWindows.Brun.expand Table19.dFull0) →
              PrimeWindows.Brun.Census (PrimeWindows.Brun.expand Table19.dFull1) →
                PrimeWindows.Brun.brun < 2.07599605616941 ∧
                  (PrimeWindows.Brun.Positions → PrimeWindows.Brun.brun < 2.07599605158322)

@PrimeWindows.Brun.Pole.Gu.Wheel.public_bound : ∀ {s : Finset ℕ},
  PrimeWindows.Brun.Pole.Gu.Wheel.ok s →
    ∀ (n : ℕ), 0 ≤ PrimeWindows.Brun.Pole.Gu.Wheel.w s n ∧ PrimeWindows.Brun.Pole.Gu.Wheel.w s n ≤ 1

@PrimeWindows.Brun.Pole.Gu.Wheel.end_value : ∀ {n m : ℕ},
  n < m →
    ∀ {v : ℝ},
      PrimeWindows.Brun.Pole.Gu.Wheel.w (PrimeWindows.Brun.Pole.Gu.Wheel.take m) n *
          Real.exp (-↑n / PrimeWindows.Brun.Pole.Gu.z v) =
        PrimeWindows.Brun.Pole.Gu.term v PrimeWindows.Brun.Pole.Gu.uniform n

PrimeWindows.Brun.Pole.Gu.Wheel.at_z : ∀ (v : ℝ),
  Filter.Tendsto
    (fun m =>
      PrimeWindows.Brun.Pole.Gu.Wheel.H (PrimeWindows.Brun.Pole.Gu.Wheel.take m) (1 / PrimeWindows.Brun.Pole.Gu.z v))
    Filter.atTop (nhds (PrimeWindows.Brun.Pole.Gu.G v PrimeWindows.Brun.Pole.Gu.uniform))

@PrimeWindows.Brun.Pole.Gu.Wheel.advance : ∀ {s : Finset ℕ},
  PrimeWindows.Brun.Pole.Gu.Wheel.ok s →
    ∀ {p : ℕ},
      PrimeWindows.Brun.Pole.Gu.Wheel.good p →
        p ∉ s →
          ∀ {x : ℝ},
            0 < x →
              PrimeWindows.Brun.Pole.Gu.Wheel.H (insert p s) x =
                PrimeWindows.Brun.Pole.Gu.Wheel.H s x +
                  PrimeWindows.Brun.Pole.Gu.Wheel.c p *
                    (2 * PrimeWindows.Brun.Pole.Gu.Wheel.H s (↑p * x) -
                      PrimeWindows.Brun.Pole.Gu.Wheel.H s (↑p ^ 2 * x))

@PrimeWindows.Brun.Pole.Gu.Wheel.split_charge : ∀ {s : Finset ℕ},
  PrimeWindows.Brun.Pole.Gu.Wheel.ok s →
    ∀ {p : ℕ},
      PrimeWindows.Brun.Pole.Gu.Wheel.good p →
        p ∉ s →
          ∀ {x : ℝ},
            0 < x →
              ∀ (n : ℕ),
                0 < n →
                  PrimeWindows.Brun.Pole.Gu.Wheel.ticket (insert p s) x n ≤
                    PrimeWindows.Brun.Pole.Gu.Wheel.ticket s x n + PrimeWindows.Brun.Pole.Gu.Wheel.ticket s x (p * n) +
                      (2 * PrimeWindows.Brun.Pole.Gu.Wheel.c p * PrimeWindows.Brun.Pole.Gu.Wheel.ticket s (↑p * x) n +
                        2 * PrimeWindows.Brun.Pole.Gu.Wheel.c p / ↑p *
                          PrimeWindows.Brun.Pole.Gu.Wheel.ticket s (↑p ^ 2 * x) n)

@PrimeWindows.Brun.Pole.Gu.Wheel.push : ∀ {s : Finset ℕ},
  PrimeWindows.Brun.Pole.Gu.Wheel.ok s →
    ∀ {p : ℕ},
      PrimeWindows.Brun.Pole.Gu.Wheel.good p →
        p ∉ s →
          ∀ {a : ℝ},
            PrimeWindows.Brun.Pole.Gu.Wheel.envelope s a →
              PrimeWindows.Brun.Pole.Gu.Wheel.envelope (insert p s) (a * PrimeWindows.Brun.Pole.Gu.Wheel.surcharge p)

@PrimeWindows.Brun.Pole.Gu.Wheel.single : ∀ {a : ℝ},
  PrimeWindows.Brun.Pole.Gu.Wheel.envelope ∅ a →
    ∀ (s : Finset ℕ),
      PrimeWindows.Brun.Pole.Gu.Wheel.ok s →
        ∀ {x : ℝ},
          0 < x →
            |PrimeWindows.Brun.Pole.Gu.Wheel.res s x| ≤ (a * ∏ p ∈ s, PrimeWindows.Brun.Pole.Gu.Wheel.surcharge p) * √x

PrimeWindows.Brun.Pole.Gu.Wheel.first_part : PrimeWindows.Brun.Pole.Gu.Wheel.P 160008 ≤ 1.5181

PrimeWindows.Brun.Pole.Gu.Wheel.at_most : ∀ (m : ℕ), PrimeWindows.Brun.Pole.Gu.Wheel.P m ≤ 1.538

PrimeWindows.Brun.Pole.Gu.Wheel.uniform_error : PrimeWindows.Brun.Pole.Gu.Wheel.goal →
  ∀ (v : ℝ),
    |PrimeWindows.Brun.Pole.Gu.G v PrimeWindows.Brun.Pole.Gu.uniform -
          PrimeWindows.Brun.Pole.Gu.normal * ((v + PrimeWindows.Brun.Pole.eta) / 4)| ≤
      0.23839 * √(1 / PrimeWindows.Brun.Pole.Gu.z v)

@PrimeWindows.Brun.Pole.Gu.Wheel.tiny : ∀ {x : ℝ},
  0 < x → x ≤ 29e-3 → |PrimeWindows.Brun.Pole.Gu.Wheel.res ∅ x| ≤ 0.145 * x

@PrimeWindows.Brun.Pole.Gu.Wheel.far : ∀ {y : ℝ},
  5 ≤ y → |PrimeWindows.Brun.Pole.Gu.Wheel.res ∅ (y ^ 2)| ≤ 0.48 * (Real.log y - 1)

PrimeWindows.Brun.Pole.Gu.Wheel.Grid.every : ∀ i < 2000, PrimeWindows.Brun.Pole.Gu.Wheel.Grid.test i = true

@PrimeWindows.Brun.Pole.Gu.Wheel.Grid.coords : ∀ {x : ℝ},
  0 < x →
    ∀ {i : ℕ},
      PrimeWindows.Brun.Pole.Gu.Wheel.Grid.point i ≤ 4 - Real.log x →
        4 - Real.log x ≤ PrimeWindows.Brun.Pole.Gu.Wheel.Grid.point (i + 1) →
          PrimeWindows.Brun.Pole.Gu.Wheel.Grid.val (PrimeWindows.Brun.Pole.Gu.Wheel.Grid.left i) ≤ x ∧
            x ≤ PrimeWindows.Brun.Pole.Gu.Wheel.Grid.val (PrimeWindows.Brun.Pole.Gu.Wheel.Grid.right i)

@PrimeWindows.Brun.Pole.Gu.Wheel.Grid.both_costs : ∀ {x : ℝ},
  29e-3 ≤ x →
    ∀ {i : ℕ},
      PrimeWindows.Brun.Pole.Gu.Wheel.Grid.point i ≤ 4 - Real.log x →
        4 - Real.log x ≤ PrimeWindows.Brun.Pole.Gu.Wheel.Grid.point (i + 1) →
          PrimeWindows.Brun.Pole.Gu.Wheel.Grid.val (PrimeWindows.Brun.Pole.Gu.Wheel.Grid.lhs i) ≤
              PrimeWindows.Brun.Pole.Gu.Wheel.hsum 210 x ∧
            PrimeWindows.Brun.Pole.Gu.Wheel.hsum 210 x ≤
              PrimeWindows.Brun.Pole.Gu.Wheel.Grid.val (PrimeWindows.Brun.Pole.Gu.Wheel.Grid.rhs i)

@PrimeWindows.Brun.Pole.Gu.Wheel.Grid.enclosure : ∀ {x : ℝ},
  29e-3 ≤ x →
    ∀ {i : ℕ},
      PrimeWindows.Brun.Pole.Gu.Wheel.Grid.point i ≤ 4 - Real.log x →
        4 - Real.log x ≤ PrimeWindows.Brun.Pole.Gu.Wheel.Grid.point (i + 1) →
          |PrimeWindows.Brun.Pole.Gu.Wheel.res ∅ x| ≤ PrimeWindows.Brun.Pole.Gu.Wheel.Grid.radius i

@PrimeWindows.Brun.Pole.Gu.Wheel.Grid.middle : ∀ {x : ℝ},
  29e-3 ≤ x →
    x ≤ 25 →
      |PrimeWindows.Brun.Pole.Gu.Wheel.res ∅ x| ≤ 0.145 * x ∧
        |PrimeWindows.Brun.Pole.Gu.Wheel.res ∅ x| ≤ 0.116 * √x ∧
          (4 ≤ x → |PrimeWindows.Brun.Pole.Gu.Wheel.res ∅ x| ≤ 31e-3 * x) ∧
            (x ≤ 1 → |PrimeWindows.Brun.Pole.Gu.Wheel.res ∅ x| ≤ 0.1 * √x)

PrimeWindows.Brun.Pole.Gu.Wheel.coupon : PrimeWindows.Brun.Pole.Gu.Wheel.control 0 PrimeWindows.Brun.Pole.Gu.Wheel.price

PrimeWindows.Brun.Pole.Gu.Wheel.few : ∀ (n : ℕ), 4 ≤ n → 4 * PrimeWindows.Brun.Pole.Gu.Wheel.idx n ≤ n

@PrimeWindows.Brun.Pole.Gu.Wheel.bill_step : ∀ {n : ℕ},
  4 ≤ n →
    ∀ {t : ℝ}, 0 < t → PrimeWindows.Brun.Pole.Gu.Wheel.ledger t (n + 1) ≤ PrimeWindows.Brun.Pole.Gu.Wheel.ledger t n

@PrimeWindows.Brun.Pole.Gu.Wheel.initial_small : ∀ {t : ℝ},
  0 < t → t ≤ 0.5 → PrimeWindows.Brun.Pole.Gu.Wheel.ledger t 4 ≤ 0.155 * t

@PrimeWindows.Brun.Pole.Gu.Wheel.initial_large : ∀ {t : ℝ},
  0.5 ≤ t → PrimeWindows.Brun.Pole.Gu.Wheel.ledger t 14 ≤ 0.155 * t

PrimeWindows.Brun.Pole.Gu.Wheel.uniform_start : PrimeWindows.Brun.Pole.Gu.Wheel.goal

PrimeWindows.Brun.Pole.Gu.Wheel.weight_lower : PrimeWindows.Brun.Pole.Gu.Lower PrimeWindows.Brun.Pole.Gu.normal

PrimeWindows.Brun.Pole.Gu.Wheel.weight_upper : PrimeWindows.Brun.Pole.Gu.Upper PrimeWindows.Brun.Pole.Gu.normal

@PrimeWindows.Brun.Pole.Gu.estimated : ∀ {e : ℕ → ℕ → PrimeWindows.Brun.Pole.Entry},
  PrimeWindows.Brun.Pole.Gu.Formula PrimeWindows.Brun.Pole.Gu.normal e →
    (∀ (N : ℕ), PrimeWindows.Brun.Pole.Gu.SquareSums (e N)) → PrimeWindows.Brun.common ≤ 0.234437090640462104

@PrimeWindows.Brun.Pole.Gu.two_ends : ∀ {e : ℕ → ℕ → PrimeWindows.Brun.Pole.Entry},
  PrimeWindows.Brun.Pole.Gu.Formula PrimeWindows.Brun.Pole.Gu.normal e →
    (∀ (N : ℕ), PrimeWindows.Brun.Pole.Gu.SquareSums (e N)) →
      PrimeWindows.Brun.Prefix17 →
        PrimeWindows.Brun.Census (PrimeWindows.Brun.expand Table19.dFull0) →
          PrimeWindows.Brun.Census (PrimeWindows.Brun.expand Table19.dFull1) →
            PrimeWindows.Brun.Running.Extra.recorded PrimeWindows.Brun.Running.Extra.survey →
              (1.84180170074071235 < PrimeWindows.Brun.brun ∧ PrimeWindows.Brun.brun < 2.07599605616941) ∧
                (PrimeWindows.Brun.Positions →
                  1.84180170532689612 < PrimeWindows.Brun.brun ∧ PrimeWindows.Brun.brun < 2.07599605158322)

@PrimeWindows.Brun.Pole.Gu.upper_no_moments : ∀ {e : ℕ → ℕ → PrimeWindows.Brun.Pole.Entry},
  PrimeWindows.Brun.Pole.Gu.Formula PrimeWindows.Brun.Pole.Gu.normal e →
    (∀ (N : ℕ), PrimeWindows.Brun.Pole.Gu.SquareSums (e N)) →
      PrimeWindows.Brun.Endpoint.highStart →
        PrimeWindows.Brun.Census (PrimeWindows.Brun.expand Table19.dFull0) →
          PrimeWindows.Brun.Census (PrimeWindows.Brun.expand Table19.dFull1) → PrimeWindows.Brun.brun < 2.07599605616941

@PrimeWindows.Brun.Pole.Gu.upper_on_drift : ∀ {e : ℕ → ℕ → PrimeWindows.Brun.Pole.Entry},
  PrimeWindows.Brun.Pole.Gu.Formula PrimeWindows.Brun.Pole.Gu.normal e →
    (∀ (N : ℕ), PrimeWindows.Brun.Pole.Gu.SquareSums (e N)) →
      ∀ {a b : ℝ},
        PrimeWindows.Brun.Running.Under (10 ^ 17) Table19.dFull0 a →
          PrimeWindows.Brun.Running.Under (10 ^ 18) Table19.dFull1 b →
            PrimeWindows.Brun.Endpoint.highStart → 10 * a + b ≤ 7794515295843 → PrimeWindows.Brun.brun < 2.0760116452

@PrimeWindows.Brun.Pole.Gu.clean_upper : ∀ {e : ℕ → ℕ → PrimeWindows.Brun.Pole.Entry},
  PrimeWindows.Brun.Pole.Gu.Formula PrimeWindows.Brun.Pole.Gu.normal e →
    (∀ (N : ℕ), PrimeWindows.Brun.Pole.Gu.SquareSums (e N)) →
      PrimeWindows.Brun.Prefix17 →
        PrimeWindows.Brun.Census (PrimeWindows.Brun.expand Table19.dFull0) →
          PrimeWindows.Brun.Census (PrimeWindows.Brun.expand Table19.dFull1) →
            PrimeWindows.Brun.brun < 2.07599605616941 ∧
              (PrimeWindows.Brun.Positions → PrimeWindows.Brun.brun < 2.07599605158322)
```

### E20

With the original signed estimates and a grouped-product estimate the proved implication gives 3.185724292952299. Improved signed estimates give 3.185136280952299. Both need the prime sums. The grouped integral saving 0.00331179270298 is proved. A new sieve route proves pointwise coverage and that the coprimality correction is negligible, leaving progression estimates, a density and aggregate error budget.

```lean
Calculator.PairPrice.ceiling : PrimeWindows.Benchmark.Overlap.cap PrimeWindows.Benchmark.SieveDigits.K
    PrimeWindows.PairBand.saving <
  3.185801583783774282

Calculator.TwinCharge.Change.separate : ∀ (v : Calculator.TwinCharge.Change) (x : ℕ),
  PrimeWindows.TwinBins.signed v.next x = PrimeWindows.TwinBins.signed v.orig x - v.singles x + v.pairs x

@Calculator.TwinCharge.four : ∀ {j k : ℝ},
  Calculator.TwinCharge.prior →
    Calculator.TwinCharge.removed →
      Calculator.TwinCharge.restored j →
        Calculator.TwinCharge.switchedPrice k →
          PrimeWindows.Benchmark.CountLimit (PrimeWindows.Benchmark.Overlap.cap k j)

Calculator.TwinCharge.target : Calculator.TwinCharge.prior →
  Calculator.TwinCharge.removed →
    Calculator.TwinCharge.restored PrimeWindows.PairBand.saving →
      Calculator.TwinCharge.switchedPrice PrimeWindows.Benchmark.SieveDigits.K →
        PrimeWindows.Benchmark.CountLimit 3.185801583783774282

Calculator.DoubleSieve.profit : 147003e-8 < Calculator.DoubleSieve.credit

Calculator.TwinCharge.Alternative.better : Calculator.TwinCharge.Alternative.limit < 3.185798792

Calculator.TwinCharge.Alternative.new_cap : Calculator.TwinCharge.Alternative.first →
  Calculator.TwinCharge.Alternative.extra →
    Calculator.TwinCharge.restored PrimeWindows.PairBand.saving →
      Calculator.TwinCharge.switchedPrice 3.26566 → PrimeWindows.Benchmark.CountLimit 3.185798792

Calculator.LiveValues.upper_alt : Calculator.TwinCharge.Alternative.limit ≤
    Calculator.upper Calculator.LiveValues.liveSwitch
      (Calculator.LiveValues.livePair + Calculator.LiveValues.liveCorrection) ∧
  Calculator.upper Calculator.LiveValues.liveSwitch
      (Calculator.LiveValues.livePair + Calculator.LiveValues.liveCorrection) <
    3.185798792

Calculator.LiveValues.originalPriceLimit : Calculator.TwinCharge.Alternative.first →
  Calculator.TwinCharge.Alternative.extra →
    Calculator.TwinCharge.restored PrimeWindows.PairBand.saving →
      Calculator.LiveValues.originalSwitch → PrimeWindows.Benchmark.CountLimit 3.185798792

Calculator.TwinCharge.cancellation : PrimeWindows.PairBand.price =
  Calculator.TwinCharge.normal - PrimeWindows.Benchmark.SieveDigits.area

Calculator.TwinCharge.pair_iff : Calculator.TwinCharge.restored PrimeWindows.PairBand.saving ↔
  PrimeWindows.PairBand.PairSieve

Calculator.TwinCharge.paired : PrimeWindows.PairBand.Twofold →
  Calculator.TwinCharge.restored PrimeWindows.PairBand.saving

Calculator.TwinCharge.assemble : Calculator.TwinCharge.Alternative.first →
  Calculator.TwinCharge.Alternative.extra →
    Calculator.TwinCharge.switchedPrice Calculator.TwinCharge.li →
      Calculator.TwinCharge.budget Calculator.DoubleSieve.credit

Calculator.TwinCharge.price_line : ∀ (d : ℝ),
  PrimeWindows.Benchmark.Overlap.cap Calculator.TwinCharge.li (PrimeWindows.PairBand.saving + d) <
    3.186386651492895 - 2 * d / 5

Calculator.TwinCharge.original_goal : Calculator.TwinCharge.budget 1329797732238e-15 →
  PrimeWindows.PairBand.PairSieve → PrimeWindows.Benchmark.CountLimit 3.1858547324

Calculator.TwinCharge.revised_goal : Calculator.TwinCharge.Alternative.first →
  Calculator.TwinCharge.Alternative.extra →
    Calculator.TwinCharge.switchedPrice Calculator.TwinCharge.li →
      PrimeWindows.PairBand.PairSieve → PrimeWindows.Benchmark.CountLimit 3.185798639492895

Calculator.TwinCharge.Ceiling.price : 3.26565567 < Calculator.TwinCharge.li ∧ Calculator.TwinCharge.li < 3.26565611

Calculator.SharedWindow.rates : Calculator.SharedWindow.WindowInputs →
  PrimeWindows.Benchmark.CountLimit Calculator.SharedWindow.upperRate ∧
    PrimeWindows.Benchmark.SmallPool Calculator.SharedWindow.keptRate

Calculator.SharedWindow.room : Calculator.LateWindow.room 9 Calculator.SharedWindow.upperRate
      Calculator.SharedWindow.keptRate =
    -6665115038622e-15 ∧
  Calculator.LateWindow.room 10 Calculator.SharedWindow.upperRate Calculator.SharedWindow.keptRate = 0.346571943234075

Calculator.SharedWindow.joint : ∀ (u v r : ℝ),
  r < Calculator.LateWindow.room 9 (Calculator.SharedWindow.upperRate - u) (Calculator.SharedWindow.keptRate + v) ↔
    6665115038622e-15 + r < u + 9 * v

Calculator.SharedWindow.ticks : ∀ (i : ℕ),
  0 < Calculator.LateWindow.room 9 (Calculator.SharedWindow.upperRate - ↑i * 5e-4) Calculator.SharedWindow.keptRate ↔
    14 ≤ i

Calculator.SharedWindow.finite_ticks : ∀ (i : ℕ),
  0 < Calculator.headroom 9 (Calculator.SharedWindow.upperRate - ↑i * 5e-4) Calculator.SharedWindow.keptRate ↔ 26 ≤ i

Calculator.SharedWindow.ten : Calculator.SharedWindow.WindowInputs →
  ∀ {r g : ℝ},
    0 ≤ r →
      0 ≤ g →
        r + g < 0.346571943234075 →
          Calculator.Rejections 10 r →
            ∀ (B : ℕ),
              ∃ y > B,
                g * PrimeWindows.Benchmark.forecast y <
                  PrimeWindows.Benchmark.primeCount (10 * y) - PrimeWindows.Benchmark.primeCount y

@Calculator.Switching.point20 : ∀ {x n : ℕ},
  1 < x →
    0 < PrimeWindows.TwinBins.repair (PrimeWindows.TwinBins.weight (Calculator.TwinCharge.trial x).next (n + 2)) →
      Nat.Prime (n + 2).minFac ∧
        (n + 2).minFac ∣ n + 2 ∧
          1 / 12 ≤ PrimeWindows.Triple.size x (n + 2).minFac ∧ PrimeWindows.Triple.size x (n + 2).minFac < 1 / 3

Calculator.Switching.discount : PrimeWindows.Benchmark.Overlap.cap PrimeWindows.Benchmark.SieveDigits.K
    (PrimeWindows.PairBand.saving + Calculator.DoubleSieve.credit) <
  Calculator.Switching.base20

Calculator.Switching.combined : Calculator.TwinCharge.Alternative.first →
  Calculator.TwinCharge.Alternative.extra →
    PrimeWindows.PairBand.PairSieve →
      Calculator.TwinCharge.switchedPrice PrimeWindows.Benchmark.SieveDigits.K →
        PrimeWindows.Benchmark.CountLimit Calculator.Switching.base20

Calculator.Switching.price20 : Calculator.Switching.AP →
  Calculator.Switching.Boxes20 → Calculator.TwinCharge.switchedPrice PrimeWindows.Benchmark.SieveDigits.K

@Calculator.Switching.selected : ∀ {L V W : List ℝ} {a b c : ℝ},
  L.Perm (V ++ W) →
    Calculator.Switching.Squares W (a + c) → V.sum ≤ b → 0 ≤ a → 0 ≤ c → Calculator.Switching.Packed L a b c

@Calculator.Switching.delayed : ∀ {V W : List ℝ} {a b c s t : ℝ},
  0 ≤ t →
    Calculator.Switching.Squares (s :: (V ++ W)) (a + b + c) →
      s ≤ b →
        Calculator.Switching.Squares V (a + c) →
          (∀ x ∈ W, x ≤ t) → 0 ≤ a → 0 ≤ c → Calculator.Switching.Flex (s :: (V ++ W)) a b c t

@Calculator.Switching.fixed_branch : ∀ {L V W : List ℝ} {b u z e : ℝ},
  Calculator.Switching.Medium u z →
    1 / 2 ≤ e →
      e ≤ 5 / 8 →
        2 * e - 1 ≤ b →
          3 * b ≤ 2 - 2 * e →
            Calculator.Switching.Squares L (e - 2 * z) →
              L.Perm (V ++ W) →
                V.sum ≤ b → Calculator.Switching.Squares W (e - 2 * z - b) → Calculator.Switching.Fits L u z

@Calculator.Switching.delayed_branch : ∀ {V W : List ℝ} {s t u z e : ℝ},
  Calculator.Switching.Medium u z →
    1 / 2 ≤ e →
      0 ≤ t →
        8 * e + 3 * t ≤ 5 →
          Calculator.Switching.Squares (s :: (V ++ W)) (e - 2 * z) →
            s ≤ 2 * e - 1 →
              Calculator.Switching.Squares V (1 - e - 2 * z) →
                (∀ i ∈ W, i ≤ t) → Calculator.Switching.Fits (s :: (V ++ W)) u z

@Calculator.Switching.small_branch : ∀ {L : List ℝ} {u z : ℝ},
  Calculator.Switching.Medium u z → Calculator.Switching.Squares L (1 / 2 - 2 * z) → Calculator.Switching.Fits L u z

@Calculator.Switching.short_branch : ∀ {L : List ℝ} {u z : ℝ},
  Calculator.Switching.Medium u z → L.length ≤ 2 → (∀ s ∈ L, s ≤ 1 / 5 - z) → Calculator.Switching.Fits L u z

@Calculator.Switching.attach : ∀ {L : List ℝ} {u z r : ℝ},
  Calculator.Switching.Fits L u z → 0 ≤ r → r ≤ z / 2 → Calculator.Switching.CanUse (r :: L) u (z / 40)

@Calculator.Switching.pack : ∀ {L : List ℝ} {u z : ℝ},
  Calculator.Switching.Medium u z → Calculator.Switching.Atom z L → Calculator.Switching.Fits L u z

@Calculator.Switching.triple : ∀ {L : List ℝ} {s t u z r : ℝ},
  0 < z →
    z ≤ 1 / 100000 →
      1 / 12 ≤ u →
        u ≤ s →
          u ≤ t →
            u + s + t ≤ 1 + z →
              Calculator.Switching.Atom z L → 0 ≤ r → r ≤ z / 2 → Calculator.Switching.CanUse (r :: L) u (z / 40)

@Calculator.Switching.prepare : ∀ {x n r : ℕ} {L : List ℝ} {z v : ℝ} {a : Calculator.Switching.Demand},
  1 < x →
    Calculator.Switching.source x a n r →
      0 < z →
        z ≤ 1 / 100000 →
          PrimeWindows.Triple.size x r ≤ v ∧ v ≤ PrimeWindows.Triple.size x r + z / 2 →
            ∀ {b : ℝ},
              Calculator.Switching.Atom z L →
                0 ≤ b → b ≤ z / 2 → Nat.Prime r ∧ r ∣ n + 2 ∧ Calculator.Switching.CanUse (b :: L) v (z / 40)

Calculator.Switching.evaluated : ∀ (x : ℕ) (a : Calculator.Switching.Demand),
  Calculator.Switching.actual x a = Calculator.Switching.countTest x a Calculator.Switching.primeTest

Calculator.Switching.majorant : ∀ (x : ℕ) (a : Calculator.Switching.Demand) (b : ℕ),
  Calculator.Switching.actual x a ≤ Calculator.Switching.countTest x a (Calculator.Switching.filterAt b)

Calculator.Switching.separate : ∀ (k : Calculator.Switching.Kernel),
  Calculator.Switching.sweep k Calculator.Switching.countResidue =
    Calculator.Switching.sweep k Calculator.Switching.expected + Calculator.Switching.delta k

Calculator.Switching.decomposition : ∀ (a : Calculator.Switching.Demand) (f : ℕ → ℝ) (x : ℕ) (V : Finset ℕ),
  Finset.Icc 0 x ⊆ V → ∑ n ∈ V, Calculator.Switching.billAt a x n * f n = Calculator.Switching.countTest x a f

@Calculator.Switching.pointwise : ∀ {x : ℕ} {a : Calculator.Switching.Demand} (l : Calculator.Switching.Ledger a x),
  Calculator.Switching.actual x a ≤
    ∑ n ∈ l.pages, l.tail n + l.applyTo fun k => Calculator.Switching.sweep k Calculator.Switching.countResidue

@Calculator.Switching.Job.available : ∀ {x : ℕ} {z : ℝ} {a : Calculator.Switching.Demand}
  (j : Calculator.Switching.Job a x z), Nonempty (Calculator.Switching.Plan j)

@Calculator.Switching.uniform : ∀ {z : ℝ},
  Calculator.Switching.AP →
    0 < z →
      ∀ (B : ℕ),
        ∃ N,
          ∀ {x : ℕ} {a : Calculator.Switching.Demand} (l : Calculator.Switching.Ledger a x),
            l.valid z N → Calculator.Switching.actual x a ≤ l.principal + l.reserve B

@Calculator.Switching.from_budget : ∀ {a : Calculator.Switching.Demand},
  Calculator.Switching.AP →
    ∀ {c : ℝ},
      Calculator.Switching.Affordable a c → Calculator.TwinCharge.up (fun x => Calculator.Switching.actual x a) c

Calculator.Switching.together : Calculator.Switching.AP →
  Calculator.Switching.Boxes20 →
    Calculator.Switching.Boxes21 →
      Calculator.TwinCharge.Alternative.first →
        Calculator.TwinCharge.Alternative.extra →
          PrimeWindows.PairBand.PairSieve →
            Calculator.ChenCharge.Rows →
              Calculator.SharpRows.Ordinary →
                PrimeWindows.Benchmark.Overlap.After Calculator.ChenCharge.extra
                    (Calculator.ChenCharge.scaled Calculator.TwinCharge.li) →
                  PrimeWindows.Benchmark.StripPrice 3 4 PrimeWindows.Benchmark.SieveDigits.K →
                    PrimeWindows.Benchmark.StripPrice 3372 5000 PrimeWindows.Benchmark.SieveDigits.K →
                      PrimeWindows.Benchmark.CountLimit Calculator.Switching.base20 ∧
                        PrimeWindows.Benchmark.LargePool 1.288401377014254 ∧
                          PrimeWindows.Benchmark.SmallPool 0.353237058272697 ∧
                            PrimeWindows.Benchmark.Supply 3372 5000 785223522992e-14

Calculator.Switching.margin : Calculator.LateWindow.room 9 Calculator.Switching.base20
      Calculator.SharedWindow.keptRate =
    -6080047329501282e-18 ∧
  Calculator.LateWindow.room 10 Calculator.Switching.base20 Calculator.SharedWindow.keptRate = 0.347157010943195718

Calculator.Switching.joint : ∀ (u v r : ℝ),
  r < Calculator.LateWindow.room 9 (Calculator.Switching.base20 - u) (Calculator.SharedWindow.keptRate + v) ↔
    6080047329501282e-18 + r < u + 9 * v

Calculator.Switching.ticks : ∀ (i : ℕ),
  0 < Calculator.LateWindow.room 9 (Calculator.Switching.base20 - ↑i * 5e-4) Calculator.SharedWindow.keptRate ↔ 13 ≤ i

Calculator.Switching.finite_ticks : ∀ (i : ℕ),
  0 < Calculator.headroom 9 (Calculator.Switching.base20 - ↑i * 5e-4) Calculator.SharedWindow.keptRate ↔ 25 ≤ i

@Calculator.Switching.small_boxes : ∀ {k : Calculator.Switching.Kernel} {ε : ℝ},
  0 ≤ ε → Calculator.Switching.Testable k ε → |Calculator.Switching.delta k| ≤ 4 * ↑k.y ^ 2

Calculator.Switching.reserve_scale : ∀ (b : ℕ), ∀ᶠ (x : ℕ) in Filter.atTop, 16 * Real.log ↑x ^ (b * 2) ≤ ↑x

@Calculator.Switching.low_scale : ∀ {x : ℕ} {k : Calculator.Switching.Kernel} {ε : ℝ} {b : ℕ},
  0 < ε →
    Calculator.Switching.Testable k ε →
      1 < x →
        16 * Real.log ↑x ^ (b * 2) ≤ ↑x → k.y ^ 4 ≤ x → |Calculator.Switching.delta k| ≤ (↑x + ↑k.y) / Real.log ↑x ^ b

@Calculator.Switching.high_scale : ∀ {x : ℕ} {k : Calculator.Switching.Kernel} {b : ℕ},
  1 < x →
    1 < k.y →
      |Calculator.Switching.delta k| ≤ Calculator.Switching.envelope k.y (b + 1) →
        4 * 4 ^ b ≤ Real.log ↑x → x ≤ k.y ^ 4 → |Calculator.Switching.delta k| ≤ (↑x + ↑k.y) / Real.log ↑x ^ b

Calculator.Switching.all_scales : Calculator.Switching.AP →
  ∀ {ε : ℝ},
    0 < ε →
      ∀ (B : ℕ),
        ∀ᶠ (x : ℕ) in Filter.atTop,
          ∀ (k : Calculator.Switching.Kernel),
            Calculator.Switching.Testable k ε → |Calculator.Switching.delta k| ≤ (↑x + ↑k.y) / Real.log ↑x ^ B

@Calculator.Switching.no_cutoff : ∀ {z : ℝ},
  Calculator.Switching.AP →
    0 < z →
      ∀ (B : ℕ),
        ∀ᶠ (x : ℕ) in Filter.atTop,
          ∀ {a : Calculator.Switching.Demand} (l : Calculator.Switching.Ledger a x),
            l.admitted z → Calculator.Switching.actual x a ≤ l.principal + l.weight / Real.log ↑x ^ B

@Calculator.Switching.normalized : ∀ {δ : ℝ},
  0 < δ →
    ∀ (k : ℕ),
      ∀ᶠ (x : ℕ) in Filter.atTop,
        ∀ v ≤ ↑x * Real.log ↑x ^ k, v / Real.log ↑x ^ (k + 3) ≤ δ * PrimeWindows.Benchmark.forecast x

@Calculator.Switching.compact_price : ∀ {a : Calculator.Switching.Demand},
  Calculator.Switching.AP →
    ∀ {c : ℝ}, Calculator.Switching.Compact a c → Calculator.TwinCharge.up (fun x => Calculator.Switching.actual x a) c

@Calculator.Switching.same_range : ∀ {x n : ℕ} {a : Calculator.Switching.Choice},
  1 < x →
    0 < Calculator.Switching.fee a x n →
      1 / 12 ≤ PrimeWindows.Triple.size x (n + 2).minFac ∧ PrimeWindows.Triple.size x (n + 2).minFac < 1 / 3

@Calculator.Switching.access : ∀ {x n : ℕ} {L : List ℝ} {z v : ℝ} {a : Calculator.Switching.Choice},
  1 < x →
    0 < Calculator.Switching.fee a x n →
      0 < z →
        z ≤ 1 / 100000 →
          PrimeWindows.Triple.size x (n + 2).minFac ≤ v ∧ v ≤ PrimeWindows.Triple.size x (n + 2).minFac + z / 2 →
            ∀ {b : ℝ},
              Calculator.Switching.Atom z L → 0 ≤ b → b ≤ z / 2 → Calculator.Switching.CanUse (b :: L) v (z / 40)

@Calculator.Switching.FeePlan.least : ∀ {x : ℕ} (l : Calculator.Switching.FeePlan x) (a : Calculator.Switching.Choice)
  (n : ℕ) (r : ℝ), l.unpaid a n ≤ r ↔ 0 ≤ r ∧ l.target a n ≤ r + l.priceAt n

@Calculator.Switching.FeePlan.fee_cover : ∀ {x : ℕ} (l : Calculator.Switching.FeePlan x)
  (a : Calculator.Switching.Choice),
  Calculator.Switching.due a x ≤
    ∑ n ∈ l.pages, l.unpaid a n + l.totalAt fun k => Calculator.Switching.sweep k Calculator.Switching.countResidue

@Calculator.Switching.FeePlan.all_prices : ∀ {z : ℝ},
  Calculator.Switching.AP →
    0 < z →
      ∀ (B : ℕ),
        ∀ᶠ (x : ℕ) in Filter.atTop,
          ∀ (l : Calculator.Switching.FeePlan x),
            l.valid z →
              ∀ (a : Calculator.Switching.Choice),
                Calculator.Switching.due a x ≤ l.principal a + l.cost / Real.log ↑x ^ B

Calculator.Switching.FeePlan.from_route : Calculator.Switching.AP →
  ∀ {a : Calculator.Switching.Choice} {c : ℝ},
    Calculator.Switching.FeePlan.Route a c → Calculator.TwinCharge.up (Calculator.Switching.due a) c

Calculator.Switching.clipped : ∀ (v : Calculator.TwinCharge.Change) (n : ℕ),
  Calculator.Switching.oldFee v n - Calculator.Switching.newFee v n =
    min (Calculator.Switching.restoredAt v n) (max 0 ↑(PrimeWindows.TwinBins.weight v.next (n + 2)))

Calculator.Switching.smaller : ∀ (v : Calculator.TwinCharge.Change) (n : ℕ),
  Calculator.Switching.newFee v n ≤ Calculator.Switching.oldFee v n

Calculator.Switching.original_majorant : ∀ (x : ℕ),
  Calculator.Switching.new20 x ≤
    (Calculator.TwinCharge.trial x).pairs x + PrimeWindows.TwinBins.payment (Calculator.TwinCharge.trial x).next x

Calculator.Switching.clean_cover : ∀ (v : Calculator.TwinCharge.Change) (x : ℕ),
  5 * PrimeWindows.Benchmark.primeCount x ≤
    5 * ↑⌈v.next.e⌉₊ + PrimeWindows.TwinBins.signed v.orig x - v.singles x +
      ∑ p ∈ PrimeWindows.TwinBins.starts x, Calculator.Switching.newFee v p

@Calculator.Switching.clipped_of_parts : ∀ {g : ℝ},
  PrimeWindows.PairBand.PairSieve →
    Calculator.TwinCharge.switchedPrice g →
      Calculator.TwinCharge.up Calculator.Switching.new20 (Calculator.Switching.priceNew g)

@Calculator.Switching.clipped_price : ∀ {g : ℝ},
  Calculator.TwinCharge.Alternative.first →
    Calculator.TwinCharge.Alternative.extra →
      Calculator.TwinCharge.up Calculator.Switching.new20 (Calculator.Switching.priceNew g) →
        PrimeWindows.Benchmark.CountLimit
          (PrimeWindows.Benchmark.Overlap.cap g (PrimeWindows.PairBand.saving + Calculator.DoubleSieve.credit))

Calculator.Switching.Example.strict : Calculator.Switching.Example.P ∈
    PrimeWindows.TwinBins.starts Calculator.Switching.Example.X ∧
  Calculator.Switching.oldFee (Calculator.TwinCharge.trial Calculator.Switching.Example.X)
        Calculator.Switching.Example.P =
      5 ∧
    Calculator.Switching.newFee (Calculator.TwinCharge.trial Calculator.Switching.Example.X)
        Calculator.Switching.Example.P =
      0

Calculator.Switching.Example.total20 : Calculator.Switching.Example.Improved20 Calculator.Switching.Example.X

Calculator.Switching.input20 : Calculator.TwinCharge.Alternative.first →
  Calculator.TwinCharge.Alternative.extra →
    Calculator.TwinCharge.up Calculator.Switching.signed20 Calculator.Switching.net20

@Calculator.Switching.count_from_two : ∀ {g : ℝ},
  Calculator.TwinCharge.up Calculator.Switching.signed20 Calculator.Switching.net20 →
    Calculator.TwinCharge.up Calculator.Switching.new20 (Calculator.Switching.priceNew g) →
      PrimeWindows.Benchmark.CountLimit
        (PrimeWindows.Benchmark.Overlap.cap g (PrimeWindows.PairBand.saving + Calculator.DoubleSieve.credit))

@Calculator.Switching.min_window : ∀ {x n : ℕ},
  1 < x →
    0 < Calculator.Switching.newFee (Calculator.TwinCharge.trial x) n →
      0.12313 ≤ PrimeWindows.Triple.size x (n + 2).minFac ∧ PrimeWindows.Triple.size x (n + 2).minFac < 0.275

Calculator.Switching.FeePlan.upper : Calculator.Switching.AP →
  Calculator.Switching.FeePlan.Route Calculator.Switching.Choice.upper
      (Calculator.Switching.priceNew PrimeWindows.Benchmark.SieveDigits.K) →
    Calculator.TwinCharge.up Calculator.Switching.signed20 Calculator.Switching.net20 →
      PrimeWindows.Benchmark.CountLimit
        (PrimeWindows.Benchmark.Overlap.cap PrimeWindows.Benchmark.SieveDigits.K
          (PrimeWindows.PairBand.saving + Calculator.DoubleSieve.credit))

Calculator.Switching.Revised.detail : Calculator.Switching.AP →
  Calculator.Switching.Boxes20 →
    Calculator.Switching.Boxes21 →
      Calculator.TwinCharge.Alternative.first →
        Calculator.TwinCharge.Alternative.extra →
          PrimeWindows.PairBand.PairSieve →
            Calculator.ChenCharge.Rows →
              Calculator.SharpRows.Ordinary →
                PrimeWindows.Benchmark.Overlap.After Calculator.ChenCharge.extra
                    (Calculator.ChenCharge.scaled Calculator.TwinCharge.li) →
                  PrimeWindows.Benchmark.StripPrice 3 4 PrimeWindows.Benchmark.SieveDigits.K →
                    PrimeWindows.Benchmark.StripPrice 3372 5000 PrimeWindows.Benchmark.SieveDigits.K →
                      PrimeWindows.Benchmark.CountLimit Calculator.Switching.base20 ∧
                        PrimeWindows.Benchmark.LargePool 1.288402127014254 ∧
                          PrimeWindows.Benchmark.SmallPool Calculator.Switching.Revised.rate ∧
                            PrimeWindows.Benchmark.Supply 3372 5000 785298522992e-14

Calculator.Switching.Revised.using_fees : Calculator.Switching.AP →
  Calculator.Switching.FeePlan.Route Calculator.Switching.Choice.upper
      (Calculator.Switching.priceNew PrimeWindows.Benchmark.SieveDigits.K) →
    Calculator.Switching.FeePlan.Route Calculator.Switching.Choice.lower Calculator.Switching.bill21 →
      Calculator.TwinCharge.up Calculator.Switching.signed20 Calculator.Switching.net20 →
        Calculator.ChenCharge.low Calculator.ChenCharge.marked 10.59552783 →
          PrimeWindows.Benchmark.StripPrice 3 4 PrimeWindows.Benchmark.SieveDigits.K →
            PrimeWindows.Benchmark.StripPrice 3372 5000 PrimeWindows.Benchmark.SieveDigits.K →
              PrimeWindows.Benchmark.CountLimit Calculator.Switching.base20 ∧
                PrimeWindows.Benchmark.LargePool 1.288402127014254 ∧
                  PrimeWindows.Benchmark.SmallPool Calculator.Switching.Revised.rate ∧
                    PrimeWindows.Benchmark.Supply 3372 5000 785298522992e-14

Calculator.Switching.Revised.rates : Calculator.SharedWindow.WindowInputs →
  PrimeWindows.Benchmark.CountLimit Calculator.SharedWindow.upperRate ∧
    PrimeWindows.Benchmark.SmallPool Calculator.Switching.Revised.rate

Calculator.Switching.Revised.room : Calculator.LateWindow.room 9 Calculator.SharedWindow.upperRate
      Calculator.Switching.Revised.rate =
    -6658365038622e-15 ∧
  Calculator.LateWindow.room 10 Calculator.SharedWindow.upperRate Calculator.Switching.Revised.rate = 0.346579443234075

Calculator.Switching.Revised.joint : ∀ (u v r : ℝ),
  r < Calculator.LateWindow.room 9 (Calculator.SharedWindow.upperRate - u) (Calculator.Switching.Revised.rate + v) ↔
    6658365038622e-15 + r < u + 9 * v

Calculator.Switching.Revised.ticks : ∀ (i : ℕ),
  0 < Calculator.LateWindow.room 9 (Calculator.SharedWindow.upperRate - ↑i * 5e-4) Calculator.Switching.Revised.rate ↔
    14 ≤ i

Calculator.Switching.Revised.finite_ticks : ∀ (i : ℕ),
  0 < Calculator.headroom 9 (Calculator.SharedWindow.upperRate - ↑i * 5e-4) Calculator.Switching.Revised.rate ↔ 26 ≤ i

Calculator.Switching.Revised.ten : Calculator.SharedWindow.WindowInputs →
  ∀ {r g : ℝ},
    0 ≤ r →
      0 ≤ g →
        r + g < 0.346579443234075 →
          Calculator.Rejections 10 r →
            ∀ (B : ℕ),
              ∃ y > B,
                g * PrimeWindows.Benchmark.forecast y <
                  PrimeWindows.Benchmark.primeCount (10 * y) - PrimeWindows.Benchmark.primeCount y

Calculator.Switching.Revised.Switched.margin : Calculator.LateWindow.room 9 Calculator.Switching.base20
      Calculator.Switching.Revised.rate =
    -6073297329501282e-18 ∧
  Calculator.LateWindow.room 10 Calculator.Switching.base20 Calculator.Switching.Revised.rate = 0.347164510943195718

Calculator.Switching.Revised.Switched.reduced_joint : ∀ (u v r : ℝ),
  r < Calculator.LateWindow.room 9 (Calculator.Switching.base20 - u) (Calculator.Switching.Revised.rate + v) ↔
    6073297329501282e-18 + r < u + 9 * v

Calculator.Switching.Revised.Switched.reduced_ticks : ∀ (i : ℕ),
  0 < Calculator.LateWindow.room 9 (Calculator.Switching.base20 - ↑i * 5e-4) Calculator.Switching.Revised.rate ↔ 13 ≤ i

Calculator.Switching.Revised.Switched.reduced_finite_ticks : ∀ (i : ℕ),
  0 < Calculator.headroom 9 (Calculator.Switching.base20 - ↑i * 5e-4) Calculator.Switching.Revised.rate ↔ 25 ≤ i

@Calculator.Switching.Testable.sizes : ∀ {k : Calculator.Switching.Kernel} {ε : ℝ},
  Calculator.Switching.Testable k ε →
    ↑k.A.band * ↑k.y ^ ε ≤ ↑k.R ∧
      ↑k.R ^ 2 * ↑k.B.band * ↑k.C.band ^ 2 ≤ ↑k.y ^ (1 - 15 * ε) ∧
        ↑k.R ^ 2 * ↑k.B.band ^ 5 * ↑k.C.band ^ 2 ≤ ↑k.y ^ (2 - 40 * ε)

Calculator.Convolution.Window.partition : ∀ (w : Calculator.Convolution.Window) (f : ℕ → ℝ),
  ∑ m ∈ w.targets, f m = ∑ p ∈ w.P, ∑ r ∈ w.slice p, f (p * r)

Calculator.Convolution.Window.product : ∀ (w : Calculator.Convolution.Window) {m : ℕ},
  m ∈ w.targets → w.N < 2 * m ∧ m ≤ w.N ∧ ∀ (l : ℕ), Nat.Prime l → l ∣ m → w.U < 2 * l

@Calculator.Convolution.Window.sw : ∀ {w : Calculator.Convolution.Window} {q d a : ℕ} {C : ℝ} {A : ℕ},
  0 ≤ C →
    w.uniform d q (C / Real.log ↑w.V ^ A) →
      0 < q →
        a.Coprime q →
          |∑ m ∈ w.targets, Calculator.Convolution.defect d q a m| ≤ 4 * 3 ^ A * C * ↑w.N / Real.log ↑w.N ^ A

@Calculator.GroupPrice.savings : ∀ {w g : ℝ},
  3.2655 ≤ g → Calculator.GroupPrice.rebate w ≤ max 0 (g - 2 / Calculator.GroupPrice.depth w)

@Calculator.GroupPrice.selected : ∀ {x : Calculator.Cone.V 3},
  0 < Calculator.GroupPrice.chosen x →
    ∃ i ≤ 3,
      0 < Calculator.GroupPrice.slope (Calculator.GroupPrice.eval (Calculator.GroupPrice.group i) x) ∧
        2 / Calculator.GroupPrice.depth (Calculator.GroupPrice.eval (Calculator.GroupPrice.group i) x) ≤
          Calculator.TwinCharge.li - Calculator.GroupPrice.chosen x

@Calculator.GroupPrice.packed : ∀ {w u z r : ℝ} {L : List ℝ},
  0 < Calculator.GroupPrice.slope w →
    0 < z →
      z ≤ 1 / 100000 →
        w ≤ u →
          u ≤ w + z / 2 →
            Calculator.Switching.Squares L (Calculator.GroupPrice.depth w - 4 * z) →
              0 ≤ r → r ≤ z / 2 → Calculator.Switching.CanUse (r :: L) u (z / 40)

@Calculator.GroupPrice.Fits.lower : ∀ {g : Calculator.GroupPrice.Tag} {t : Calculator.GroupPrice.Tet},
  Calculator.GroupPrice.Fits g t →
    ↑t.amount / 10 ^ 14 ≤ ∫ (y : Calculator.Cone.V 3) in Calculator.Cone.cell t.chart, Calculator.GroupPrice.price y

@Calculator.GroupPrice.Tree.safe : ∀ {g : Calculator.GroupPrice.Tag} {t : Calculator.GroupPrice.Tree},
  Calculator.GroupPrice.Tree.check g t = true →
    MeasurableSet t.cells ∧
      t.cells ⊆ g.chamber ∧ ↑t.amount / 10 ^ 14 ≤ ∫ (x : Calculator.Cone.V 3) in t.cells, Calculator.GroupPrice.price x

@Calculator.GroupPrice.certify : ∀ {a ct : ℕ} {t : Calculator.GroupPrice.Tree} {g : Calculator.GroupPrice.Tag},
  Calculator.GroupPrice.Tree.check g t = true ∧ t.count = ct ∧ t.amount * g.mult = a →
    ↑a / 10 ^ 14 ≤ Calculator.GroupPrice.charge g

Calculator.GroupPrice.earned : 331179270298 / 10 ^ 14 ≤ Calculator.GroupPrice.total

Calculator.GroupPrice.separated : List.Pairwise (fun i j => Disjoint i.chamber j.chamber) Calculator.GroupPrice.tags

Calculator.GroupPrice.size : Calculator.GroupPrice.tree02101.count + Calculator.GroupPrice.tree11101.count +
                Calculator.GroupPrice.tree10201.count +
              Calculator.GroupPrice.tree01201.count +
            Calculator.GroupPrice.tree03001.count +
          Calculator.GroupPrice.tree10111.count +
        Calculator.GroupPrice.tree02011.count +
      Calculator.GroupPrice.tree11011.count +
    Calculator.GroupPrice.tree01111.count =
  453

Calculator.GroupPrice.valid02101 : Calculator.GroupPrice.Tree.check Calculator.GroupPrice.tag02101
      Calculator.GroupPrice.tree02101 =
    true ∧
  Calculator.GroupPrice.tree02101.count = 79 ∧
    Calculator.GroupPrice.tree02101.amount * Calculator.GroupPrice.tag02101.mult = 103573385314

Calculator.GroupPrice.valid11101 : Calculator.GroupPrice.Tree.check Calculator.GroupPrice.tag11101
      Calculator.GroupPrice.tree11101 =
    true ∧
  Calculator.GroupPrice.tree11101.count = 58 ∧
    Calculator.GroupPrice.tree11101.amount * Calculator.GroupPrice.tag11101.mult = 73756348832

Calculator.GroupPrice.valid10201 : Calculator.GroupPrice.Tree.check Calculator.GroupPrice.tag10201
      Calculator.GroupPrice.tree10201 =
    true ∧
  Calculator.GroupPrice.tree10201.count = 103 ∧
    Calculator.GroupPrice.tree10201.amount * Calculator.GroupPrice.tag10201.mult = 61207889880

Calculator.GroupPrice.valid01201 : Calculator.GroupPrice.Tree.check Calculator.GroupPrice.tag01201
      Calculator.GroupPrice.tree01201 =
    true ∧
  Calculator.GroupPrice.tree01201.count = 45 ∧
    Calculator.GroupPrice.tree01201.amount * Calculator.GroupPrice.tag01201.mult = 32931231632

Calculator.GroupPrice.valid03001 : Calculator.GroupPrice.Tree.check Calculator.GroupPrice.tag03001
      Calculator.GroupPrice.tree03001 =
    true ∧
  Calculator.GroupPrice.tree03001.count = 42 ∧
    Calculator.GroupPrice.tree03001.amount * Calculator.GroupPrice.tag03001.mult = 24157864328

Calculator.GroupPrice.valid10111 : Calculator.GroupPrice.Tree.check Calculator.GroupPrice.tag10111
      Calculator.GroupPrice.tree10111 =
    true ∧
  Calculator.GroupPrice.tree10111.count = 47 ∧
    Calculator.GroupPrice.tree10111.amount * Calculator.GroupPrice.tag10111.mult = 17880114048

Calculator.GroupPrice.valid02011 : Calculator.GroupPrice.Tree.check Calculator.GroupPrice.tag02011
      Calculator.GroupPrice.tree02011 =
    true ∧
  Calculator.GroupPrice.tree02011.count = 40 ∧
    Calculator.GroupPrice.tree02011.amount * Calculator.GroupPrice.tag02011.mult = 10819529691

Calculator.GroupPrice.valid11011 : Calculator.GroupPrice.Tree.check Calculator.GroupPrice.tag11011
      Calculator.GroupPrice.tree11011 =
    true ∧
  Calculator.GroupPrice.tree11011.count = 21 ∧
    Calculator.GroupPrice.tree11011.amount * Calculator.GroupPrice.tag11011.mult = 6164821413

Calculator.GroupPrice.valid01111 : Calculator.GroupPrice.Tree.check Calculator.GroupPrice.tag01111
      Calculator.GroupPrice.tree01111 =
    true ∧
  Calculator.GroupPrice.tree01111.count = 18 ∧
    Calculator.GroupPrice.tree01111.amount * Calculator.GroupPrice.tag01111.mult = 688085160

Calculator.GroupPrice.items : PrimeWindows.PairBand.PairSieve →
  Calculator.GroupPrice.repairBill → Calculator.GroupPrice.bill

Calculator.GroupPrice.group_discount : Calculator.TwinCharge.li * Calculator.TwinCharge.mass -
    Calculator.GroupPrice.total <
  PrimeWindows.Benchmark.SieveDigits.K * Calculator.TwinCharge.mass - 38e-5

Calculator.GroupPrice.upper : Calculator.TwinCharge.Alternative.first →
  Calculator.TwinCharge.Alternative.extra →
    Calculator.GroupPrice.bill → PrimeWindows.Benchmark.CountLimit Calculator.GroupPrice.newRate

Calculator.GroupPrice.rebate_line : PrimeWindows.Benchmark.Overlap.cap Calculator.TwinCharge.li
      (PrimeWindows.PairBand.saving + Calculator.DoubleSieve.credit) -
    Calculator.GroupPrice.total / 5 <
  Calculator.GroupPrice.newRate

@Calculator.GroupPrice.combine : ∀ {d f c : ℝ},
  Calculator.TwinCharge.up Calculator.Switching.signed20 f →
    Calculator.TwinCharge.up Calculator.Switching.new20 c →
      f + c ≤ Calculator.GroupPrice.basePrice - Calculator.GroupPrice.total - 2 * d → Calculator.GroupPrice.budgetAt d

@Calculator.GroupPrice.pool : ∀ {d : ℝ},
  Calculator.GroupPrice.budgetAt d →
    PrimeWindows.Benchmark.CountLimit
      (PrimeWindows.Benchmark.Overlap.cap Calculator.TwinCharge.li (PrimeWindows.PairBand.saving + d) -
        Calculator.GroupPrice.total / 5)

@Calculator.GroupPrice.limit : ∀ {t d : ℝ},
  Calculator.GroupPrice.budgetAt d → 3.185724292952299 - 2 * d / 5 ≤ t → PrimeWindows.Benchmark.CountLimit t

Calculator.GroupPrice.simple : Calculator.TwinCharge.prior →
  Calculator.TwinCharge.removed → Calculator.GroupPrice.bill → PrimeWindows.Benchmark.CountLimit 3.185724292952299

Calculator.GroupPrice.undercount : Calculator.GroupPrice.budgetAt (-3260986192525e-16) →
  PrimeWindows.Benchmark.CountLimit 3.1858547324

Calculator.GroupPrice.linked : Calculator.TwinCharge.Alternative.first →
  Calculator.TwinCharge.Alternative.extra →
    Calculator.GroupPrice.bill →
      PrimeWindows.Benchmark.LargePool 1.288402127014254 →
        PrimeWindows.Benchmark.StripPrice 3 4 PrimeWindows.Benchmark.SieveDigits.K →
          PrimeWindows.Benchmark.StripPrice 3372 5000 PrimeWindows.Benchmark.SieveDigits.K →
            PrimeWindows.Benchmark.CountLimit Calculator.GroupPrice.newRate ∧
              PrimeWindows.Benchmark.SmallPool Calculator.Switching.Revised.rate ∧
                PrimeWindows.Benchmark.Supply 3372 5000 785298522992e-14

Calculator.GroupPrice.margin : Calculator.LateWindow.room 9 Calculator.GroupPrice.newRate
      Calculator.Switching.Revised.rate =
    -5996006498026e-15 ∧
  Calculator.LateWindow.room 10 Calculator.GroupPrice.newRate Calculator.Switching.Revised.rate = 0.347241801774671

Calculator.GroupPrice.reduced_ticks : ∀ (i : ℕ),
  0 < Calculator.LateWindow.room 9 (Calculator.GroupPrice.newRate - ↑i * 5e-4) Calculator.Switching.Revised.rate ↔
    12 ≤ i

Calculator.GroupPrice.reduced_finite_ticks : ∀ (i : ℕ),
  0 < Calculator.headroom 9 (Calculator.GroupPrice.newRate - ↑i * 5e-4) Calculator.Switching.Revised.rate ↔ 25 ≤ i

@Calculator.GroupPrice.integrate : ∀ {f : Calculator.Cone.V 3 → ℝ},
  Calculator.GroupPrice.charges f →
    ∀ (g : Calculator.GroupPrice.Tag),
      (∫ (x : Calculator.Cone.V 3) in g.chamber, f x / Calculator.GroupPrice.weightAt x) +
          ∫ (x : Calculator.Cone.V 3) in g.chamber, Calculator.GroupPrice.price x ≤
        Calculator.TwinCharge.li * ∫ (x : Calculator.Cone.V 3) in g.chamber, 1 / Calculator.GroupPrice.weightAt x

@Calculator.GroupPrice.sum_prices : ∀ {f : Calculator.Cone.V 3 → ℝ},
  Calculator.GroupPrice.charges f →
    ∀ (ts : List Calculator.GroupPrice.Tag),
      Calculator.GroupPrice.cumulative f ts + (List.map Calculator.GroupPrice.charge ts).sum ≤
        Calculator.TwinCharge.li * Calculator.GroupPrice.cumulative (fun x => 1) ts

@Calculator.GroupPrice.expense : ∀ {f : Calculator.Cone.V 3 → ℝ} {m : ℝ},
  Calculator.GroupPrice.purchased f m →
    Calculator.TwinCharge.li * m + Calculator.GroupPrice.cumulative f Calculator.GroupPrice.tags ≤
      Calculator.TwinCharge.li * Calculator.TwinCharge.mass - Calculator.GroupPrice.total

@Calculator.GroupPrice.paid : ∀ {f : Calculator.Cone.V 3 → ℝ} {m : ℝ},
  Calculator.GroupPrice.purchased f m → Calculator.GroupPrice.repairBill

@Calculator.GroupPrice.both_rates : ∀ {f : Calculator.Cone.V 3 → ℝ} {m : ℝ},
  Calculator.GroupPrice.purchased f m →
    PrimeWindows.PairBand.PairSieve →
      (Calculator.TwinCharge.prior →
          Calculator.TwinCharge.removed → PrimeWindows.Benchmark.CountLimit 3.185724292952299) ∧
        (Calculator.TwinCharge.Alternative.first →
          Calculator.TwinCharge.Alternative.extra → PrimeWindows.Benchmark.CountLimit 3.185136280952299)

Calculator.Branch.first : ∀ (r : Calculator.Branch.Rule) (g : ℕ → ℝ) (u : Bool) (a s : List ℕ),
  Calculator.Branch.walk r g u a s =
    Calculator.Branch.live g s +
      if u = true then Calculator.Branch.exits r g u a s else -Calculator.Branch.exits r g u a s

@Calculator.Branch.sandwich : ∀ {g : ℕ → ℝ} (r : Calculator.Branch.Rule),
  Calculator.Branch.Good g →
    ∀ (a s : List ℕ),
      Calculator.Branch.walk r g false a s ≤ Calculator.Branch.live g s ∧
        Calculator.Branch.live g s ≤ Calculator.Branch.walk r g true a s

Calculator.Branch.split_off : ∀ (r : ℕ → Calculator.Branch.Rule) (g : ℕ → ℝ) (a b : List ℕ),
  Calculator.Branch.live g b =
    Calculator.Branch.live g (a ++ b) + Calculator.Branch.refund r g b a + Calculator.Branch.residue r g b a

Calculator.Branch.Tree.slack : ∀ (t : Calculator.Branch.Tree) (g : ℕ → ℝ),
  t.net g =
    Calculator.Branch.live g t.all + Calculator.Branch.exits t.upper g true [] t.base +
        (Calculator.Branch.live g t.base - Calculator.Branch.live g (t.bridge ++ t.base)) +
      Calculator.Branch.residue t.lower g (t.bridge ++ t.base) t.top

@Calculator.Branch.Tree.high : ∀ {g : ℕ → ℝ} (t : Calculator.Branch.Tree),
  Calculator.Branch.Good g → Calculator.Branch.live g t.all ≤ t.net g

@Calculator.Branch.Mask.ratio : ∀ {h g d : ℕ → ℝ},
  Calculator.Branch.Mask h g d → ∀ (t : Calculator.Branch.Tree), Calculator.Branch.live d t.all * t.net h ≤ t.net g

Calculator.Branch.Tree.coprime : ∀ (t : Calculator.Branch.Tree) (m : ℕ),
  Calculator.Branch.live (Calculator.Branch.miss m) t.all * t.net (Calculator.Branch.primeMean m) ≤
    t.net Calculator.Branch.density

Calculator.Branch.Tree.penalty : ∀ (t : Calculator.Branch.Tree),
  t.all.Nodup →
    (∀ p ∈ t.all, Nat.Prime p) →
      ∀ {r m n : ℕ},
        0 < m →
          1 < r →
            r ≤ m.minFac →
              m.primeFactors.card ≤ n →
                (1 - ↑n / (↑r - 1)) * t.net (Calculator.Branch.primeMean m) ≤ t.net Calculator.Branch.density

@Calculator.Branch.few : ∀ {x n : ℕ}, 2 < x → n ≤ x → Calculator.Branch.Raw x n → (n + 2).primeFactors.card ≤ 12

@Calculator.Branch.dominate : ∀ {t : Calculator.Branch.Tree} {n : ℕ},
  Calculator.Branch.Valid n t → Calculator.Switching.primeTest n ≤ t.net (Calculator.Branch.hit n)

@Calculator.Branch.drift : ∀ {x n j : ℕ} {t : Calculator.Branch.Tree} {ε : ℝ},
  2 < x →
    n ≤ x →
      Calculator.Branch.Raw x n →
        Calculator.Branch.Valid n t →
          0 < ε →
            0 < j →
              (j + 1) ^ 12 < x →
                12 * (1 + ε) ≤ ε * ↑j →
                  t.net (Calculator.Branch.primeMean (n + 2)) ≤ (1 + ε) * t.net Calculator.Branch.density

@Calculator.Branch.uniform : ∀ {ε : ℝ},
  0 < ε →
    ∀ᶠ (x : ℕ) in Filter.atTop,
      ∀ n ≤ x,
        Calculator.Branch.Raw x n →
          ∀ (t : Calculator.Branch.Tree),
            Calculator.Branch.Valid n t →
              t.net (Calculator.Branch.primeMean (n + 2)) ≤ (1 + ε) * t.net Calculator.Branch.density

@Calculator.Branch.Task.bound : ∀ {ε : ℝ},
  0 < ε →
    ∀ᶠ (x : ℕ) in Filter.atTop,
      ∀ (a : Calculator.Branch.Task) (t : ℕ → Calculator.Branch.Tree),
        a.suitable x t → a.cost x ≤ (1 + ε) * a.mean x t + a.bias x t

Calculator.Branch.clipped_eq : ∀ (a : Calculator.Switching.Choice) (x : ℕ),
  (Calculator.Branch.clipped a).cost x = Calculator.Switching.due a x

@Calculator.Branch.raw : ∀ {x n : ℕ} (a : Calculator.Switching.Demand),
  1 < x → 0 < Calculator.Switching.billAt a x n → Calculator.Branch.Raw x n

Calculator.Branch.charge_eq : ∀ (a : Calculator.Switching.Demand) (x : ℕ),
  (Calculator.Branch.charge a).cost x = Calculator.Switching.actual x a

Calculator.Branch.bound_boxes : Calculator.Switching.AP →
  ∀ {ε : ℝ},
    0 < ε →
      ∀ (B : ℕ),
        ∀ᶠ (x : ℕ) in Filter.atTop,
          ∀ (l : Calculator.Switching.FeePlan x),
            l.valid ε → l.totalAt Calculator.Switching.delta ≤ l.cost / Real.log ↑x ^ B

Calculator.Branch.from_tree : Calculator.Switching.AP →
  ∀ {a : Calculator.Branch.Task} {c : ℝ}, Calculator.Branch.Price a c → Calculator.TwinCharge.up a.cost c

Calculator.Branch.triples : Calculator.Switching.AP →
  Calculator.Branch.costs → PrimeWindows.Triple.Cost PrimeWindows.Benchmark.SieveDigits.K Calculator.ChenCharge.denseJ

Calculator.Branch.pairs : Calculator.Switching.AP →
  Calculator.Branch.Price (Calculator.Branch.charge Calculator.Switching.Demand.moved)
      (Calculator.TwinCharge.li * Calculator.TwinCharge.mass - Calculator.GroupPrice.total) →
    Calculator.GroupPrice.repairBill

Calculator.Branch.joint : Calculator.Switching.AP →
  Calculator.Branch.Price (Calculator.Branch.clipped Calculator.Switching.Choice.upper)
      (Calculator.Switching.priceNew Calculator.TwinCharge.li - Calculator.GroupPrice.total) →
    Calculator.Branch.Price (Calculator.Branch.clipped Calculator.Switching.Choice.lower) Calculator.Switching.bill21 →
      Calculator.ChenCharge.low Calculator.ChenCharge.marked 10.59552783 →
        (Calculator.TwinCharge.prior →
            Calculator.TwinCharge.removed → PrimeWindows.Benchmark.CountLimit 3.185724292952299) ∧
          (Calculator.TwinCharge.Alternative.first →
              Calculator.TwinCharge.Alternative.extra → PrimeWindows.Benchmark.CountLimit 3.185136280952299) ∧
            PrimeWindows.Benchmark.LargePool 1.288402127014254

@Calculator.Branch.applied : ∀ {g f : ℕ → ℝ} (r : Calculator.Branch.Rule) (u : Bool) (a s : List ℕ),
  Calculator.Branch.Links g f s →
    s.Nodup → (∀ p ∈ s, Nat.Prime p) → Calculator.Branch.block r u a f s = f 1 * Calculator.Branch.walk r g u a s

@Calculator.Branch.shifted : ∀ {g f : ℕ → ℝ} (r : ℕ → Calculator.Branch.Rule) (b s : List ℕ),
  Calculator.Branch.Links g f (s ++ b) →
    (s ++ b).Nodup →
      (∀ p ∈ s ++ b, Nat.Prime p) → Calculator.Branch.offsets r f b s = f 1 * Calculator.Branch.refund r g b s

@Calculator.Branch.point : ∀ {n : ℕ} {t : Calculator.Branch.Tree},
  Calculator.Branch.Valid n t →
    t.net (Calculator.Branch.hit n) - t.net (Calculator.Branch.primeMean (n + 2)) =
      t.run fun d => Calculator.Switching.countResidue (n + 2) d - Calculator.Switching.expected (n + 2) d

Calculator.Branch.Sieve.clean : ∀ (s : Calculator.Branch.Sieve) (n : ℕ), Calculator.Branch.Valid n (s.generate n)

Calculator.Branch.error_eq : ∀ (a : Calculator.Branch.Task) (x : ℕ) (q : ℕ → Calculator.Branch.Sieve),
  (a.bias x fun n => (q n).generate n) =
    Calculator.Branch.expression a x q fun m d =>
      Calculator.Switching.countResidue m d - Calculator.Switching.expected m d

@Calculator.Branch.no_boundary : ∀ {a : Calculator.Branch.Task} {x : ℕ} {q : ℕ → Calculator.Branch.Sieve}
  {l : Calculator.Switching.FeePlan x},
  Calculator.Branch.Exact a x q l → Calculator.Branch.boundary a x (fun n => (q n).generate n) l = 0

Calculator.Branch.both : Calculator.Switching.AP →
  Calculator.Branch.Costs (Calculator.Branch.clipped Calculator.Switching.Choice.upper)
      (Calculator.Switching.priceNew Calculator.TwinCharge.li - Calculator.GroupPrice.total) →
    Calculator.Branch.Costs (Calculator.Branch.clipped Calculator.Switching.Choice.lower) Calculator.Switching.bill21 →
      Calculator.ChenCharge.low Calculator.ChenCharge.marked 10.59552783 →
        (Calculator.TwinCharge.prior →
            Calculator.TwinCharge.removed → PrimeWindows.Benchmark.CountLimit 3.185724292952299) ∧
          (Calculator.TwinCharge.Alternative.first →
              Calculator.TwinCharge.Alternative.extra → PrimeWindows.Benchmark.CountLimit 3.185136280952299) ∧
            PrimeWindows.Benchmark.LargePool 1.288402127014254

Calculator.BenchSignals.carried : Calculator.BenchSignals.missingAtNine (Calculator.BenchSignals.groupCredit 147003e-8)
      Calculator.GroupPrice.Bonus.strong =
    4235684386177e-15 ∧
  Calculator.BenchSignals.missingAtNine (Calculator.BenchSignals.groupCredit 147003e-8)
      Calculator.GroupPrice.Bonus.light =
    7788332534977e-15

Calculator.BenchSignals.inputs_live : Calculator.BenchSignals.directTripleCredit ≤
    PrimeWindows.Regions.SinglePrice.saving ∧
  Calculator.BenchSignals.bothSixCredits ≤ Calculator.Switching.More.credit

Calculator.BenchSignals.displayed : 1.288202979676815 ≤
    Calculator.BenchSignals.fullPool PrimeWindows.Benchmark.SieveDigits.K Calculator.BenchSignals.bothSixCredits
      Calculator.BenchSignals.directTripleCredit ∧
  Calculator.BenchSignals.fullPool PrimeWindows.Benchmark.SieveDigits.K Calculator.BenchSignals.bothSixCredits
        Calculator.BenchSignals.directTripleCredit <
      1.288202979676816 ∧
    1.288597718360015 ≤
        Calculator.BenchSignals.fullPool PrimeWindows.Benchmark.SieveDigits.K Calculator.BenchSignals.bothSixCredits
          Calculator.ChenCharge.denseJ ∧
      Calculator.BenchSignals.fullPool PrimeWindows.Benchmark.SieveDigits.K Calculator.BenchSignals.bothSixCredits
          Calculator.ChenCharge.denseJ <
        1.288597718360016
```

### E21

The direct calculation gives 1.288202979676815 using only prime neighbors for the triple estimate. With the further subtraction it gives 1.288597718360015. Both require the signed estimates, the single-divisor estimate, the price of the remaining products after the enlarged cancellation, and their respective triple estimates. The two integral bounds and finite nonduplication are proved.

```lean
Calculator.SharpRows.room : 4 * 1.288268806639959 <
  PrimeWindows.Benchmark.Marked.rest + Calculator.SharpRows.C - Calculator.SharpRows.onePrice -
    (PrimeWindows.Benchmark.SieveDigits.K * PrimeWindows.Triple.total - Calculator.SharpRows.J)

@Calculator.SharpRows.result : ∀ {res : ℕ → ℝ},
  PrimeWindows.Benchmark.Overlap.Before res →
    PrimeWindows.Benchmark.Overlap.After res Calculator.SharpRows.C →
      Calculator.SharpRows.Ordinary →
        PrimeWindows.Triple.Cost PrimeWindows.Benchmark.SieveDigits.K Calculator.SharpRows.J →
          PrimeWindows.Benchmark.LargePool 1.288268806639959

@Calculator.LiveValues.joint : ∀ {res : ℕ → ℝ},
  PrimeWindows.Benchmark.Overlap.Before res →
    PrimeWindows.Benchmark.Overlap.After res Calculator.LiveValues.liveC →
      Calculator.SharpRows.Ordinary →
        PrimeWindows.Triple.Cost PrimeWindows.Benchmark.SieveDigits.K Calculator.LiveValues.liveJ →
          PrimeWindows.Benchmark.StripPrice 3 4 PrimeWindows.Benchmark.SieveDigits.K →
            PrimeWindows.Benchmark.StripPrice 3372 5000 PrimeWindows.Benchmark.SieveDigits.K →
              PrimeWindows.Benchmark.LargePool 1.288268806639960 ∧
                PrimeWindows.Benchmark.SmallPool 0.35310448789840 ∧
                  PrimeWindows.Benchmark.Supply 3372 5000 771966485563e-14

@Calculator.LiveValues.parametric : ∀ {res : ℕ → ℝ} {k c j l : ℝ},
  PrimeWindows.Benchmark.Overlap.Before res →
    PrimeWindows.Benchmark.Overlap.After res c →
      Calculator.SharpRows.Ordinary →
        PrimeWindows.Triple.Cost k j →
          0 ≤ k → l ≤ Calculator.LiveValues.livePool k c j → PrimeWindows.Benchmark.LargePool l

Calculator.ChenCharge.pool : ∀ (x p : ℕ),
  Calculator.ChenCharge.positive x p - Calculator.ChenCharge.residual x p =
    min (Calculator.ChenCharge.positive x p) (Calculator.ChenCharge.deficit x p + ↑(Calculator.ChenCharge.j x p))

@Calculator.ChenCharge.least : ∀ {x p : ℕ},
  2 ≤ Calculator.ChenCharge.k x p →
    ∀ (v : ℝ),
      Calculator.ChenCharge.residual x p ≤ v ↔
        0 ≤ v ∧ Calculator.ChenCharge.weight x p ≤ ↑(Calculator.ChenCharge.j x p) + v

Calculator.ChenCharge.Saving.strict : Calculator.ChenCharge.Saving.p ∈
    Calculator.ChenCharge.supp Calculator.ChenCharge.Saving.x ∧
  Calculator.ChenCharge.k Calculator.ChenCharge.Saving.x Calculator.ChenCharge.Saving.p = 3 ∧
    Calculator.ChenCharge.j Calculator.ChenCharge.Saving.x Calculator.ChenCharge.Saving.p = 0 ∧
      Calculator.ChenCharge.positive Calculator.ChenCharge.Saving.x Calculator.ChenCharge.Saving.p = 2 ∧
        Calculator.ChenCharge.deficit Calculator.ChenCharge.Saving.x Calculator.ChenCharge.Saving.p = 2 ∧
          Calculator.ChenCharge.residual Calculator.ChenCharge.Saving.x Calculator.ChenCharge.Saving.p = 0

@Calculator.ChenCharge.pointwise : ∀ {x p : ℕ},
  p ∈ Calculator.ChenCharge.supp x →
    Calculator.ChenCharge.weight x p ≤
      Calculator.ChenCharge.pay x p + Calculator.ChenCharge.fee x p + ↑(Calculator.ChenCharge.j x p) +
        Calculator.ChenCharge.residual x p

Calculator.ChenCharge.finite : ∀ (x : ℕ),
  Calculator.ChenCharge.marked x ≤
    4 * PrimeWindows.Benchmark.chenCount x + PrimeWindows.Triple.charges x + PrimeWindows.Benchmark.Marked.singles x +
      Calculator.ChenCharge.extra x

Calculator.ChenCharge.decompose : ∀ (x : ℕ),
  Calculator.ChenCharge.marked x =
    3 * Calculator.ChenCharge.S1 x + Calculator.ChenCharge.S2 x + Calculator.ChenCharge.S3 x +
          Calculator.ChenCharge.S45 x -
        2 * Calculator.ChenCharge.S67 x -
      Calculator.ChenCharge.S15 x

Calculator.ChenCharge.all_three : Calculator.ChenCharge.Rows →
  PrimeWindows.Benchmark.Overlap.After Calculator.ChenCharge.extra Calculator.LiveValues.liveC →
    Calculator.SharpRows.Ordinary →
      PrimeWindows.Triple.Cost PrimeWindows.Benchmark.SieveDigits.K Calculator.LiveValues.liveJ →
        PrimeWindows.Benchmark.StripPrice 3 4 PrimeWindows.Benchmark.SieveDigits.K →
          PrimeWindows.Benchmark.StripPrice 3372 5000 PrimeWindows.Benchmark.SieveDigits.K →
            PrimeWindows.Benchmark.LargePool 1.288268806639960 ∧
              PrimeWindows.Benchmark.SmallPool 0.35310448789840 ∧
                PrimeWindows.Benchmark.Supply 3372 5000 771966485563e-14

Calculator.ChenCharge.shape : Calculator.ChenCharge.region Calculator.LiveValues.liveC ≤ Calculator.ChenCharge.volume5

Calculator.ChenCharge.values : 3.242373213322401 <
    Calculator.ChenCharge.crossing PrimeWindows.Benchmark.SieveDigits.K Calculator.ChenCharge.denseJ ∧
  Calculator.ChenCharge.crossing PrimeWindows.Benchmark.SieveDigits.K Calculator.ChenCharge.denseJ < 3.242373213322402 ∧
    1.288370991895976 <
        Calculator.ChenCharge.guarantee PrimeWindows.Benchmark.SieveDigits.K Calculator.ChenCharge.denseJ
          Calculator.LiveValues.liveC ∧
      Calculator.ChenCharge.guarantee PrimeWindows.Benchmark.SieveDigits.K Calculator.ChenCharge.denseJ
            Calculator.LiveValues.liveC <
          1.288370991895977 ∧
        1.288381841681234 <
            Calculator.ChenCharge.priced PrimeWindows.Benchmark.SieveDigits.K Calculator.ChenCharge.denseJ
              Calculator.LiveValues.liveC ∧
          Calculator.ChenCharge.priced PrimeWindows.Benchmark.SieveDigits.K Calculator.ChenCharge.denseJ
              Calculator.LiveValues.liveC <
            1.288381841681235

@Calculator.ChenCharge.envelope : ∀ {g : ℝ},
  Calculator.ChenCharge.Inputs g →
    (g ≤ Calculator.ChenCharge.crossing PrimeWindows.Benchmark.SieveDigits.K Calculator.ChenCharge.denseJ →
        PrimeWindows.Triple.Cost g 0) →
      PrimeWindows.Benchmark.LargePool 1.288370991895976

Calculator.ChenCharge.grid_certificate : Calculator.ChenCharge.denseJ ≤ PrimeWindows.Regions.UnionPrice.saving

@Calculator.ChenCharge.route : ∀ {g : ℝ},
  Calculator.ChenCharge.Rows →
    Calculator.SharpRows.Ordinary →
      0 ≤ g →
        PrimeWindows.Benchmark.Overlap.After Calculator.ChenCharge.extra (Calculator.ChenCharge.scaled g) →
          PrimeWindows.Triple.Price PrimeWindows.Triple.r12 PrimeWindows.Benchmark.SieveDigits.K
              (PrimeWindows.Regions.UnionPrice.deduction 420 1680 1680) →
            PrimeWindows.Triple.Price PrimeWindows.Triple.r13 PrimeWindows.Benchmark.SieveDigits.K
                (PrimeWindows.Regions.UnionPrice.deduction 700 1440 1440) →
              PrimeWindows.Triple.Price PrimeWindows.Triple.r14 PrimeWindows.Benchmark.SieveDigits.K
                  (PrimeWindows.Regions.UnionPrice.deduction 1440 1680 0) →
                (g ≤ Calculator.ChenCharge.crossing PrimeWindows.Benchmark.SieveDigits.K Calculator.ChenCharge.denseJ →
                    PrimeWindows.Triple.Cost g 0) →
                  PrimeWindows.Benchmark.StripPrice 3 4 (min g PrimeWindows.Benchmark.SieveDigits.K) →
                    PrimeWindows.Benchmark.StripPrice 3372 5000 (min g PrimeWindows.Benchmark.SieveDigits.K) →
                      PrimeWindows.Benchmark.LargePool 1.288370991895976 ∧
                        PrimeWindows.Benchmark.SmallPool 0.35321752293967 ∧
                          PrimeWindows.Benchmark.Supply 3372 5000 783269989690e-14

Calculator.ChenCharge.limits : 2619746520455e-14 < Calculator.ChenCharge.due ∧
  Calculator.ChenCharge.due < 2619746520456e-14 ∧
    1610478222415e-14 < Calculator.ChenCharge.due - Calculator.ChenCharge.denseJ ∧
      Calculator.ChenCharge.due - Calculator.ChenCharge.denseJ < 1610478222416e-14 ∧
        949263377945e-14 < Calculator.ChenCharge.due - Calculator.LiveValues.liveC ∧
          Calculator.ChenCharge.due - Calculator.LiveValues.liveC < 949263377946e-14

Calculator.ChenCharge.required : ∀ (c j : ℝ),
  1.2881656798 ≤ Calculator.LiveValues.livePool PrimeWindows.Benchmark.SieveDigits.K c j ↔
    Calculator.ChenCharge.due ≤ c + j

@Calculator.ChenCharge.bill_of_parts : ∀ {c j : ℝ},
  PrimeWindows.Benchmark.Overlap.After Calculator.ChenCharge.extra c →
    PrimeWindows.Triple.Cost PrimeWindows.Benchmark.SieveDigits.K j → Calculator.ChenCharge.enough (c + j)

@Calculator.ChenCharge.accept : ∀ {z : ℝ},
  Calculator.ChenCharge.Rows →
    Calculator.SharpRows.Ordinary →
      Calculator.ChenCharge.enough z →
        PrimeWindows.Benchmark.LargePool (Calculator.LiveValues.livePool PrimeWindows.Benchmark.SieveDigits.K z 0)

@Calculator.ChenCharge.restore : ∀ {z : ℝ},
  Calculator.ChenCharge.Rows →
    Calculator.SharpRows.Ordinary →
      Calculator.ChenCharge.enough z →
        Calculator.ChenCharge.due ≤ z →
          PrimeWindows.Benchmark.StripPrice 3 4 PrimeWindows.Benchmark.SieveDigits.K →
            PrimeWindows.Benchmark.StripPrice 3372 5000 PrimeWindows.Benchmark.SieveDigits.K →
              Calculator.ChenCharge.originals

Calculator.ChenCharge.recovery : Calculator.ChenCharge.Rows →
  Calculator.SharpRows.Ordinary →
    Calculator.ChenCharge.high Calculator.ChenCharge.extra 0.22986421777584 →
      PrimeWindows.Triple.Cost PrimeWindows.Benchmark.SieveDigits.K Calculator.ChenCharge.denseJ →
        PrimeWindows.Benchmark.StripPrice 3 4 PrimeWindows.Benchmark.SieveDigits.K →
          PrimeWindows.Benchmark.StripPrice 3372 5000 PrimeWindows.Benchmark.SieveDigits.K →
            Calculator.ChenCharge.originals

Calculator.ChenCharge.li_saving : 3.26565567 * Calculator.ChenCharge.region Calculator.LiveValues.liveC ≤
  Calculator.ChenCharge.scaled Calculator.TwinCharge.li

Calculator.ChenCharge.li_score : 1.288401377014254 ≤
  Calculator.LiveValues.livePool PrimeWindows.Benchmark.SieveDigits.K
    (Calculator.ChenCharge.scaled Calculator.TwinCharge.li) Calculator.ChenCharge.denseJ

Calculator.ChenCharge.li_pool : Calculator.ChenCharge.Rows →
  Calculator.SharpRows.Ordinary →
    PrimeWindows.Benchmark.Overlap.After Calculator.ChenCharge.extra
        (Calculator.ChenCharge.scaled Calculator.TwinCharge.li) →
      PrimeWindows.Triple.Cost PrimeWindows.Benchmark.SieveDigits.K Calculator.ChenCharge.denseJ →
        PrimeWindows.Benchmark.LargePool 1.288401377014254

Calculator.ChenCharge.shared : Calculator.ChenCharge.Rows →
  Calculator.SharpRows.Ordinary →
    PrimeWindows.Benchmark.Overlap.After Calculator.ChenCharge.extra
        (Calculator.ChenCharge.scaled Calculator.TwinCharge.li) →
      PrimeWindows.Triple.Cost PrimeWindows.Benchmark.SieveDigits.K Calculator.ChenCharge.denseJ →
        PrimeWindows.Benchmark.StripPrice 3 4 PrimeWindows.Benchmark.SieveDigits.K →
          PrimeWindows.Benchmark.StripPrice 3372 5000 PrimeWindows.Benchmark.SieveDigits.K →
            PrimeWindows.Benchmark.LargePool 1.288401377014254 ∧
              PrimeWindows.Benchmark.SmallPool 0.353237058272697 ∧
                PrimeWindows.Benchmark.Supply 3372 5000 785223522992e-14

Calculator.SharedWindow.rates : Calculator.SharedWindow.WindowInputs →
  PrimeWindows.Benchmark.CountLimit Calculator.SharedWindow.upperRate ∧
    PrimeWindows.Benchmark.SmallPool Calculator.SharedWindow.keptRate

Calculator.SharedWindow.room : Calculator.LateWindow.room 9 Calculator.SharedWindow.upperRate
      Calculator.SharedWindow.keptRate =
    -6665115038622e-15 ∧
  Calculator.LateWindow.room 10 Calculator.SharedWindow.upperRate Calculator.SharedWindow.keptRate = 0.346571943234075

Calculator.SharedWindow.joint : ∀ (u v r : ℝ),
  r < Calculator.LateWindow.room 9 (Calculator.SharedWindow.upperRate - u) (Calculator.SharedWindow.keptRate + v) ↔
    6665115038622e-15 + r < u + 9 * v

Calculator.SharedWindow.ticks : ∀ (i : ℕ),
  0 < Calculator.LateWindow.room 9 (Calculator.SharedWindow.upperRate - ↑i * 5e-4) Calculator.SharedWindow.keptRate ↔
    14 ≤ i

Calculator.SharedWindow.finite_ticks : ∀ (i : ℕ),
  0 < Calculator.headroom 9 (Calculator.SharedWindow.upperRate - ↑i * 5e-4) Calculator.SharedWindow.keptRate ↔ 26 ≤ i

Calculator.SharedWindow.ten : Calculator.SharedWindow.WindowInputs →
  ∀ {r g : ℝ},
    0 ≤ r →
      0 ≤ g →
        r + g < 0.346571943234075 →
          Calculator.Rejections 10 r →
            ∀ (B : ℕ),
              ∃ y > B,
                g * PrimeWindows.Benchmark.forecast y <
                  PrimeWindows.Benchmark.primeCount (10 * y) - PrimeWindows.Benchmark.primeCount y

Calculator.Switching.ranked : ∀ (A : Finset ℕ) (B : Finset (ℕ × ℕ)),
  (∀ b ∈ B, Calculator.Switching.Ordered b) →
    ∀ (f : ℕ → ℝ),
      ∑ r ∈ A, ∑ b ∈ B, f (r * b.1 * b.2) = ∑ r ∈ A, ∑ m ∈ Finset.image Calculator.Switching.compress B, f (r * m)

Calculator.Switching.unit_column : ∀ (B : Finset (ℕ × ℕ)),
  (∀ b ∈ B, Calculator.Switching.Ordered b) → ∀ (m : ℕ), {b ∈ B | Calculator.Switching.compress b = m}.card ≤ 1

Calculator.Switching.before_test : ∀ (w : PrimeWindows.Triple.Row) (x : ℕ),
  PrimeWindows.Triple.hits w x =
    ∑ p ∈ Calculator.Switching.pre w x, if Nat.Prime (Calculator.Switching.plus p - 2) then 1 else 0

Calculator.Switching.price21 : Calculator.Switching.AP →
  Calculator.Switching.Boxes21 →
    PrimeWindows.Triple.Cost PrimeWindows.Benchmark.SieveDigits.K Calculator.ChenCharge.denseJ

@Calculator.Switching.selected : ∀ {L V W : List ℝ} {a b c : ℝ},
  L.Perm (V ++ W) →
    Calculator.Switching.Squares W (a + c) → V.sum ≤ b → 0 ≤ a → 0 ≤ c → Calculator.Switching.Packed L a b c

@Calculator.Switching.delayed : ∀ {V W : List ℝ} {a b c s t : ℝ},
  0 ≤ t →
    Calculator.Switching.Squares (s :: (V ++ W)) (a + b + c) →
      s ≤ b →
        Calculator.Switching.Squares V (a + c) →
          (∀ x ∈ W, x ≤ t) → 0 ≤ a → 0 ≤ c → Calculator.Switching.Flex (s :: (V ++ W)) a b c t

@Calculator.Switching.fixed_branch : ∀ {L V W : List ℝ} {b u z e : ℝ},
  Calculator.Switching.Medium u z →
    1 / 2 ≤ e →
      e ≤ 5 / 8 →
        2 * e - 1 ≤ b →
          3 * b ≤ 2 - 2 * e →
            Calculator.Switching.Squares L (e - 2 * z) →
              L.Perm (V ++ W) →
                V.sum ≤ b → Calculator.Switching.Squares W (e - 2 * z - b) → Calculator.Switching.Fits L u z

@Calculator.Switching.delayed_branch : ∀ {V W : List ℝ} {s t u z e : ℝ},
  Calculator.Switching.Medium u z →
    1 / 2 ≤ e →
      0 ≤ t →
        8 * e + 3 * t ≤ 5 →
          Calculator.Switching.Squares (s :: (V ++ W)) (e - 2 * z) →
            s ≤ 2 * e - 1 →
              Calculator.Switching.Squares V (1 - e - 2 * z) →
                (∀ i ∈ W, i ≤ t) → Calculator.Switching.Fits (s :: (V ++ W)) u z

@Calculator.Switching.small_branch : ∀ {L : List ℝ} {u z : ℝ},
  Calculator.Switching.Medium u z → Calculator.Switching.Squares L (1 / 2 - 2 * z) → Calculator.Switching.Fits L u z

@Calculator.Switching.short_branch : ∀ {L : List ℝ} {u z : ℝ},
  Calculator.Switching.Medium u z → L.length ≤ 2 → (∀ s ∈ L, s ≤ 1 / 5 - z) → Calculator.Switching.Fits L u z

@Calculator.Switching.attach : ∀ {L : List ℝ} {u z r : ℝ},
  Calculator.Switching.Fits L u z → 0 ≤ r → r ≤ z / 2 → Calculator.Switching.CanUse (r :: L) u (z / 40)

@Calculator.Switching.pack : ∀ {L : List ℝ} {u z : ℝ},
  Calculator.Switching.Medium u z → Calculator.Switching.Atom z L → Calculator.Switching.Fits L u z

@Calculator.Switching.triple : ∀ {L : List ℝ} {s t u z r : ℝ},
  0 < z →
    z ≤ 1 / 100000 →
      1 / 12 ≤ u →
        u ≤ s →
          u ≤ t →
            u + s + t ≤ 1 + z →
              Calculator.Switching.Atom z L → 0 ≤ r → r ≤ z / 2 → Calculator.Switching.CanUse (r :: L) u (z / 40)

@Calculator.Switching.prepare : ∀ {x n r : ℕ} {L : List ℝ} {z v : ℝ} {a : Calculator.Switching.Demand},
  1 < x →
    Calculator.Switching.source x a n r →
      0 < z →
        z ≤ 1 / 100000 →
          PrimeWindows.Triple.size x r ≤ v ∧ v ≤ PrimeWindows.Triple.size x r + z / 2 →
            ∀ {b : ℝ},
              Calculator.Switching.Atom z L →
                0 ≤ b → b ≤ z / 2 → Nat.Prime r ∧ r ∣ n + 2 ∧ Calculator.Switching.CanUse (b :: L) v (z / 40)

Calculator.Switching.evaluated : ∀ (x : ℕ) (a : Calculator.Switching.Demand),
  Calculator.Switching.actual x a = Calculator.Switching.countTest x a Calculator.Switching.primeTest

Calculator.Switching.majorant : ∀ (x : ℕ) (a : Calculator.Switching.Demand) (b : ℕ),
  Calculator.Switching.actual x a ≤ Calculator.Switching.countTest x a (Calculator.Switching.filterAt b)

Calculator.Switching.separate : ∀ (k : Calculator.Switching.Kernel),
  Calculator.Switching.sweep k Calculator.Switching.countResidue =
    Calculator.Switching.sweep k Calculator.Switching.expected + Calculator.Switching.delta k

Calculator.Switching.decomposition : ∀ (a : Calculator.Switching.Demand) (f : ℕ → ℝ) (x : ℕ) (V : Finset ℕ),
  Finset.Icc 0 x ⊆ V → ∑ n ∈ V, Calculator.Switching.billAt a x n * f n = Calculator.Switching.countTest x a f

@Calculator.Switching.pointwise : ∀ {x : ℕ} {a : Calculator.Switching.Demand} (l : Calculator.Switching.Ledger a x),
  Calculator.Switching.actual x a ≤
    ∑ n ∈ l.pages, l.tail n + l.applyTo fun k => Calculator.Switching.sweep k Calculator.Switching.countResidue

@Calculator.Switching.Job.available : ∀ {x : ℕ} {z : ℝ} {a : Calculator.Switching.Demand}
  (j : Calculator.Switching.Job a x z), Nonempty (Calculator.Switching.Plan j)

@Calculator.Switching.uniform : ∀ {z : ℝ},
  Calculator.Switching.AP →
    0 < z →
      ∀ (B : ℕ),
        ∃ N,
          ∀ {x : ℕ} {a : Calculator.Switching.Demand} (l : Calculator.Switching.Ledger a x),
            l.valid z N → Calculator.Switching.actual x a ≤ l.principal + l.reserve B

@Calculator.Switching.from_budget : ∀ {a : Calculator.Switching.Demand},
  Calculator.Switching.AP →
    ∀ {c : ℝ},
      Calculator.Switching.Affordable a c → Calculator.TwinCharge.up (fun x => Calculator.Switching.actual x a) c

Calculator.Switching.together : Calculator.Switching.AP →
  Calculator.Switching.Boxes20 →
    Calculator.Switching.Boxes21 →
      Calculator.TwinCharge.Alternative.first →
        Calculator.TwinCharge.Alternative.extra →
          PrimeWindows.PairBand.PairSieve →
            Calculator.ChenCharge.Rows →
              Calculator.SharpRows.Ordinary →
                PrimeWindows.Benchmark.Overlap.After Calculator.ChenCharge.extra
                    (Calculator.ChenCharge.scaled Calculator.TwinCharge.li) →
                  PrimeWindows.Benchmark.StripPrice 3 4 PrimeWindows.Benchmark.SieveDigits.K →
                    PrimeWindows.Benchmark.StripPrice 3372 5000 PrimeWindows.Benchmark.SieveDigits.K →
                      PrimeWindows.Benchmark.CountLimit Calculator.Switching.base20 ∧
                        PrimeWindows.Benchmark.LargePool 1.288401377014254 ∧
                          PrimeWindows.Benchmark.SmallPool 0.353237058272697 ∧
                            PrimeWindows.Benchmark.Supply 3372 5000 785223522992e-14

Calculator.Switching.margin : Calculator.LateWindow.room 9 Calculator.Switching.base20
      Calculator.SharedWindow.keptRate =
    -6080047329501282e-18 ∧
  Calculator.LateWindow.room 10 Calculator.Switching.base20 Calculator.SharedWindow.keptRate = 0.347157010943195718

Calculator.Switching.joint : ∀ (u v r : ℝ),
  r < Calculator.LateWindow.room 9 (Calculator.Switching.base20 - u) (Calculator.SharedWindow.keptRate + v) ↔
    6080047329501282e-18 + r < u + 9 * v

Calculator.Switching.ticks : ∀ (i : ℕ),
  0 < Calculator.LateWindow.room 9 (Calculator.Switching.base20 - ↑i * 5e-4) Calculator.SharedWindow.keptRate ↔ 13 ≤ i

Calculator.Switching.finite_ticks : ∀ (i : ℕ),
  0 < Calculator.headroom 9 (Calculator.Switching.base20 - ↑i * 5e-4) Calculator.SharedWindow.keptRate ↔ 25 ≤ i

@Calculator.Switching.small_boxes : ∀ {k : Calculator.Switching.Kernel} {ε : ℝ},
  0 ≤ ε → Calculator.Switching.Testable k ε → |Calculator.Switching.delta k| ≤ 4 * ↑k.y ^ 2

Calculator.Switching.reserve_scale : ∀ (b : ℕ), ∀ᶠ (x : ℕ) in Filter.atTop, 16 * Real.log ↑x ^ (b * 2) ≤ ↑x

@Calculator.Switching.low_scale : ∀ {x : ℕ} {k : Calculator.Switching.Kernel} {ε : ℝ} {b : ℕ},
  0 < ε →
    Calculator.Switching.Testable k ε →
      1 < x →
        16 * Real.log ↑x ^ (b * 2) ≤ ↑x → k.y ^ 4 ≤ x → |Calculator.Switching.delta k| ≤ (↑x + ↑k.y) / Real.log ↑x ^ b

@Calculator.Switching.high_scale : ∀ {x : ℕ} {k : Calculator.Switching.Kernel} {b : ℕ},
  1 < x →
    1 < k.y →
      |Calculator.Switching.delta k| ≤ Calculator.Switching.envelope k.y (b + 1) →
        4 * 4 ^ b ≤ Real.log ↑x → x ≤ k.y ^ 4 → |Calculator.Switching.delta k| ≤ (↑x + ↑k.y) / Real.log ↑x ^ b

Calculator.Switching.all_scales : Calculator.Switching.AP →
  ∀ {ε : ℝ},
    0 < ε →
      ∀ (B : ℕ),
        ∀ᶠ (x : ℕ) in Filter.atTop,
          ∀ (k : Calculator.Switching.Kernel),
            Calculator.Switching.Testable k ε → |Calculator.Switching.delta k| ≤ (↑x + ↑k.y) / Real.log ↑x ^ B

@Calculator.Switching.no_cutoff : ∀ {z : ℝ},
  Calculator.Switching.AP →
    0 < z →
      ∀ (B : ℕ),
        ∀ᶠ (x : ℕ) in Filter.atTop,
          ∀ {a : Calculator.Switching.Demand} (l : Calculator.Switching.Ledger a x),
            l.admitted z → Calculator.Switching.actual x a ≤ l.principal + l.weight / Real.log ↑x ^ B

@Calculator.Switching.normalized : ∀ {δ : ℝ},
  0 < δ →
    ∀ (k : ℕ),
      ∀ᶠ (x : ℕ) in Filter.atTop,
        ∀ v ≤ ↑x * Real.log ↑x ^ k, v / Real.log ↑x ^ (k + 3) ≤ δ * PrimeWindows.Benchmark.forecast x

@Calculator.Switching.compact_price : ∀ {a : Calculator.Switching.Demand},
  Calculator.Switching.AP →
    ∀ {c : ℝ}, Calculator.Switching.Compact a c → Calculator.TwinCharge.up (fun x => Calculator.Switching.actual x a) c

@Calculator.Switching.same_range : ∀ {x n : ℕ} {a : Calculator.Switching.Choice},
  1 < x →
    0 < Calculator.Switching.fee a x n →
      1 / 12 ≤ PrimeWindows.Triple.size x (n + 2).minFac ∧ PrimeWindows.Triple.size x (n + 2).minFac < 1 / 3

@Calculator.Switching.access : ∀ {x n : ℕ} {L : List ℝ} {z v : ℝ} {a : Calculator.Switching.Choice},
  1 < x →
    0 < Calculator.Switching.fee a x n →
      0 < z →
        z ≤ 1 / 100000 →
          PrimeWindows.Triple.size x (n + 2).minFac ≤ v ∧ v ≤ PrimeWindows.Triple.size x (n + 2).minFac + z / 2 →
            ∀ {b : ℝ},
              Calculator.Switching.Atom z L → 0 ≤ b → b ≤ z / 2 → Calculator.Switching.CanUse (b :: L) v (z / 40)

@Calculator.Switching.FeePlan.least : ∀ {x : ℕ} (l : Calculator.Switching.FeePlan x) (a : Calculator.Switching.Choice)
  (n : ℕ) (r : ℝ), l.unpaid a n ≤ r ↔ 0 ≤ r ∧ l.target a n ≤ r + l.priceAt n

@Calculator.Switching.FeePlan.fee_cover : ∀ {x : ℕ} (l : Calculator.Switching.FeePlan x)
  (a : Calculator.Switching.Choice),
  Calculator.Switching.due a x ≤
    ∑ n ∈ l.pages, l.unpaid a n + l.totalAt fun k => Calculator.Switching.sweep k Calculator.Switching.countResidue

@Calculator.Switching.FeePlan.all_prices : ∀ {z : ℝ},
  Calculator.Switching.AP →
    0 < z →
      ∀ (B : ℕ),
        ∀ᶠ (x : ℕ) in Filter.atTop,
          ∀ (l : Calculator.Switching.FeePlan x),
            l.valid z →
              ∀ (a : Calculator.Switching.Choice),
                Calculator.Switching.due a x ≤ l.principal a + l.cost / Real.log ↑x ^ B

Calculator.Switching.FeePlan.from_route : Calculator.Switching.AP →
  ∀ {a : Calculator.Switching.Choice} {c : ℝ},
    Calculator.Switching.FeePlan.Route a c → Calculator.TwinCharge.up (Calculator.Switching.due a) c

@Calculator.Switching.min_fee : ∀ {n x : ℕ},
  n ∈ Calculator.ChenCharge.supp x →
    ∀ (v : ℝ),
      Calculator.Switching.fee21 x n ≤ v ↔ 0 ≤ v ∧ Calculator.ChenCharge.weight x n ≤ Calculator.ChenCharge.pay x n + v

Calculator.Switching.comparison : ∀ (x : ℕ),
  Calculator.ChenCharge.marked x ≤ 4 * PrimeWindows.Benchmark.chenCount x + Calculator.Switching.new21 x ∧
    Calculator.Switching.new21 x ≤
      PrimeWindows.Triple.charges x + PrimeWindows.Benchmark.Marked.singles x + Calculator.ChenCharge.extra x

Calculator.Switching.Example.strict21 : 5003 ∈ Calculator.ChenCharge.supp 5005 ∧
  Calculator.ChenCharge.j 5005 5003 = 1 ∧
    Calculator.Switching.fee21 5005 5003 = 0 ∧
      Calculator.ChenCharge.weight 5005 5003 ≤ -2 ∧ (Calculator.ChenCharge.fac 5003).card = 4

Calculator.Switching.Example.total21 : Calculator.Switching.Example.Improved21 5005

Calculator.Switching.exact_signed : Calculator.ChenCharge.Rows →
  Calculator.ChenCharge.low Calculator.ChenCharge.marked 10.59552783

Calculator.Switching.price21_cut : Calculator.Switching.bill21 < 5.441919321942984

Calculator.Switching.fee_bound : Calculator.SharpRows.Ordinary →
  PrimeWindows.Benchmark.Overlap.After Calculator.ChenCharge.extra
      (Calculator.ChenCharge.scaled Calculator.TwinCharge.li) →
    PrimeWindows.Triple.Cost PrimeWindows.Benchmark.SieveDigits.K Calculator.ChenCharge.denseJ →
      Calculator.TwinCharge.up Calculator.Switching.new21 Calculator.Switching.bill21

@Calculator.Switching.pool_from_two : ∀ {s b m : ℝ},
  Calculator.ChenCharge.low Calculator.ChenCharge.marked s →
    Calculator.TwinCharge.up Calculator.Switching.new21 b → 4 * m < s - b → PrimeWindows.Benchmark.LargePool m

Calculator.Switching.live_pool : Calculator.ChenCharge.Rows →
  Calculator.SharpRows.Ordinary →
    PrimeWindows.Benchmark.Overlap.After Calculator.ChenCharge.extra
        (Calculator.ChenCharge.scaled Calculator.TwinCharge.li) →
      PrimeWindows.Triple.Cost PrimeWindows.Benchmark.SieveDigits.K Calculator.ChenCharge.denseJ →
        PrimeWindows.Benchmark.LargePool 1.288402127014254

@Calculator.Switching.third : ∀ {x n : ℕ}, Calculator.Switching.Eligible x n → (n + 2).minFac ^ 3 < x

@Calculator.Switching.min_window21 : ∀ {x n : ℕ},
  1 < x →
    0 < Calculator.Switching.fee21 x n →
      1 / 12 ≤ PrimeWindows.Triple.size x (n + 2).minFac ∧ PrimeWindows.Triple.size x (n + 2).minFac < 1 / 3

Calculator.Switching.FeePlan.lower : Calculator.Switching.AP →
  Calculator.Switching.FeePlan.Route Calculator.Switching.Choice.lower Calculator.Switching.bill21 →
    Calculator.ChenCharge.low Calculator.ChenCharge.marked 10.59552783 →
      PrimeWindows.Benchmark.LargePool 1.288402127014254

Calculator.Switching.Revised.detail : Calculator.Switching.AP →
  Calculator.Switching.Boxes20 →
    Calculator.Switching.Boxes21 →
      Calculator.TwinCharge.Alternative.first →
        Calculator.TwinCharge.Alternative.extra →
          PrimeWindows.PairBand.PairSieve →
            Calculator.ChenCharge.Rows →
              Calculator.SharpRows.Ordinary →
                PrimeWindows.Benchmark.Overlap.After Calculator.ChenCharge.extra
                    (Calculator.ChenCharge.scaled Calculator.TwinCharge.li) →
                  PrimeWindows.Benchmark.StripPrice 3 4 PrimeWindows.Benchmark.SieveDigits.K →
                    PrimeWindows.Benchmark.StripPrice 3372 5000 PrimeWindows.Benchmark.SieveDigits.K →
                      PrimeWindows.Benchmark.CountLimit Calculator.Switching.base20 ∧
                        PrimeWindows.Benchmark.LargePool 1.288402127014254 ∧
                          PrimeWindows.Benchmark.SmallPool Calculator.Switching.Revised.rate ∧
                            PrimeWindows.Benchmark.Supply 3372 5000 785298522992e-14

Calculator.Switching.Revised.using_fees : Calculator.Switching.AP →
  Calculator.Switching.FeePlan.Route Calculator.Switching.Choice.upper
      (Calculator.Switching.priceNew PrimeWindows.Benchmark.SieveDigits.K) →
    Calculator.Switching.FeePlan.Route Calculator.Switching.Choice.lower Calculator.Switching.bill21 →
      Calculator.TwinCharge.up Calculator.Switching.signed20 Calculator.Switching.net20 →
        Calculator.ChenCharge.low Calculator.ChenCharge.marked 10.59552783 →
          PrimeWindows.Benchmark.StripPrice 3 4 PrimeWindows.Benchmark.SieveDigits.K →
            PrimeWindows.Benchmark.StripPrice 3372 5000 PrimeWindows.Benchmark.SieveDigits.K →
              PrimeWindows.Benchmark.CountLimit Calculator.Switching.base20 ∧
                PrimeWindows.Benchmark.LargePool 1.288402127014254 ∧
                  PrimeWindows.Benchmark.SmallPool Calculator.Switching.Revised.rate ∧
                    PrimeWindows.Benchmark.Supply 3372 5000 785298522992e-14

Calculator.Switching.Revised.rates : Calculator.SharedWindow.WindowInputs →
  PrimeWindows.Benchmark.CountLimit Calculator.SharedWindow.upperRate ∧
    PrimeWindows.Benchmark.SmallPool Calculator.Switching.Revised.rate

Calculator.Switching.Revised.room : Calculator.LateWindow.room 9 Calculator.SharedWindow.upperRate
      Calculator.Switching.Revised.rate =
    -6658365038622e-15 ∧
  Calculator.LateWindow.room 10 Calculator.SharedWindow.upperRate Calculator.Switching.Revised.rate = 0.346579443234075

Calculator.Switching.Revised.joint : ∀ (u v r : ℝ),
  r < Calculator.LateWindow.room 9 (Calculator.SharedWindow.upperRate - u) (Calculator.Switching.Revised.rate + v) ↔
    6658365038622e-15 + r < u + 9 * v

Calculator.Switching.Revised.ticks : ∀ (i : ℕ),
  0 < Calculator.LateWindow.room 9 (Calculator.SharedWindow.upperRate - ↑i * 5e-4) Calculator.Switching.Revised.rate ↔
    14 ≤ i

Calculator.Switching.Revised.finite_ticks : ∀ (i : ℕ),
  0 < Calculator.headroom 9 (Calculator.SharedWindow.upperRate - ↑i * 5e-4) Calculator.Switching.Revised.rate ↔ 26 ≤ i

Calculator.Switching.Revised.ten : Calculator.SharedWindow.WindowInputs →
  ∀ {r g : ℝ},
    0 ≤ r →
      0 ≤ g →
        r + g < 0.346579443234075 →
          Calculator.Rejections 10 r →
            ∀ (B : ℕ),
              ∃ y > B,
                g * PrimeWindows.Benchmark.forecast y <
                  PrimeWindows.Benchmark.primeCount (10 * y) - PrimeWindows.Benchmark.primeCount y

Calculator.Switching.Revised.Switched.margin : Calculator.LateWindow.room 9 Calculator.Switching.base20
      Calculator.Switching.Revised.rate =
    -6073297329501282e-18 ∧
  Calculator.LateWindow.room 10 Calculator.Switching.base20 Calculator.Switching.Revised.rate = 0.347164510943195718

Calculator.Switching.Revised.Switched.reduced_joint : ∀ (u v r : ℝ),
  r < Calculator.LateWindow.room 9 (Calculator.Switching.base20 - u) (Calculator.Switching.Revised.rate + v) ↔
    6073297329501282e-18 + r < u + 9 * v

Calculator.Switching.Revised.Switched.reduced_ticks : ∀ (i : ℕ),
  0 < Calculator.LateWindow.room 9 (Calculator.Switching.base20 - ↑i * 5e-4) Calculator.Switching.Revised.rate ↔ 13 ≤ i

Calculator.Switching.Revised.Switched.reduced_finite_ticks : ∀ (i : ℕ),
  0 < Calculator.headroom 9 (Calculator.Switching.base20 - ↑i * 5e-4) Calculator.Switching.Revised.rate ↔ 25 ≤ i

Calculator.BenchSignals.released_rounding : ∀ (k six layer : ℝ),
  Calculator.BenchSignals.fullPool k six layer = Calculator.LiveValues.livePool k six layer + 75e-8

Calculator.BenchSignals.reference : Calculator.BenchSignals.sizes34 1000000 = 5596 ∧
  Calculator.BenchSignals.sizes50 1000000 = 3509 ∧
    Calculator.BenchSignals.fullLi Calculator.LiveValues.liveCorrection = Calculator.SharedWindow.upperRate ∧
      Calculator.upper PrimeWindows.Benchmark.SieveDigits.K
            (Calculator.LiveValues.livePair + Calculator.LiveValues.liveCorrection) ≤
          Calculator.Switching.base20 ∧
        Calculator.BenchSignals.fullPool PrimeWindows.Benchmark.SieveDigits.K
              (Calculator.BenchSignals.earnedSix Calculator.LiveValues.liveC) Calculator.ChenCharge.denseJ ≥
            1.288402127014254 ∧
          1.288402127014254 - Calculator.debitHi ≥ Calculator.Switching.Revised.rate

Calculator.Branch.first : ∀ (r : Calculator.Branch.Rule) (g : ℕ → ℝ) (u : Bool) (a s : List ℕ),
  Calculator.Branch.walk r g u a s =
    Calculator.Branch.live g s +
      if u = true then Calculator.Branch.exits r g u a s else -Calculator.Branch.exits r g u a s

@Calculator.Branch.sandwich : ∀ {g : ℕ → ℝ} (r : Calculator.Branch.Rule),
  Calculator.Branch.Good g →
    ∀ (a s : List ℕ),
      Calculator.Branch.walk r g false a s ≤ Calculator.Branch.live g s ∧
        Calculator.Branch.live g s ≤ Calculator.Branch.walk r g true a s

Calculator.Branch.split_off : ∀ (r : ℕ → Calculator.Branch.Rule) (g : ℕ → ℝ) (a b : List ℕ),
  Calculator.Branch.live g b =
    Calculator.Branch.live g (a ++ b) + Calculator.Branch.refund r g b a + Calculator.Branch.residue r g b a

Calculator.Branch.Tree.slack : ∀ (t : Calculator.Branch.Tree) (g : ℕ → ℝ),
  t.net g =
    Calculator.Branch.live g t.all + Calculator.Branch.exits t.upper g true [] t.base +
        (Calculator.Branch.live g t.base - Calculator.Branch.live g (t.bridge ++ t.base)) +
      Calculator.Branch.residue t.lower g (t.bridge ++ t.base) t.top

@Calculator.Branch.Tree.high : ∀ {g : ℕ → ℝ} (t : Calculator.Branch.Tree),
  Calculator.Branch.Good g → Calculator.Branch.live g t.all ≤ t.net g

@Calculator.Branch.Mask.ratio : ∀ {h g d : ℕ → ℝ},
  Calculator.Branch.Mask h g d → ∀ (t : Calculator.Branch.Tree), Calculator.Branch.live d t.all * t.net h ≤ t.net g

Calculator.Branch.Tree.coprime : ∀ (t : Calculator.Branch.Tree) (m : ℕ),
  Calculator.Branch.live (Calculator.Branch.miss m) t.all * t.net (Calculator.Branch.primeMean m) ≤
    t.net Calculator.Branch.density

Calculator.Branch.Tree.penalty : ∀ (t : Calculator.Branch.Tree),
  t.all.Nodup →
    (∀ p ∈ t.all, Nat.Prime p) →
      ∀ {r m n : ℕ},
        0 < m →
          1 < r →
            r ≤ m.minFac →
              m.primeFactors.card ≤ n →
                (1 - ↑n / (↑r - 1)) * t.net (Calculator.Branch.primeMean m) ≤ t.net Calculator.Branch.density

@Calculator.Branch.few : ∀ {x n : ℕ}, 2 < x → n ≤ x → Calculator.Branch.Raw x n → (n + 2).primeFactors.card ≤ 12

@Calculator.Branch.dominate : ∀ {t : Calculator.Branch.Tree} {n : ℕ},
  Calculator.Branch.Valid n t → Calculator.Switching.primeTest n ≤ t.net (Calculator.Branch.hit n)

@Calculator.Branch.drift : ∀ {x n j : ℕ} {t : Calculator.Branch.Tree} {ε : ℝ},
  2 < x →
    n ≤ x →
      Calculator.Branch.Raw x n →
        Calculator.Branch.Valid n t →
          0 < ε →
            0 < j →
              (j + 1) ^ 12 < x →
                12 * (1 + ε) ≤ ε * ↑j →
                  t.net (Calculator.Branch.primeMean (n + 2)) ≤ (1 + ε) * t.net Calculator.Branch.density

@Calculator.Branch.uniform : ∀ {ε : ℝ},
  0 < ε →
    ∀ᶠ (x : ℕ) in Filter.atTop,
      ∀ n ≤ x,
        Calculator.Branch.Raw x n →
          ∀ (t : Calculator.Branch.Tree),
            Calculator.Branch.Valid n t →
              t.net (Calculator.Branch.primeMean (n + 2)) ≤ (1 + ε) * t.net Calculator.Branch.density

@Calculator.Branch.Task.bound : ∀ {ε : ℝ},
  0 < ε →
    ∀ᶠ (x : ℕ) in Filter.atTop,
      ∀ (a : Calculator.Branch.Task) (t : ℕ → Calculator.Branch.Tree),
        a.suitable x t → a.cost x ≤ (1 + ε) * a.mean x t + a.bias x t

Calculator.Branch.clipped_eq : ∀ (a : Calculator.Switching.Choice) (x : ℕ),
  (Calculator.Branch.clipped a).cost x = Calculator.Switching.due a x

@Calculator.Branch.raw : ∀ {x n : ℕ} (a : Calculator.Switching.Demand),
  1 < x → 0 < Calculator.Switching.billAt a x n → Calculator.Branch.Raw x n

Calculator.Branch.charge_eq : ∀ (a : Calculator.Switching.Demand) (x : ℕ),
  (Calculator.Branch.charge a).cost x = Calculator.Switching.actual x a

Calculator.Branch.bound_boxes : Calculator.Switching.AP →
  ∀ {ε : ℝ},
    0 < ε →
      ∀ (B : ℕ),
        ∀ᶠ (x : ℕ) in Filter.atTop,
          ∀ (l : Calculator.Switching.FeePlan x),
            l.valid ε → l.totalAt Calculator.Switching.delta ≤ l.cost / Real.log ↑x ^ B

Calculator.Branch.from_tree : Calculator.Switching.AP →
  ∀ {a : Calculator.Branch.Task} {c : ℝ}, Calculator.Branch.Price a c → Calculator.TwinCharge.up a.cost c

Calculator.Branch.triples : Calculator.Switching.AP →
  Calculator.Branch.costs → PrimeWindows.Triple.Cost PrimeWindows.Benchmark.SieveDigits.K Calculator.ChenCharge.denseJ

Calculator.Branch.pairs : Calculator.Switching.AP →
  Calculator.Branch.Price (Calculator.Branch.charge Calculator.Switching.Demand.moved)
      (Calculator.TwinCharge.li * Calculator.TwinCharge.mass - Calculator.GroupPrice.total) →
    Calculator.GroupPrice.repairBill

Calculator.Branch.joint : Calculator.Switching.AP →
  Calculator.Branch.Price (Calculator.Branch.clipped Calculator.Switching.Choice.upper)
      (Calculator.Switching.priceNew Calculator.TwinCharge.li - Calculator.GroupPrice.total) →
    Calculator.Branch.Price (Calculator.Branch.clipped Calculator.Switching.Choice.lower) Calculator.Switching.bill21 →
      Calculator.ChenCharge.low Calculator.ChenCharge.marked 10.59552783 →
        (Calculator.TwinCharge.prior →
            Calculator.TwinCharge.removed → PrimeWindows.Benchmark.CountLimit 3.185724292952299) ∧
          (Calculator.TwinCharge.Alternative.first →
              Calculator.TwinCharge.Alternative.extra → PrimeWindows.Benchmark.CountLimit 3.185136280952299) ∧
            PrimeWindows.Benchmark.LargePool 1.288402127014254

@Calculator.Branch.applied : ∀ {g f : ℕ → ℝ} (r : Calculator.Branch.Rule) (u : Bool) (a s : List ℕ),
  Calculator.Branch.Links g f s →
    s.Nodup → (∀ p ∈ s, Nat.Prime p) → Calculator.Branch.block r u a f s = f 1 * Calculator.Branch.walk r g u a s

@Calculator.Branch.shifted : ∀ {g f : ℕ → ℝ} (r : ℕ → Calculator.Branch.Rule) (b s : List ℕ),
  Calculator.Branch.Links g f (s ++ b) →
    (s ++ b).Nodup →
      (∀ p ∈ s ++ b, Nat.Prime p) → Calculator.Branch.offsets r f b s = f 1 * Calculator.Branch.refund r g b s

@Calculator.Branch.point : ∀ {n : ℕ} {t : Calculator.Branch.Tree},
  Calculator.Branch.Valid n t →
    t.net (Calculator.Branch.hit n) - t.net (Calculator.Branch.primeMean (n + 2)) =
      t.run fun d => Calculator.Switching.countResidue (n + 2) d - Calculator.Switching.expected (n + 2) d

Calculator.Branch.Sieve.clean : ∀ (s : Calculator.Branch.Sieve) (n : ℕ), Calculator.Branch.Valid n (s.generate n)

Calculator.Branch.error_eq : ∀ (a : Calculator.Branch.Task) (x : ℕ) (q : ℕ → Calculator.Branch.Sieve),
  (a.bias x fun n => (q n).generate n) =
    Calculator.Branch.expression a x q fun m d =>
      Calculator.Switching.countResidue m d - Calculator.Switching.expected m d

@Calculator.Branch.no_boundary : ∀ {a : Calculator.Branch.Task} {x : ℕ} {q : ℕ → Calculator.Branch.Sieve}
  {l : Calculator.Switching.FeePlan x},
  Calculator.Branch.Exact a x q l → Calculator.Branch.boundary a x (fun n => (q n).generate n) l = 0

Calculator.Branch.both : Calculator.Switching.AP →
  Calculator.Branch.Costs (Calculator.Branch.clipped Calculator.Switching.Choice.upper)
      (Calculator.Switching.priceNew Calculator.TwinCharge.li - Calculator.GroupPrice.total) →
    Calculator.Branch.Costs (Calculator.Branch.clipped Calculator.Switching.Choice.lower) Calculator.Switching.bill21 →
      Calculator.ChenCharge.low Calculator.ChenCharge.marked 10.59552783 →
        (Calculator.TwinCharge.prior →
            Calculator.TwinCharge.removed → PrimeWindows.Benchmark.CountLimit 3.185724292952299) ∧
          (Calculator.TwinCharge.Alternative.first →
              Calculator.TwinCharge.Alternative.extra → PrimeWindows.Benchmark.CountLimit 3.185136280952299) ∧
            PrimeWindows.Benchmark.LargePool 1.288402127014254

PrimeWindows.Regions.Cancel.counted : PrimeWindows.Regions.Cancel.total = 76663600782

Calculator.Added.gain : 76663600782e-14 ≤ Calculator.Added.saving

Calculator.Added.audited : ↑PrimeWindows.Regions.Cancel.total / ↑PrimeWindows.Regions.scale ≤ Calculator.Added.saving

Calculator.Added.separate_old : Disjoint Calculator.Added.domain Calculator.Fan.domain

@Calculator.Added.choice : ∀ {x : Calculator.Cone.V 5},
  x ∈ Calculator.Added.domain →
    ∀ (δ : ℝ) {g : ℝ},
      g ≤ 3.26566 →
        ∀ {F : ℝ → ℝ},
          (∀ z ∈ Set.Icc 1 3, F z = 2 / z) →
            Calculator.Fan.best δ x F (Calculator.Fan.switch g x) = Calculator.Fan.switch g x

@Calculator.ChenCharge.Coupon.short : ∀ {x p d r s t y : ℕ},
  r ∈ Calculator.ChenCharge.smalls x p ∧ s ∈ Calculator.ChenCharge.smalls x p ∧ t ∈ Calculator.ChenCharge.smalls x p →
    PrimeWindows.Triple.size x r < PrimeWindows.Triple.size x s →
      PrimeWindows.Triple.size x s < PrimeWindows.Triple.size x t →
        PrimeWindows.Triple.size x t + PrimeWindows.Triple.size x d < 17 / 42 →
          Calculator.ChenCharge.middle x p = {d} →
            y ∈ Calculator.ChenCharge.smalls x p →
              17 / 42 < PrimeWindows.Triple.size x y + PrimeWindows.Triple.size x d →
                1 ≤ Calculator.ChenCharge.j x p →
                  Calculator.ChenCharge.k x p = 4 → Calculator.ChenCharge.Coupon.More x p

@Calculator.ChenCharge.Coupon.absent : ∀ {x p d r s t z : ℕ},
  r ∈ Calculator.ChenCharge.smalls x p ∧ s ∈ Calculator.ChenCharge.smalls x p ∧ t ∈ Calculator.ChenCharge.smalls x p →
    PrimeWindows.Triple.size x r < PrimeWindows.Triple.size x s →
      PrimeWindows.Triple.size x s < PrimeWindows.Triple.size x t →
        PrimeWindows.Triple.size x t + PrimeWindows.Triple.size x d < 17 / 42 →
          d ∈ Calculator.ChenCharge.middle x p →
            z ∈ Calculator.ChenCharge.middle x p →
              17 / 42 < PrimeWindows.Triple.size x s + PrimeWindows.Triple.size x z →
                (∀ u ∈ Calculator.ChenCharge.smalls x p,
                    u ≠ r → PrimeWindows.Triple.size x s ≤ PrimeWindows.Triple.size x u) →
                  Calculator.ChenCharge.j x p = 0 → Calculator.ChenCharge.Coupon.More x p

@Calculator.ChenCharge.Coupon.original : ∀ {x p d : ℕ},
  d ∈ Calculator.ChenCharge.middle x p →
    1 ≤ Calculator.ChenCharge.j x p →
      3 ≤ Calculator.ChenCharge.k x p →
        (∀ u ∈ Calculator.ChenCharge.smalls x p,
            PrimeWindows.Triple.size x u + PrimeWindows.Triple.size x d < 17 / 42) →
          Calculator.ChenCharge.Coupon.Old x p

@Calculator.ChenCharge.Coupon.exclusive : ∀ {x p : ℕ},
  Calculator.ChenCharge.Coupon.Old x p → Calculator.ChenCharge.Coupon.More x p → False

Calculator.ChenCharge.Coupon.charge : ∀ (x : ℕ),
  Calculator.ChenCharge.extra x + Calculator.ChenCharge.Coupon.count Calculator.ChenCharge.Coupon.Old x +
      Calculator.ChenCharge.Coupon.count Calculator.ChenCharge.Coupon.More x ≤
    Calculator.ChenCharge.Coupon.positiveSum x

@Calculator.Switching.More.by_cover : ∀ {c : ℝ},
  PrimeWindows.Benchmark.Overlap.After Calculator.Switching.More.outside c →
    PrimeWindows.Benchmark.Overlap.After Calculator.ChenCharge.extra c

Calculator.Switching.More.refund : 1782993646422e-14 ≤ Calculator.Switching.More.credit

@Calculator.Switching.More.admission : ∀ {v : ℝ},
  Calculator.SharpRows.Ordinary →
    PrimeWindows.Benchmark.Overlap.After Calculator.ChenCharge.extra Calculator.Switching.More.credit →
      PrimeWindows.Triple.Cost PrimeWindows.Benchmark.SieveDigits.K v →
        Calculator.TwinCharge.up Calculator.Switching.new21 (Calculator.Switching.More.price v)

Calculator.Switching.More.cap : ∀ (v : ℝ),
  Calculator.Switching.More.price v <
    1.2767665074 + 0.245969 - 1782993646422e-14 + PrimeWindows.Benchmark.SieveDigits.K * 1.213997009798503 - v

@Calculator.Switching.More.enough : ∀ {v m : ℝ},
  Calculator.ChenCharge.Rows →
    Calculator.SharpRows.Ordinary →
      PrimeWindows.Benchmark.Overlap.After Calculator.ChenCharge.extra Calculator.Switching.More.credit →
        PrimeWindows.Triple.Cost PrimeWindows.Benchmark.SieveDigits.K v →
          4 * m ≤ 9.0727923226 + 1782993646422e-14 - PrimeWindows.Benchmark.SieveDigits.K * 1.213997009798503 + v →
            PrimeWindows.Benchmark.LargePool m

Calculator.Switching.More.by_rows : PrimeWindows.Triple.Price PrimeWindows.Triple.r12
    PrimeWindows.Benchmark.SieveDigits.K (PrimeWindows.Regions.SinglePrice.deduction 420 1680 1680) →
  PrimeWindows.Triple.Price PrimeWindows.Triple.r13 PrimeWindows.Benchmark.SieveDigits.K
      (PrimeWindows.Regions.SinglePrice.deduction 700 1440 1440) →
    PrimeWindows.Triple.Price PrimeWindows.Triple.r14 PrimeWindows.Benchmark.SieveDigits.K
        (PrimeWindows.Regions.SinglePrice.deduction 1440 1680 0) →
      PrimeWindows.Triple.Cost PrimeWindows.Benchmark.SieveDigits.K Calculator.Switching.More.directSum

Calculator.Switching.More.lighter : Calculator.ChenCharge.Rows →
  Calculator.SharpRows.Ordinary →
    PrimeWindows.Benchmark.Overlap.After Calculator.ChenCharge.extra Calculator.Switching.More.credit →
      PrimeWindows.Triple.Cost PrimeWindows.Benchmark.SieveDigits.K Calculator.Switching.More.directSum →
        PrimeWindows.Benchmark.LargePool 1.288202979676815

PrimeWindows.Regions.SinglePrice.options : ∀ (x y K : ℝ),
  3.2506868 ≤ K →
    PrimeWindows.Regions.SinglePrice.grant x y ≤ max (K - 2 / (PrimeWindows.Regions.UnionPrice.low x y / 5)) 0

PrimeWindows.Regions.SinglePrice.dense_cells : 85137282476e-13 ≤ PrimeWindows.Regions.SinglePrice.saving

Calculator.Switching.More.joint : Calculator.ChenCharge.Rows →
  Calculator.SharpRows.Ordinary →
    PrimeWindows.Benchmark.Overlap.After Calculator.ChenCharge.extra Calculator.Switching.More.credit →
      PrimeWindows.Triple.Cost PrimeWindows.Benchmark.SieveDigits.K Calculator.ChenCharge.denseJ →
        PrimeWindows.Benchmark.LargePool 1.288597718360015

Calculator.Switching.More.with_strips : PrimeWindows.Benchmark.LargePool 1.288597718360015 →
  PrimeWindows.Benchmark.StripPrice 3 4 PrimeWindows.Benchmark.SieveDigits.K →
    PrimeWindows.Benchmark.StripPrice 3372 5000 PrimeWindows.Benchmark.SieveDigits.K →
      PrimeWindows.Benchmark.SmallPool 0.353433399618458 ∧ PrimeWindows.Benchmark.Supply 3372 5000 8048576575688e-15

Calculator.Switching.More.all_three : Calculator.ChenCharge.Rows →
  Calculator.SharpRows.Ordinary →
    PrimeWindows.Benchmark.Overlap.After Calculator.ChenCharge.extra Calculator.Switching.More.credit →
      PrimeWindows.Triple.Cost PrimeWindows.Benchmark.SieveDigits.K Calculator.Switching.More.directSum →
        PrimeWindows.Benchmark.StripPrice 3 4 PrimeWindows.Benchmark.SieveDigits.K →
          PrimeWindows.Benchmark.StripPrice 3372 5000 PrimeWindows.Benchmark.SieveDigits.K →
            PrimeWindows.Benchmark.LargePool 1.288202979676815 ∧
              PrimeWindows.Benchmark.SmallPool 0.353038660935258 ∧
                PrimeWindows.Benchmark.Supply 3372 5000 7653837892488e-15

Calculator.BenchSignals.carried : Calculator.BenchSignals.missingAtNine (Calculator.BenchSignals.groupCredit 147003e-8)
      Calculator.GroupPrice.Bonus.strong =
    4235684386177e-15 ∧
  Calculator.BenchSignals.missingAtNine (Calculator.BenchSignals.groupCredit 147003e-8)
      Calculator.GroupPrice.Bonus.light =
    7788332534977e-15

Calculator.BenchSignals.inputs_live : Calculator.BenchSignals.directTripleCredit ≤
    PrimeWindows.Regions.SinglePrice.saving ∧
  Calculator.BenchSignals.bothSixCredits ≤ Calculator.Switching.More.credit

Calculator.BenchSignals.displayed : 1.288202979676815 ≤
    Calculator.BenchSignals.fullPool PrimeWindows.Benchmark.SieveDigits.K Calculator.BenchSignals.bothSixCredits
      Calculator.BenchSignals.directTripleCredit ∧
  Calculator.BenchSignals.fullPool PrimeWindows.Benchmark.SieveDigits.K Calculator.BenchSignals.bothSixCredits
        Calculator.BenchSignals.directTripleCredit <
      1.288202979676816 ∧
    1.288597718360015 ≤
        Calculator.BenchSignals.fullPool PrimeWindows.Benchmark.SieveDigits.K Calculator.BenchSignals.bothSixCredits
          Calculator.ChenCharge.denseJ ∧
      Calculator.BenchSignals.fullPool PrimeWindows.Benchmark.SieveDigits.K Calculator.BenchSignals.bothSixCredits
          Calculator.ChenCharge.denseJ <
        1.288597718360016
```

### E10

A positive mean surplus on arbitrarily late intervals suffices. One may optimize the auxiliary weights separately at every translate for a fixed first profile. A fixed positive fraction of eligible classes may choose independent secondary columns, masks and probes. No such uniform surplus has been established here for primes.

```lean
PrimeWindows.Gap.Flanks.package : PrimeWindows.Gap.Flanks.Universal →
  PrimeWindows.Gap.Extract.Star PrimeWindows.Gap.Flanks.Follows 181 ∧
    5555 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Flanks.Follows 0 1000000 ∧
      (∀ (q : ℕ), 0 < q → ∃ j ∈ Finset.Icc 1 54, PrimeWindows.Gap.Flanks.Follows (q * (6 * j))) ∧
        ∀ (r D : ℕ),
          PrimeWindows.Gap.Progression.Smooth.Fits r D →
            ∃ d ≤ D, PrimeWindows.Gap.Progression.Smooth.Regular r d ∧ PrimeWindows.Gap.Flanks.Follows d

@PrimeWindows.Gap.Flanks.frequent : ∀ {H : Finset ℕ},
  H.card = 34 → PrimeWindows.Gap.Flanks.Samples H → PrimeWindows.Gap.Extract.Meets PrimeWindows.Gap.Flanks.Follows H

@PrimeWindows.Gap.Guard.window : ∀ {D R Z M L : ℕ} {H E s : Finset ℕ},
  H.card = 34 →
    (∀ a ∈ H, a ≤ D) →
      1 < Z →
        Z ^ 280 ≤ M →
          s ⊆ Finset.range L →
            (∀ n ∈ E, Z + R < n) →
              E ⊆ s →
                (∀ n ∈ E, PrimeWindows.Gap.Flanks.Clear H Z n) →
                  (∀ n ∈ E, ¬PrimeWindows.Gap.Flanks.Quiet H D R n) → ↑E.card ≤ PrimeWindows.Gap.Guard.waste D R Z M L

@PrimeWindows.Gap.Guard.fits : ∀ {D R x M L Z : ℕ} {K U t : ℝ},
  1 < Z →
    max 140 D ≤ Z →
      0 < K →
        1 < x →
          Real.log ↑x ≤ K * Real.log ↑Z →
            L ≤ 3 * x →
              ↑M ^ 4 * Real.log ↑x ^ 35 ≤ ↑x →
                0 < U →
                  0 < t →
                    ↑D + 1 ≤ PrimeWindows.Gap.Guard.width D K U t * Real.log ↑x →
                      ↑R ≤ PrimeWindows.Gap.Guard.width D K U t * Real.log ↑x →
                        PrimeWindows.Gap.Guard.waste D R Z M L * (U * PrimeWindows.Gap.Bare.logWeight x / ↑x) ≤ t

@PrimeWindows.Gap.Frequency.exact_pairs : ∀ {H : Finset ℕ}, H.card = 34 → (PrimeWindows.Gap.Flanks.pairs H).card = 561

@PrimeWindows.Gap.Frequency.best_pair : ∀ {H : Finset ℕ} {D R x : ℕ} {T : Finset ℕ} {b : ℝ},
  H.card = 34 →
    (∀ a ∈ H, a ≤ D) →
      (∀ n ∈ T,
          x < n ∧
            n + D ≤ 2 * x ∧
              2 + R < n ∧ 1 < (PrimeWindows.Gap.Progression.hits H n).card ∧ PrimeWindows.Gap.Flanks.Quiet H D R n) →
        PrimeWindows.Gap.Bare.AtRate b x T.card →
          ∃ w ∈ PrimeWindows.Gap.Flanks.pairs H,
            PrimeWindows.Gap.Bare.AtRate (b / 561) x (PrimeWindows.Gap.Flanks.before (w.2 - w.1) x R).card

@PrimeWindows.Gap.Frequency.choose_start : ∀ {H T : Finset ℕ} {D R x Z : ℕ} {K b u : ℝ},
  H.card = 34 →
    (∀ a ∈ H, a ≤ D) →
      PrimeWindows.Gap.Frequency.Starts H T D Z x b →
        1 < Z →
          max 140 D ≤ Z →
            0 < K →
              1 < x →
                Real.log ↑x ≤ K * Real.log ↑Z →
                  ↑(Z ^ 280) ^ 4 * Real.log ↑x ^ 35 ≤ ↑x →
                    0 < u →
                      ↑D + 1 ≤ PrimeWindows.Gap.Guard.width D K 1 u * Real.log ↑x →
                        ↑R ≤ PrimeWindows.Gap.Guard.width D K 1 u * Real.log ↑x →
                          Z + R ≤ x →
                            ∃ w ∈ PrimeWindows.Gap.Flanks.pairs H,
                              PrimeWindows.Gap.Bare.AtRate ((b - u) / 561) x
                                (PrimeWindows.Gap.Flanks.before (w.2 - w.1) x R).card

@PrimeWindows.Gap.Frequency.truncation : ∀ {b : ℝ},
  b ≤ 1 / 2240 → ∀ᶠ (x : ℕ) in Filter.atTop, ↑(PrimeWindows.Gap.Frequency.depth b x ^ 280) ^ 4 * Real.log ↑x ^ 35 ≤ ↑x

@PrimeWindows.Gap.Frequency.select : ∀ {H : Finset ℕ} {D : ℕ} {b u β : ℝ},
  H.card = 34 →
    (∀ i ∈ H, i ≤ D) →
      0 < β →
        β ≤ 1 / 2240 →
          PrimeWindows.Gap.Frequency.Population H D β b →
            0 < u → PrimeWindows.Gap.Extract.Meets (fun d => PrimeWindows.Gap.Frequency.RateAt d ((b - u) / 561)) H

@PrimeWindows.Gap.Frequency.follows : ∀ {H : Finset ℕ} {D : ℕ} {b β : ℝ},
  H.card = 34 →
    (∀ i ∈ H, i ≤ D) →
      0 < β →
        β ≤ 1 / 2240 →
          PrimeWindows.Gap.Frequency.Population H D β b →
            0 < b → PrimeWindows.Gap.Extract.Meets PrimeWindows.Gap.Flanks.Follows H

PrimeWindows.Gap.Frequency.proved_gains : 3.93 * PrimeWindows.Gap.Bare.Price.freeMass <
    PrimeWindows.Gap.Frequency.reserve0 ∧
  PrimeWindows.Gap.Frequency.reserve0 < PrimeWindows.Gap.Frequency.reserve1 ∧
    3.94 * PrimeWindows.Gap.Bare.Price.freeMass < PrimeWindows.Gap.Frequency.reserve1

@PrimeWindows.Gap.Frequency.stronger0 : ∀ {H : Finset ℕ} {x : ℕ} (φ : PrimeWindows.Gap.Localize.Test)
  (d : PrimeWindows.Gap.Erase.Data H x),
  H.card = 34 →
    0.95537383807583 ≤ (PrimeWindows.Gap.Frequency.old φ d).prime →
      (PrimeWindows.Gap.Frequency.old φ d).total ≤ 0.95534898496820 →
        PrimeWindows.Gap.Frequency.reserve0 < (PrimeWindows.Gap.Frequency.old φ d).pairMass

@PrimeWindows.Gap.Frequency.stronger : ∀ {H : Finset ℕ} {x : ℕ} (φ : PrimeWindows.Gap.Localize.Test)
  (d : PrimeWindows.Gap.Erase.Data H x),
  H.card = 34 →
    0.95537383807583 ≤ (PrimeWindows.Gap.Frequency.alt φ d).prime →
      (PrimeWindows.Gap.Frequency.alt φ d).total ≤ 0.95534895006331 →
        PrimeWindows.Gap.Frequency.reserve1 < (PrimeWindows.Gap.Frequency.alt φ d).pairMass

PrimeWindows.Gap.Frequency.choose_beta : ∀ (K : ℝ) {δ : ℝ},
  0 < δ → ∃ β, 0 < β ∧ β ≤ 1 / 2240 ∧ PrimeWindows.Gap.Frequency.mainLoss K β < δ

@PrimeWindows.Gap.Frequency.control_peak : ∀ {H : Finset ℕ} {x : ℕ} {φ : PrimeWindows.Gap.Localize.Test} {L K : ℝ}
  {A : ℕ} {β : ℝ} {f : PrimeWindows.Gap.Form.Vec},
  PrimeWindows.Gap.RootBasis.Late x →
    1 < x →
      PrimeWindows.Gap.RootBasis.Lip φ L →
        (∀ i ∈ H, i ≤ PrimeWindows.Gap.Localize.cutoff x) →
          34 ≤ PrimeWindows.Gap.Localize.cutoff x →
            H.card = 34 →
              PrimeWindows.Gap.Admissible H →
                2 * A ≤ x →
                  (∀ i ∈ H, i ≤ A) →
                    PrimeWindows.Gap.Frequency.Narrow φ →
                      ∀ {T : PrimeWindows.Gap.Erase.Roots H x},
                        PrimeWindows.Gap.Frequency.Model T f K β →
                          0 < β →
                            ∀ n ∈ PrimeWindows.Gap.Frequency.activeSet H φ x,
                              n ∉ PrimeWindows.Gap.Frequency.bad H φ x β →
                                PrimeWindows.Gap.Frequency.densityAt H φ x n * PrimeWindows.Gap.Erase.full T n f ^ 2 ≤
                                  PrimeWindows.Gap.Frequency.scaleCost K L β * PrimeWindows.Gap.Bare.logWeight x / ↑x

@PrimeWindows.Gap.Frequency.pooled_cost : ∀ {H : Finset ℕ} {x : ℕ} {φ : PrimeWindows.Gap.Localize.Test} {L : ℝ},
  PrimeWindows.Gap.RootBasis.Late x →
    34 ≤ PrimeWindows.Gap.Localize.cutoff x →
      PrimeWindows.Gap.RootBasis.Lip φ L →
        H.card = 34 →
          PrimeWindows.Gap.Admissible H →
            ∀ {n : ℕ},
              n ∈ PrimeWindows.Gap.Frequency.activeSet H φ x →
                PrimeWindows.Gap.Frequency.densityAt H φ x n ≤
                  PrimeWindows.Gap.Frequency.tariff * L * PrimeWindows.Gap.Bare.logWeight x / ↑x

@PrimeWindows.Gap.Frequency.eliminate : ∀ {H : Finset ℕ} {x : ℕ} {φ : PrimeWindows.Gap.Localize.Test} {L K β : ℝ},
  PrimeWindows.Gap.RootBasis.Late x →
    PrimeWindows.Gap.RootBasis.Lip φ L →
      (∀ i ∈ H, i ≤ PrimeWindows.Gap.Localize.cutoff x) →
        H.card = 34 →
          ∀ (b : ℕ → ℕ),
            PrimeWindows.Gap.RootBasis.err (PrimeWindows.Gap.Localize.cutoff x) ≤ 1 →
              ∀ {T : PrimeWindows.Gap.Erase.Roots H x} {f : PrimeWindows.Gap.Form.Vec},
                PrimeWindows.Gap.Frequency.Model T f K β →
                  0 < PrimeWindows.Gap.Frequency.depth β x →
                    0 < β →
                      β ≤ 1 / 6 →
                        PrimeWindows.Gap.TrialBounds.avg x φ b
                            (PrimeWindows.Gap.Frequency.fine H x β fun n => PrimeWindows.Gap.Erase.full T n f) ≤
                          34 * PrimeWindows.Gap.Frequency.boundOne x K L β

@PrimeWindows.Gap.Frequency.approximation : ∀ {H : Finset ℕ} {x : ℕ} {φ : PrimeWindows.Gap.Localize.Test} {L K β : ℝ}
  {d : PrimeWindows.Gap.Erase.Data H x} {f : PrimeWindows.Gap.Form.Vec} {η : ℝ},
  PrimeWindows.Gap.RootBasis.Late x →
    PrimeWindows.Gap.RootBasis.Lip φ L →
      (∀ i ∈ H, i ≤ PrimeWindows.Gap.Localize.cutoff x) →
        H.card = 34 →
          PrimeWindows.Gap.Admissible H →
            PrimeWindows.Gap.Frequency.Model d.roots f K β →
              ∀ {M : ℝ},
                (∀ i ∈ d.roots.labels, |d.V i| ≤ M) →
                  PrimeWindows.Gap.RootBasis.priceError x L (M + K) ≤ η / 16 →
                    PrimeWindows.Gap.TrialBounds.pair d (d.V - f) (d.V - f) ≤ η / 16 →
                      (PrimeWindows.Gap.Bare.energy (PrimeWindows.Gap.Frequency.activeSet H φ x)
                          (PrimeWindows.Gap.Frequency.densityAt H φ x) fun n =>
                          d.y₁ n - PrimeWindows.Gap.Erase.full d.roots n f) ≤
                        η / 8

@PrimeWindows.Gap.Frequency.survive : ∀ {H : Finset ℕ} {x : ℕ} {φ : PrimeWindows.Gap.Localize.Test} {L K : ℝ} {A : ℕ}
  {β : ℝ} {d : PrimeWindows.Gap.Erase.Data H x} {f : PrimeWindows.Gap.Form.Vec} {η : ℝ},
  PrimeWindows.Gap.RootBasis.Late x →
    1 < x →
      PrimeWindows.Gap.RootBasis.Lip φ L →
        (∀ i ∈ H, i ≤ PrimeWindows.Gap.Localize.cutoff x) →
          34 ≤ PrimeWindows.Gap.Localize.cutoff x →
            H.card = 34 →
              PrimeWindows.Gap.Admissible H →
                2 * A ≤ x →
                  (∀ i ∈ H, i ≤ A) →
                    PrimeWindows.Gap.Frequency.Narrow φ →
                      PrimeWindows.Gap.Frequency.Model d.roots f K β →
                        0 < β →
                          β ≤ 1 / 6 →
                            PrimeWindows.Gap.RootBasis.err (PrimeWindows.Gap.Localize.cutoff x) ≤ 1 →
                              0 < PrimeWindows.Gap.Frequency.depth β x →
                                34 * PrimeWindows.Gap.Frequency.boundOne x K L β ≤ η / 8 →
                                  η < (PrimeWindows.Gap.Frequency.alt φ d).pairMass →
                                    (PrimeWindows.Gap.Bare.energy (PrimeWindows.Gap.Frequency.activeSet H φ x)
                                          (PrimeWindows.Gap.Frequency.densityAt H φ x) fun n =>
                                          d.y₁ n - PrimeWindows.Gap.Erase.full d.roots n f) ≤
                                        η / 8 →
                                      ∃ T,
                                        PrimeWindows.Gap.Frequency.Starts H T A (PrimeWindows.Gap.Frequency.depth β x) x
                                          (PrimeWindows.Gap.Frequency.rate η K L β)

@PrimeWindows.Gap.Frequency.earned : ∀ {H : Finset ℕ} {φ : PrimeWindows.Gap.Localize.Test}
  {D : (t : ℕ) → PrimeWindows.Gap.Erase.Data H t},
  PrimeWindows.Gap.Admissible H →
    PrimeWindows.Gap.Frequency.Common φ D →
      ∀ᶠ (x : ℕ) in Filter.atTop,
        PrimeWindows.Gap.Frequency.reserve0 < (PrimeWindows.Gap.Frequency.old φ (D x)).pairMass ∧
          PrimeWindows.Gap.Frequency.reserve1 < (PrimeWindows.Gap.Frequency.alt φ (D x)).pairMass

@PrimeWindows.Gap.Frequency.supply : ∀ {H : Finset ℕ} {φ : PrimeWindows.Gap.Localize.Test} {L K : ℝ} {A : ℕ} {β : ℝ}
  {D : (t : ℕ) → PrimeWindows.Gap.Erase.Data H t} {η : ℝ},
  0 < η →
    PrimeWindows.Gap.Admissible H →
      (∀ i ∈ H, i ≤ A) →
        PrimeWindows.Gap.Frequency.Narrow φ →
          PrimeWindows.Gap.RootBasis.Lip φ L →
            PrimeWindows.Gap.Frequency.Limited D →
              (∃ᶠ (x : ℕ) in Filter.atTop, η < (PrimeWindows.Gap.Frequency.alt φ (D x)).pairMass) →
                PrimeWindows.Gap.Frequency.Approx η D K β →
                  0 < β →
                    β ≤ 1 / 2240 →
                      PrimeWindows.Gap.Frequency.mainLoss K β < η / 8 →
                        PrimeWindows.Gap.Frequency.Population H A β (PrimeWindows.Gap.Frequency.rate η K L β)

@PrimeWindows.Gap.Frequency.joint : ∀ {H : Finset ℕ} {φ : PrimeWindows.Gap.Localize.Test}
  {D : (t : ℕ) → PrimeWindows.Gap.Erase.Data H t},
  PrimeWindows.Gap.Admissible H →
    PrimeWindows.Gap.Frequency.Narrow φ →
      PrimeWindows.Gap.Frequency.Common φ D →
        (∃ K,
            ∀ (β : ℝ),
              0 < β → β ≤ 1 / 2240 → PrimeWindows.Gap.Frequency.Approx PrimeWindows.Gap.Frequency.reserve1 D K β) →
          PrimeWindows.Gap.Extract.Meets PrimeWindows.Gap.Flanks.Follows H

PrimeWindows.Gap.Frequency.frequency_rows : PrimeWindows.Gap.Frequency.Inputs →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Flanks.Follows ∧
    PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Extract.After

@PrimeWindows.Gap.Frequency.analytic_from_common : ∀ {H : Finset ℕ} {φ : PrimeWindows.Gap.Localize.Test}
  {D : (t : ℕ) → PrimeWindows.Gap.Erase.Data H t} (adm : PrimeWindows.Gap.Admissible H),
  PrimeWindows.Gap.Frequency.Common φ D →
    PrimeWindows.Gap.TrialBounds.Analytic φ (PrimeWindows.Gap.OneProgression.chosen adm) D

@PrimeWindows.Gap.Frequency.toll_interval : ∀ {u : ℝ} {P : Finset ℕ},
  (∀ p ∈ P, Nat.Prime p) →
    ∀ (n : ℕ),
      (∀ p ∈ P, u ≤ Real.log ↑p ∧ Real.log ↑p ≤ u + ↑n) → ∑ p ∈ P, PrimeWindows.Gap.Frequency.toll p ≤ 20 * (↑n + 1)

@PrimeWindows.Gap.Frequency.per_prime : ∀ {H R : Finset ℕ} {x p : ℕ} {F : ℕ → ℕ → PrimeWindows.Gap.RootBasis.Site H},
  PrimeWindows.Gap.RootBasis.Visible (PrimeWindows.Gap.RootBasis.allPrimes x) R F →
    H.card = 34 →
      p ∈ PrimeWindows.Gap.RootBasis.allPrimes x →
        PrimeWindows.Gap.Frequency.Down x p R F →
          ∀ (z u : ℝ),
            ∑ i ∈ R, PrimeWindows.Gap.Frequency.spend x (F i) z u * PrimeWindows.Gap.Frequency.heightAt p (F i p) ≤
              ∑ j ∈ R,
                35 *
                  (PrimeWindows.Gap.Frequency.coeff x (F j) *
                    PrimeWindows.Gap.Frequency.ticketCost (z - PrimeWindows.Gap.Frequency.heightOf x (F j)) u p)

@PrimeWindows.Gap.Frequency.scale_strip : ∀ {H R : Finset ℕ} {x : ℕ} {F : ℕ → ℕ → PrimeWindows.Gap.RootBasis.Site H}
  {u : ℝ},
  PrimeWindows.Gap.RootBasis.Late x →
    H.card = 34 →
      PrimeWindows.Gap.RootBasis.Visible (PrimeWindows.Gap.RootBasis.allPrimes x) R F →
        PrimeWindows.Gap.Frequency.Hereditary x R F →
          ∀ (z : ℝ),
            0 ≤ u →
              z * ∑ i ∈ R, PrimeWindows.Gap.Frequency.strip x (F i) z u ≤
                PrimeWindows.Gap.Frequency.stripPrice * (u + 2 / Real.log ↑x)

@PrimeWindows.Gap.Frequency.ramp_step : ∀ {K u v δ : ℝ},
  0 < δ →
    0 < K →
      0 ≤ v →
        ∀ {b c : ℝ},
          |b| ≤ K →
            |c| ≤ K →
              (PrimeWindows.Gap.Frequency.loEdge ≤ u → u + v ≤ PrimeWindows.Gap.Frequency.hiEdge → |b - c| ≤ K * v) →
                |b * PrimeWindows.Gap.Frequency.ramp δ u - c * PrimeWindows.Gap.Frequency.ramp δ (u + v)| ≤
                  PrimeWindows.Gap.Frequency.slope K δ * v

@PrimeWindows.Gap.Frequency.build_model : ∀ {H : Finset ℕ} {x : ℕ} {K δ : ℝ} {d : PrimeWindows.Gap.Erase.Data H x}
  {β : ℝ},
  PrimeWindows.Gap.RootBasis.Late x →
    PrimeWindows.Gap.Frequency.Profile d K →
      0 < δ →
        β ≤ 1 / 2240 →
          PrimeWindows.Gap.Frequency.Model d.roots (PrimeWindows.Gap.Frequency.truncatedV d δ)
            (PrimeWindows.Gap.Frequency.slope K δ) β

@PrimeWindows.Gap.Frequency.both_strips : ∀ {H : Finset ℕ} {x : ℕ} {K δ : ℝ} {d : PrimeWindows.Gap.Erase.Data H x},
  PrimeWindows.Gap.RootBasis.Late x →
    PrimeWindows.Gap.Frequency.Profile d K →
      H.card = 34 →
        0 < δ →
          2 / Real.log ↑x ≤ δ →
            δ ≤ 1 / 100 →
              PrimeWindows.Gap.TrialBounds.pair d (d.V - PrimeWindows.Gap.Frequency.truncatedV d δ)
                  (d.V - PrimeWindows.Gap.Frequency.truncatedV d δ) ≤
                80 * K ^ 2 * PrimeWindows.Gap.Frequency.stripPrice * δ

@PrimeWindows.Gap.Frequency.remove_approx : ∀ {H : Finset ℕ} {D : (t : ℕ) → PrimeWindows.Gap.Erase.Data H t} {η : ℝ},
  0 < η →
    H.card = 34 →
      PrimeWindows.Gap.Frequency.RegularV D →
        ∃ K, ∀ (β : ℝ), 0 < β → β ≤ 1 / 2240 → PrimeWindows.Gap.Frequency.Approx η D K β

PrimeWindows.Gap.Frequency.shared_rows : (∀ (H : Finset ℕ),
    H.card = 34 →
      PrimeWindows.Gap.Admissible H →
        ∃ φ D,
          PrimeWindows.Gap.Frequency.Narrow φ ∧
            PrimeWindows.Gap.Frequency.Common φ D ∧ PrimeWindows.Gap.Frequency.RegularV D) →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Flanks.Follows ∧
    PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Extract.After

@PrimeWindows.Gap.Frequency.uniform_index : ∀ {allowed : ℕ → Finset ℕ} {cutoff : ℕ → ℕ},
  Filter.Tendsto cutoff Filter.atTop Filter.atTop →
    (∀ (t : ℕ), (allowed t).Nonempty) →
      ∀ (A : ℕ → ℕ → Prop),
        (∀ (c : ℕ → ℕ), (∀ (t : ℕ), c t ∈ allowed t) → ∀ᶠ (x : ℕ) in Filter.atTop, A x (c (cutoff x))) →
          ∀ᶠ (x : ℕ) in Filter.atTop, ∀ i ∈ allowed (cutoff x), A x i

PrimeWindows.Gap.Frequency.reduced : (∀ (H : Finset ℕ),
    H.card = 34 →
      PrimeWindows.Gap.Admissible H →
        ∃ φ D,
          PrimeWindows.Gap.Frequency.Narrow φ ∧
            PrimeWindows.Gap.Frequency.PerWheel φ D ∧ PrimeWindows.Gap.Frequency.RegularV D) →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Flanks.Follows ∧
    PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Extract.After

@PrimeWindows.Gap.Frequency.best_of_two : ∀ {H : Finset ℕ} {x : ℕ} (φ : PrimeWindows.Gap.Localize.Test)
  (d : PrimeWindows.Gap.Erase.Data H x),
  max (PrimeWindows.Gap.Frequency.gain φ d d.W)
      (PrimeWindows.Gap.Frequency.gain φ d (PrimeWindows.Gap.TrialBounds.changed d)) ≤
    PrimeWindows.Gap.Frequency.gain φ d (PrimeWindows.Gap.Frequency.cheaper d)

@PrimeWindows.Gap.Frequency.pay : ∀ {H : Finset ℕ} {x : ℕ},
  H.card = 34 →
    ∀ (d : PrimeWindows.Gap.Erase.Data H x) (φ : PrimeWindows.Gap.Localize.Test),
      PrimeWindows.Gap.Frequency.gain φ d (PrimeWindows.Gap.Frequency.cheaper d) ≤
        58.535337766 * (PrimeWindows.Gap.Frequency.alt φ d).pairMass

@PrimeWindows.Gap.Frequency.from_net : ∀ {H : Finset ℕ} {φ : PrimeWindows.Gap.Localize.Test}
  {D : (t : ℕ) → PrimeWindows.Gap.Erase.Data H t},
  PrimeWindows.Gap.Frequency.Narrow φ →
    H.card = 34 →
      PrimeWindows.Gap.Admissible H →
        PrimeWindows.Gap.Frequency.RegularV D →
          PrimeWindows.Gap.Frequency.Advantage φ D → PrimeWindows.Gap.Extract.Meets PrimeWindows.Gap.Flanks.Follows H

@PrimeWindows.Gap.Frequency.from_primary : ∀ {H : Finset ℕ} {φ : PrimeWindows.Gap.Localize.Test}
  {D : (t : ℕ) → PrimeWindows.Gap.Erase.Data H t},
  PrimeWindows.Gap.Admissible H → PrimeWindows.Gap.Frequency.Primary φ D → PrimeWindows.Gap.Frequency.Advantage φ D

PrimeWindows.Gap.Frequency.threshold : (∀ (H : Finset ℕ),
    H.card = 34 →
      PrimeWindows.Gap.Admissible H →
        ∃ φ D,
          PrimeWindows.Gap.Frequency.Narrow φ ∧
            PrimeWindows.Gap.Frequency.RegularV D ∧ PrimeWindows.Gap.Frequency.Advantage φ D) →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Flanks.Follows ∧
    PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Extract.After

PrimeWindows.Gap.Frequency.cited_rows : (∀ (H : Finset ℕ),
    H.card = 34 →
      PrimeWindows.Gap.Admissible H →
        ∃ φ D,
          PrimeWindows.Gap.Frequency.Narrow φ ∧
            PrimeWindows.Gap.Frequency.RegularV D ∧ PrimeWindows.Gap.Frequency.Primary φ D) →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Flanks.Follows ∧
    PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Extract.After

@PrimeWindows.Gap.Frequency.FullRoots.legal : ∀ {x : ℕ},
  PrimeWindows.Gap.RootBasis.Late x →
    ∀ (H : Finset ℕ), PrimeWindows.Gap.RootBasis.Legal (PrimeWindows.Gap.Frequency.FullRoots.roots H x)

@PrimeWindows.Gap.Frequency.FullRoots.realize : ∀ {H : Finset ℕ} {x : ℕ} {w : ℕ → PrimeWindows.Gap.RootBasis.Site H},
  PrimeWindows.Gap.RootBasis.Late x →
    PrimeWindows.Gap.Frequency.FullRoots.Allowed x w →
      ∃ i ∈ (PrimeWindows.Gap.Frequency.FullRoots.roots H x).labels,
        ∀ p ∈ PrimeWindows.Gap.RootBasis.allPrimes x,
          PrimeWindows.Gap.RootBasis.assign (PrimeWindows.Gap.Frequency.FullRoots.roots H x) i p = w p

@PrimeWindows.Gap.Frequency.FullRoots.hereditary : ∀ {x : ℕ} (H : Finset ℕ),
  PrimeWindows.Gap.RootBasis.Late x →
    PrimeWindows.Gap.Frequency.Hereditary x (PrimeWindows.Gap.Frequency.FullRoots.roots H x).labels
      (PrimeWindows.Gap.Frequency.FullRoots.word H x)

@PrimeWindows.Gap.Frequency.FullRoots.insert_one : ∀ {H : Finset ℕ} {x p j : ℕ},
  PrimeWindows.Gap.RootBasis.Late x →
    p ∈ PrimeWindows.Gap.Frequency.tested x (1 / 2240) →
      j ∈
          PrimeWindows.Gap.Frequency.base (PrimeWindows.Gap.Frequency.FullRoots.roots H x).labels
            (PrimeWindows.Gap.Frequency.FullRoots.word H x) p →
        ∀ (s : ↥H),
          PrimeWindows.Gap.Frequency.axis x (PrimeWindows.Gap.Frequency.FullRoots.word H x j) +
                PrimeWindows.Gap.Frequency.spanAt x p ≤
              PrimeWindows.Gap.Frequency.hiEdge →
            ∃
              i ∈
                PrimeWindows.Gap.Frequency.group x p (PrimeWindows.Gap.Frequency.FullRoots.roots H x).labels
                  (PrimeWindows.Gap.Frequency.FullRoots.word H x) j,
              PrimeWindows.Gap.Frequency.FullRoots.word H x i p = some s ∧
                ∀ (v : PrimeWindows.Gap.Form.Vec),
                  PrimeWindows.Gap.Frequency.entry x p (PrimeWindows.Gap.Frequency.FullRoots.roots H x).labels
                      (PrimeWindows.Gap.Frequency.FullRoots.word H x) v j (some s) =
                    v i

@PrimeWindows.Gap.Frequency.FullRoots.point_step : ∀ {H : Finset ℕ} {x p i j : ℕ} {R : Finset ℕ}
  {F : ℕ → ℕ → PrimeWindows.Gap.RootBasis.Site H},
  PrimeWindows.Gap.RootBasis.Late x →
    p ∈ PrimeWindows.Gap.RootBasis.allPrimes x →
      j ∈ PrimeWindows.Gap.Frequency.base R F p →
        i ∈ PrimeWindows.Gap.Frequency.group x p R F j →
          ∀ {s : ↥H},
            F i p = some s →
              dist (PrimeWindows.Gap.Frequency.FullRoots.point x (F j))
                  (PrimeWindows.Gap.Frequency.FullRoots.point x (F i)) ≤
                PrimeWindows.Gap.Frequency.spanAt x p

PrimeWindows.Gap.Frequency.FullRoots.regular : ∀ (v : PrimeWindows.Gap.Frequency.FullRoots.Table) (H : Finset ℕ),
  PrimeWindows.Gap.Frequency.FullRoots.Good (PrimeWindows.Gap.Frequency.FullRoots.formula v)

@PrimeWindows.Gap.Frequency.FullRoots.coordinate : ∀ {H : Finset ℕ} {x i : ℕ},
  PrimeWindows.Gap.RootBasis.Late x →
    i ∈ (PrimeWindows.Gap.Frequency.FullRoots.roots H x).labels →
      ∀ (s : ↥H),
        PrimeWindows.Gap.Frequency.FullRoots.sizeAt x (PrimeWindows.Gap.Frequency.FullRoots.word H x i) s =
          Real.log ↑((PrimeWindows.Gap.Frequency.FullRoots.roots H x).atMark i ↑s) / Real.log ↑x

PrimeWindows.Gap.Frequency.FullRoots.nodal : ∀ (a : Fin 106 → ℝ) (k : Fin 106),
  ∑ j, a j * PrimeWindows.Gap.Frequency.FullRoots.hat (↑j) (PrimeWindows.Gap.Frequency.FullRoots.knot ↑k) = a k

PrimeWindows.Gap.Frequency.FullRoots.outer_valid : ∀ (H : Finset ℕ) (v : PrimeWindows.Gap.Frequency.FullRoots.Table)
  (o : ℕ → PrimeWindows.Gap.Frequency.FullRoots.Other),
  PrimeWindows.Gap.Frequency.RegularV (PrimeWindows.Gap.Frequency.FullRoots.data H v o)

PrimeWindows.Gap.Frequency.FullRoots.frequency : (∀ (H : Finset ℕ),
    H.card = 34 → PrimeWindows.Gap.Admissible H → PrimeWindows.Gap.Frequency.FullRoots.Signal H) →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Flanks.Follows ∧
    PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Extract.After

PrimeWindows.Gap.Frequency.FullRoots.via_means : (∀ (H : Finset ℕ),
    H.card = 34 →
      PrimeWindows.Gap.Admissible H →
        ∃ v o,
          PrimeWindows.Gap.Frequency.Primary PrimeWindows.Gap.Frequency.FullRoots.fixedTest
            (PrimeWindows.Gap.Frequency.FullRoots.data H v o)) →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Flanks.Follows ∧
    PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Extract.After

PrimeWindows.Gap.Frequency.FullRoots.via_joint : (∀ (H : Finset ℕ),
    H.card = 34 →
      PrimeWindows.Gap.Admissible H →
        ∃ v o,
          PrimeWindows.Gap.Frequency.Common PrimeWindows.Gap.Frequency.FullRoots.fixedTest
            (PrimeWindows.Gap.Frequency.FullRoots.data H v o)) →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Flanks.Follows ∧
    PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Extract.After

PrimeWindows.Gap.Frequency.FullRoots.many : (∀ (H : Finset ℕ),
    H.card = 34 → PrimeWindows.Gap.Admissible H → PrimeWindows.Gap.Frequency.FullRoots.Signal H) →
  5565 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Flanks.Follows 0 1000000 ∧
    5565 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Extract.After 0 1000000

PrimeWindows.Gap.Extract.Modular.from_average : (∀ (H : Finset ℕ),
    H.card = 34 →
      PrimeWindows.Gap.Admissible H →
        ∃ v o,
          PrimeWindows.Gap.Frequency.Primary PrimeWindows.Gap.Frequency.FullRoots.fixedTest
            (PrimeWindows.Gap.Frequency.FullRoots.data H v o)) →
  5596 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Flanks.Follows 0 1000000 ∧
    PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Flanks.Follows

PrimeWindows.Gap.Extract.Modular.arbitrary : PrimeWindows.Gap.DHL 34 →
  5596 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Progression.Smooth.Pair 0 1000000

@PrimeWindows.Gap.Frequency.Selective.net_le : ∀ {H : Finset ℕ} {x : ℕ} (φ : PrimeWindows.Gap.Localize.Test)
  (d : PrimeWindows.Gap.Erase.Data H x),
  PrimeWindows.Gap.Frequency.gain φ d (PrimeWindows.Gap.Frequency.cheaper d) ≤
    PrimeWindows.Gap.Frequency.Selective.useful φ d

@PrimeWindows.Gap.Frequency.Selective.dominates : ∀ {H : Finset ℕ} {x : ℕ} (φ : PrimeWindows.Gap.Localize.Test)
  (d : PrimeWindows.Gap.Erase.Data H x) (i : ℕ),
  max 0 (PrimeWindows.Gap.Frequency.Selective.score φ d i) ≤
    PrimeWindows.Gap.TrialBounds.avg x φ (fun x => i) fun n => max 0 (PrimeWindows.Gap.Frequency.Selective.excess d n)

@PrimeWindows.Gap.Frequency.Selective.pay_useful : ∀ {H : Finset ℕ} {x : ℕ},
  H.card = 34 →
    ∀ (d : PrimeWindows.Gap.Erase.Data H x) (φ : PrimeWindows.Gap.Localize.Test),
      PrimeWindows.Gap.Frequency.Selective.useful φ d ≤ 58.535337766 * (PrimeWindows.Gap.Frequency.alt φ d).pairMass

@PrimeWindows.Gap.Frequency.Selective.holds : ∀ {H : Finset ℕ} {φ : PrimeWindows.Gap.Localize.Test}
  {D : (t : ℕ) → PrimeWindows.Gap.Erase.Data H t},
  PrimeWindows.Gap.Frequency.Narrow φ →
    H.card = 34 →
      PrimeWindows.Gap.Admissible H →
        PrimeWindows.Gap.Frequency.RegularV D →
          ∀ {η : ℝ},
            0 < η →
              (∃ᶠ (x : ℕ) in Filter.atTop, η < PrimeWindows.Gap.Frequency.Selective.useful φ (D x)) →
                PrimeWindows.Gap.Extract.Meets PrimeWindows.Gap.Flanks.Follows H

@PrimeWindows.Gap.Frequency.Selective.max_value : ∀ {H : Finset ℕ} {x : ℕ} {φ : PrimeWindows.Gap.Localize.Test}
  {d : PrimeWindows.Gap.Erase.Data H x} {S : Finset ℕ},
  S ⊆ PrimeWindows.Gap.Frequency.samples H x →
    PrimeWindows.Gap.Frequency.Selective.value φ d S ≤ PrimeWindows.Gap.Frequency.Selective.useful φ d

@PrimeWindows.Gap.Frequency.Selective.selected : ∀ {H : Finset ℕ} {x : ℕ} (φ : PrimeWindows.Gap.Localize.Test)
  (d : PrimeWindows.Gap.Erase.Data H x),
  PrimeWindows.Gap.Frequency.Selective.value φ d
      ({i ∈ PrimeWindows.Gap.Frequency.samples H x | 0 < PrimeWindows.Gap.Frequency.Selective.score φ d i}) =
    PrimeWindows.Gap.Frequency.Selective.useful φ d

@PrimeWindows.Gap.Frequency.Selective.lower : ∀ {H : Finset ℕ} {φ : PrimeWindows.Gap.Localize.Test}
  (D : (t : ℕ) → PrimeWindows.Gap.Erase.Data H t) (x i : ℕ) {c : ℝ} {w : ℕ → ℝ},
  (∀ (n : ℕ), PrimeWindows.Gap.Frequency.cheaper (D x) n ≤ w n) →
    c + PrimeWindows.Gap.TrialBounds.avg x φ (fun x => i) w ≤ PrimeWindows.Gap.Erase.charge φ (fun x => i) (D x) →
      c ≤ PrimeWindows.Gap.Frequency.Selective.score φ (D x) i

@PrimeWindows.Gap.Frequency.Selective.mass_share : ∀ {H : Finset ℕ} {x : ℕ} {φ : PrimeWindows.Gap.Localize.Test}
  {d : PrimeWindows.Gap.Erase.Data H x},
  PrimeWindows.Gap.Admissible H →
    ∀ {S : Finset ℕ},
      S ⊆ PrimeWindows.Gap.Frequency.samples H x →
        ∀ {r c : ℝ},
          r * ↑(PrimeWindows.Gap.Frequency.samples H x).card ≤ ↑S.card →
            0 ≤ c →
              (∀ i ∈ S, c ≤ PrimeWindows.Gap.Frequency.Selective.score φ d i) →
                r * c ≤ PrimeWindows.Gap.Frequency.Selective.useful φ d

@PrimeWindows.Gap.Frequency.Selective.frequent : ∀ {H : Finset ℕ} {φ : PrimeWindows.Gap.Localize.Test}
  {D : (t : ℕ) → PrimeWindows.Gap.Erase.Data H t},
  PrimeWindows.Gap.Frequency.Narrow φ →
    H.card = 34 →
      PrimeWindows.Gap.Admissible H →
        PrimeWindows.Gap.Frequency.RegularV D →
          ∀ {r c : ℝ},
            0 < r →
              0 < c →
                (∃ᶠ (x : ℕ) in Filter.atTop,
                    ∃ S ⊆ PrimeWindows.Gap.Frequency.samples H x,
                      r * ↑(PrimeWindows.Gap.Frequency.samples H x).card ≤ ↑S.card ∧
                        ∀ i ∈ S, c ≤ PrimeWindows.Gap.Frequency.Selective.score φ (D x) i) →
                  PrimeWindows.Gap.Extract.Meets PrimeWindows.Gap.Flanks.Follows H

@PrimeWindows.Gap.Frequency.Selective.under_joint : ∀ {H : Finset ℕ} {x : ℕ} {φ : PrimeWindows.Gap.Localize.Test}
  {D : (t : ℕ) → PrimeWindows.Gap.Erase.Data H t} {i : ℕ} {s : PrimeWindows.Gap.Schur.Losses},
  PrimeWindows.Gap.TrialBounds.Moments (D x) φ (fun x => i) s →
    PrimeWindows.Gap.Recompute.adjusted s ≤ PrimeWindows.Gap.Erase.charge φ (fun x => i) (D x) →
      2488801252e-14 ≤ PrimeWindows.Gap.Frequency.Selective.score φ (D x) i

@PrimeWindows.Gap.Frequency.Selective.under_either : ∀ {H : Finset ℕ} {x : ℕ} {φ : PrimeWindows.Gap.Localize.Test}
  {D : (t : ℕ) → PrimeWindows.Gap.Erase.Data H t} {i : ℕ},
  PrimeWindows.Gap.Frequency.Selective.Good φ (D x) i →
    631105459e-14 ≤ PrimeWindows.Gap.Frequency.Selective.score φ (D x) i

@PrimeWindows.Gap.Frequency.Selective.obtain_pair : ∀ {H : Finset ℕ} {φ : PrimeWindows.Gap.Localize.Test}
  {D : (t : ℕ) → PrimeWindows.Gap.Erase.Data H t},
  PrimeWindows.Gap.Frequency.Narrow φ →
    H.card = 34 →
      PrimeWindows.Gap.Admissible H →
        PrimeWindows.Gap.Frequency.RegularV D →
          PrimeWindows.Gap.Frequency.Selective.Portion φ D →
            PrimeWindows.Gap.Extract.Meets PrimeWindows.Gap.Flanks.Follows H

@PrimeWindows.Gap.Frequency.Selective.full_grants : ∀ {H : Finset ℕ} {φ : PrimeWindows.Gap.Localize.Test}
  {D : (t : ℕ) → PrimeWindows.Gap.Erase.Data H t},
  PrimeWindows.Gap.Admissible H →
    PrimeWindows.Gap.Frequency.Primary φ D → PrimeWindows.Gap.Frequency.Selective.Portion φ D

@PrimeWindows.Gap.Frequency.Selective.common_grants : ∀ {H : Finset ℕ} {φ : PrimeWindows.Gap.Localize.Test}
  {D : (t : ℕ) → PrimeWindows.Gap.Erase.Data H t},
  PrimeWindows.Gap.Frequency.Common φ D → PrimeWindows.Gap.Frequency.Selective.Portion φ D

@PrimeWindows.Gap.Frequency.Selective.by_portion : ∀ {H : Finset ℕ} {v : PrimeWindows.Gap.Frequency.FullRoots.Table}
  {o : ℕ → PrimeWindows.Gap.Frequency.FullRoots.Other},
  PrimeWindows.Gap.Admissible H →
    PrimeWindows.Gap.Frequency.Selective.Portion PrimeWindows.Gap.Frequency.FullRoots.fixedTest
        (PrimeWindows.Gap.Frequency.FullRoots.data H v o) →
      PrimeWindows.Gap.Frequency.Selective.Enough H

@PrimeWindows.Gap.Frequency.Selective.by_signal : ∀ {H : Finset ℕ},
  PrimeWindows.Gap.Frequency.FullRoots.Signal H → PrimeWindows.Gap.Frequency.Selective.Enough H

PrimeWindows.Gap.Frequency.Selective.capture : (∀ (H : Finset ℕ),
    H.card = 34 → PrimeWindows.Gap.Admissible H → PrimeWindows.Gap.Frequency.Selective.Enough H) →
  PrimeWindows.Gap.Extract.Captures PrimeWindows.Gap.Flanks.Follows

PrimeWindows.Gap.Frequency.Selective.combined : (∀ (H : Finset ℕ),
    H.card = 34 → PrimeWindows.Gap.Admissible H → PrimeWindows.Gap.Frequency.Selective.Enough H) →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Flanks.Follows ∧
    PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Extract.After ∧
      5596 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Flanks.Follows 0 1000000 ∧
        5596 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Extract.After 0 1000000

PrimeWindows.Gap.Frequency.Selective.via_mixture : (∀ (H : Finset ℕ),
    H.card = 34 →
      PrimeWindows.Gap.Admissible H →
        ∃ v o,
          PrimeWindows.Gap.Frequency.Selective.Portion PrimeWindows.Gap.Frequency.FullRoots.fixedTest
            (PrimeWindows.Gap.Frequency.FullRoots.data H v o)) →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Flanks.Follows ∧
    PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Extract.After ∧
      5596 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Flanks.Follows 0 1000000 ∧
        5596 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Extract.After 0 1000000

@PrimeWindows.Gap.Frequency.Selective.mem_pool : ∀ {S H : Finset ℕ},
  H ∈ PrimeWindows.Gap.Frequency.Selective.pool S ↔ PrimeWindows.Gap.Extract.Modular.Next.Fresh S 1000000 H

@PrimeWindows.Gap.Frequency.Selective.nonempty : ∀ {S : Finset ℕ},
  S.card < 5596 → (PrimeWindows.Gap.Frequency.Selective.pool S).Nonempty

@PrimeWindows.Gap.Frequency.Selective.one : ∀ {H : Finset ℕ},
  H.card = 34 →
    PrimeWindows.Gap.Admissible H →
      PrimeWindows.Gap.Frequency.Selective.Enough H → PrimeWindows.Gap.Extract.Meets PrimeWindows.Gap.Flanks.Follows H

PrimeWindows.Gap.Frequency.Selective.size : ∀ (E : ℕ → Prop),
  (PrimeWindows.Gap.Frequency.Selective.known E).card = PrimeWindows.Gap.Extract.Tally E 0 1000000

@PrimeWindows.Gap.Frequency.Selective.blocked : ∀ {H : Finset ℕ} {E : ℕ → Prop},
  H ∈ PrimeWindows.Gap.Frequency.Selective.pool (PrimeWindows.Gap.Frequency.Selective.known E) →
    ¬PrimeWindows.Gap.Extract.Meets E H

@PrimeWindows.Gap.Frequency.Selective.zero : ∀ {H : Finset ℕ} {E : ℕ → Prop},
  (∀ (d : ℕ), PrimeWindows.Gap.Flanks.Follows d → E d) →
    H ∈ PrimeWindows.Gap.Frequency.Selective.pool (PrimeWindows.Gap.Frequency.Selective.known E) →
      ¬PrimeWindows.Gap.Frequency.Selective.Enough H

@PrimeWindows.Gap.Frequency.Selective.obstruction : ∀ {E : ℕ → Prop},
  (∀ (d : ℕ), PrimeWindows.Gap.Flanks.Follows d → E d) →
    PrimeWindows.Gap.Extract.Tally E 0 1000000 < 5596 →
      ∃ S,
        S.card < 5596 ∧
          (PrimeWindows.Gap.Frequency.Selective.pool S).Nonempty ∧
            (∀ H ∈ PrimeWindows.Gap.Frequency.Selective.pool S, ¬PrimeWindows.Gap.Frequency.Selective.Enough H) ∧
              ∀ (v : Finset ℕ → PrimeWindows.Gap.Frequency.FullRoots.Table)
                (o : Finset ℕ → ℕ → PrimeWindows.Gap.Frequency.FullRoots.Other) (e : ℝ),
                0 < e →
                  ∀ᶠ (x : ℕ) in Filter.atTop,
                    ∀ H ∈ PrimeWindows.Gap.Frequency.Selective.pool S,
                      PrimeWindows.Gap.Frequency.Selective.useful PrimeWindows.Gap.Frequency.FullRoots.fixedTest
                          (PrimeWindows.Gap.Frequency.FullRoots.data H (v H) (o H) x) ≤
                        e

PrimeWindows.Gap.Frequency.Selective.adaptive : (∀ (S : Finset ℕ),
    S.card < 5596 → ∃ H ∈ PrimeWindows.Gap.Frequency.Selective.pool S, PrimeWindows.Gap.Frequency.Selective.Enough H) →
  5596 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Flanks.Follows 0 1000000 ∧
    5596 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Extract.After 0 1000000

@PrimeWindows.Gap.Frequency.Selective.moves : ∀ {S : Finset ℕ},
  PrimeWindows.Gap.Frequency.Selective.moving S ↔
    ∃ H ∈ PrimeWindows.Gap.Frequency.Selective.pool S, PrimeWindows.Gap.Frequency.Selective.Enough H

PrimeWindows.Gap.Frequency.Selective.by_moving : (∀ (S : Finset ℕ),
    S.card < 5596 → PrimeWindows.Gap.Frequency.Selective.moving S) →
  5596 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Flanks.Follows 0 1000000 ∧
    5596 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Extract.After 0 1000000

PrimeWindows.Gap.Frequency.Selective.from_density : (∀ (S : Finset ℕ),
    S.card < 5596 →
      ∃ H ∈ PrimeWindows.Gap.Frequency.Selective.pool S,
        ∃ v o,
          PrimeWindows.Gap.Frequency.Selective.Portion PrimeWindows.Gap.Frequency.FullRoots.fixedTest
            (PrimeWindows.Gap.Frequency.FullRoots.data H v o)) →
  5596 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Flanks.Follows 0 1000000 ∧
    5596 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Extract.After 0 1000000

@PrimeWindows.Gap.Frequency.Selective.credit : ∀ {H : Finset ℕ},
  H.card = 34 →
    ∀ (v : PrimeWindows.Gap.Frequency.FullRoots.Table) (o : ℕ → PrimeWindows.Gap.Frequency.FullRoots.Other) (x : ℕ)
      (φ : PrimeWindows.Gap.Localize.Test),
      PrimeWindows.Gap.Frequency.Selective.useful φ (PrimeWindows.Gap.Frequency.FullRoots.data H v o x) ≤
        PrimeWindows.Gap.Frequency.Selective.pooledBank φ H x v

@PrimeWindows.Gap.Frequency.Selective.bank_cap : ∀ {H : Finset ℕ} {x : ℕ} {φ : PrimeWindows.Gap.Localize.Test},
  H.card = 34 →
    ∀ (v : PrimeWindows.Gap.Frequency.FullRoots.Table) (o : PrimeWindows.Gap.Frequency.FullRoots.Other) {n : ℕ},
      n ∈ PrimeWindows.Gap.Frequency.activeSet H φ x →
        PrimeWindows.Gap.Frequency.Selective.localCost H x v n o ≤
          if 1 < (PrimeWindows.Gap.Progression.hits H n).card then
            58.535337766 *
              (PrimeWindows.Gap.Frequency.FullRoots.data H v (fun x => PrimeWindows.Gap.Frequency.Selective.unitProbe)
                      x).y₁
                  n ^
                2
          else 0

@PrimeWindows.Gap.Frequency.Selective.pay_bank : ∀ {H : Finset ℕ},
  H.card = 34 →
    ∀ (v : PrimeWindows.Gap.Frequency.FullRoots.Table) (φ : PrimeWindows.Gap.Localize.Test) (x : ℕ),
      PrimeWindows.Gap.Frequency.Selective.pooledBank φ H x v ≤
        58.535337766 *
          (PrimeWindows.Gap.Frequency.alt φ
              (PrimeWindows.Gap.Frequency.FullRoots.data H v (fun x => PrimeWindows.Gap.Frequency.Selective.unitProbe)
                x)).pairMass

@PrimeWindows.Gap.Frequency.Selective.by_bank : ∀ {H : Finset ℕ} {φ : PrimeWindows.Gap.Localize.Test},
  PrimeWindows.Gap.Frequency.Narrow φ →
    H.card = 34 →
      PrimeWindows.Gap.Admissible H →
        ∀ {v : PrimeWindows.Gap.Frequency.FullRoots.Table} {η : ℝ},
          0 < η →
            (∃ᶠ (x : ℕ) in Filter.atTop, η < PrimeWindows.Gap.Frequency.Selective.pooledBank φ H x v) →
              PrimeWindows.Gap.Extract.Meets PrimeWindows.Gap.Flanks.Follows H

@PrimeWindows.Gap.Frequency.Selective.per_class : ∀ {H : Finset ℕ} {x : ℕ},
  H.card = 34 →
    ∀ {i : ℕ},
      i ∈ PrimeWindows.Gap.Frequency.samples H x →
        ∀ (v : PrimeWindows.Gap.Frequency.FullRoots.Table) (o : PrimeWindows.Gap.Frequency.FullRoots.Other)
          (φ : PrimeWindows.Gap.Localize.Test),
          max 0
              (PrimeWindows.Gap.Frequency.Selective.score φ
                (PrimeWindows.Gap.Frequency.FullRoots.data H v (fun x => o) x) i) ≤
            PrimeWindows.Gap.TrialBounds.avg x φ (fun x => i) (PrimeWindows.Gap.Frequency.Selective.bank H x v)

@PrimeWindows.Gap.Frequency.Selective.portions : ∀ {H : Finset ℕ} {x : ℕ} {φ : PrimeWindows.Gap.Localize.Test},
  H.card = 34 →
    PrimeWindows.Gap.Admissible H →
      ∀ {v : PrimeWindows.Gap.Frequency.FullRoots.Table} {S : Finset ℕ},
        S ⊆ PrimeWindows.Gap.Frequency.samples H x →
          ∀ {r c : ℝ},
            r * ↑(PrimeWindows.Gap.Frequency.samples H x).card ≤ ↑S.card →
              (∀ i ∈ S,
                  ∃ o,
                    c ≤
                      PrimeWindows.Gap.Frequency.Selective.score φ
                        (PrimeWindows.Gap.Frequency.FullRoots.data H v (fun x => o) x) i) →
                0 ≤ c → r * c ≤ PrimeWindows.Gap.Frequency.Selective.pooledBank φ H x v

@PrimeWindows.Gap.Frequency.Selective.separate : ∀ {H : Finset ℕ} {φ : PrimeWindows.Gap.Localize.Test},
  PrimeWindows.Gap.Frequency.Narrow φ →
    H.card = 34 →
      PrimeWindows.Gap.Admissible H →
        ∀ {v : PrimeWindows.Gap.Frequency.FullRoots.Table},
          PrimeWindows.Gap.Frequency.Selective.Mixture φ H v →
            PrimeWindows.Gap.Extract.Meets PrimeWindows.Gap.Flanks.Follows H

PrimeWindows.Gap.Frequency.Selective.all_separate : (∀ (H : Finset ℕ),
    H.card = 34 →
      PrimeWindows.Gap.Admissible H →
        ∃ v, PrimeWindows.Gap.Frequency.Selective.Mixture PrimeWindows.Gap.Frequency.FullRoots.fixedTest H v) →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Flanks.Follows ∧
    PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Extract.After ∧
      5596 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Flanks.Follows 0 1000000 ∧
        5596 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Extract.After 0 1000000

@PrimeWindows.Gap.Frequency.Selective.ceiling_if_short : ∀ {E : ℕ → Prop},
  (∀ (d : ℕ), PrimeWindows.Gap.Flanks.Follows d → E d) →
    PrimeWindows.Gap.Extract.Tally E 0 1000000 < 5596 →
      ∃ S,
        S.card < 5596 ∧
          (PrimeWindows.Gap.Frequency.Selective.pool S).Nonempty ∧
            ∀ (v : Finset ℕ → PrimeWindows.Gap.Frequency.FullRoots.Table) (e : ℝ),
              0 < e →
                ∀ᶠ (x : ℕ) in Filter.atTop,
                  ∀ H ∈ PrimeWindows.Gap.Frequency.Selective.pool S,
                    PrimeWindows.Gap.Frequency.Selective.pooledBank PrimeWindows.Gap.Frequency.FullRoots.fixedTest H x
                        (v H) ≤
                      e

PrimeWindows.Gap.Frequency.Selective.flexible_sizes : (∀ (S : Finset ℕ),
    S.card < 5596 → PrimeWindows.Gap.Frequency.Selective.flexible S) →
  5596 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Flanks.Follows 0 1000000 ∧
    5596 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Extract.After 0 1000000

PrimeWindows.Gap.Frequency.Selective.flexible_from_classes : (∀ (S : Finset ℕ),
    S.card < 5596 →
      ∃ H ∈ PrimeWindows.Gap.Frequency.Selective.pool S,
        ∃ v, PrimeWindows.Gap.Frequency.Selective.Mixture PrimeWindows.Gap.Frequency.FullRoots.fixedTest H v) →
  5596 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Flanks.Follows 0 1000000 ∧
    5596 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Extract.After 0 1000000
```

### E8

**The unconditional count is 3,509.** The [complete statement](../calculator/recurrence/Certified.lean) uses the [standalone replay](../calculator/recurrence/replay.sh). Its [axiom report](citations-e8.txt) includes both the proof of the prime input and the count. The 4.36 statements below include intermediate steps and the alternative 34-shift argument.

The finite avoidance theorem now covers any 5,595 prescribed gap sizes, using 34 marks up to one million. Recurrence of 5,596 sizes after arbitrarily long gaps uses the two-prime input of Song and Yue, Lemma 3.1115. The E10 rate needs the stronger common surplus.

```lean
PrimeWindows.Gap.Localize.count : PrimeWindows.Gap.Localize.Source →
  5555 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Extract.After 0 1000000

PrimeWindows.Gap.Published.consequences : PrimeWindows.Gap.Published.printed →
  PrimeWindows.Gap.Extract.Star PrimeWindows.Gap.Extract.After 181 ∧
    5555 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Extract.After 0 1000000 ∧
      (∀ (q : ℕ), 0 < q → ∃ j ∈ Finset.Icc 1 54, PrimeWindows.Gap.Extract.After (q * (6 * j))) ∧
        ∀ (r D : ℕ),
          PrimeWindows.Gap.Progression.Smooth.Fits r D →
            ∃ d ≤ D, PrimeWindows.Gap.Progression.Smooth.Regular r d ∧ PrimeWindows.Gap.Extract.After d

PrimeWindows.Gap.Flanks.package : PrimeWindows.Gap.Flanks.Universal →
  PrimeWindows.Gap.Extract.Star PrimeWindows.Gap.Flanks.Follows 181 ∧
    5555 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Flanks.Follows 0 1000000 ∧
      (∀ (q : ℕ), 0 < q → ∃ j ∈ Finset.Icc 1 54, PrimeWindows.Gap.Flanks.Follows (q * (6 * j))) ∧
        ∀ (r D : ℕ),
          PrimeWindows.Gap.Progression.Smooth.Fits r D →
            ∃ d ≤ D, PrimeWindows.Gap.Progression.Smooth.Regular r d ∧ PrimeWindows.Gap.Flanks.Follows d

@PrimeWindows.Gap.Form.pointwise_table : ∀ {b : PrimeWindows.Gap.Form.Vec},
  b 0 = 1 →
    ∀ (x y u v : ℝ),
      max 0 (PrimeWindows.Gap.Bare.Price.signed x y u v) + PrimeWindows.Gap.Form.allowance x y ≤
        PrimeWindows.Gap.Form.whole (PrimeWindows.Gap.Form.vector b x y u v)

@PrimeWindows.Gap.Erase.erase_column : ∀ {H : Finset ℕ} {x : ℕ} (R : PrimeWindows.Gap.Erase.Roots H x) {n i : ℕ},
  x < n →
    i ∈ PrimeWindows.Gap.Progression.hits H n →
      ∀ (f : PrimeWindows.Gap.Form.Vec), PrimeWindows.Gap.Erase.full R n f = PrimeWindows.Gap.Erase.reduced R n i f

@PrimeWindows.Gap.Erase.erase_average : ∀ {H : Finset ℕ} (φ : PrimeWindows.Gap.Localize.Test) (c : ℕ → ℕ)
  (d : (r : ℕ) → PrimeWindows.Gap.Erase.Data H r) (r : ℕ),
  PrimeWindows.Gap.Localize.primeSum H φ c (fun t => (d t).T) r = PrimeWindows.Gap.Erase.charge φ c (d r)

PrimeWindows.Gap.Erase.comparisons : PrimeWindows.Gap.Erase.Limits → PrimeWindows.Gap.Localize.Source

PrimeWindows.Gap.Erase.six_rows : PrimeWindows.Gap.Erase.Limits →
  5555 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Extract.After 0 1000000 ∧
    (∀ (q : ℕ), 0 < q → ∃ j ∈ Finset.Icc 1 54, PrimeWindows.Gap.Extract.After (q * (6 * j))) ∧
      (∃ d ≤ 1320, PrimeWindows.Gap.Progression.Smooth.Regular 37 d ∧ PrimeWindows.Gap.Extract.After d) ∧
        (∃ d ≤ 1080, PrimeWindows.Gap.Progression.Smooth.Regular 41 d ∧ PrimeWindows.Gap.Extract.After d) ∧
          (∃ d ≤ 456, PrimeWindows.Gap.Progression.Smooth.Regular 43 d ∧ PrimeWindows.Gap.Extract.After d) ∧
            ∃ d ≤ 336, PrimeWindows.Gap.Progression.Smooth.Regular 47 d ∧ PrimeWindows.Gap.Extract.After d

@PrimeWindows.Gap.Extract.Counts.fixed : ∀ {k : ℕ},
  PrimeWindows.Gap.Extract.Counts.Linear k → PrimeWindows.Gap.Extract.Counts.MeetsAll k PrimeWindows.Gap.Extract.After

@PrimeWindows.Gap.Extract.Counts.scales : ∀ {E : ℕ → Prop},
  PrimeWindows.Gap.Extract.Counts.MeetsAll 50 E →
    PrimeWindows.Gap.Extract.Star E 291 ∧
      PrimeWindows.Gap.Extract.Star (fun d => E (2 * d)) 146 ∧ PrimeWindows.Gap.Extract.Star (fun d => E (6 * d)) 98

@PrimeWindows.Gap.Extract.Counts.all_counts : ∀ {E : ℕ → Prop},
  PrimeWindows.Gap.Extract.Counts.MeetsAll 50 E →
    (∀ (L : ℕ),
        L / 290 ≤ PrimeWindows.Gap.Extract.Tally E 0 L ∧
          L / 145 ≤ PrimeWindows.Gap.Extract.Tally (fun d => E (2 * d)) 0 L ∧
            L / 97 ≤ PrimeWindows.Gap.Extract.Tally (fun d => E (6 * d)) 0 L) ∧
      (∃ D, ∀ (b L : ℕ), L - D ≤ 290 * PrimeWindows.Gap.Extract.Tally E b L) ∧
        (∃ D, ∀ (b L : ℕ), L - D ≤ 145 * PrimeWindows.Gap.Extract.Tally (fun d => E (2 * d)) b L) ∧
          ∃ D, ∀ (b L : ℕ), L - D ≤ 97 * PrimeWindows.Gap.Extract.Tally (fun d => E (6 * d)) b L

PrimeWindows.Gap.Extract.Counts.million : PrimeWindows.Gap.Extract.Counts.Linear 50 →
  3448 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Extract.After 0 1000000

PrimeWindows.Gap.Differences.arbitrary : PrimeWindows.Gap.DHL 34 →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Progression.Smooth.Pair

PrimeWindows.Gap.Differences.after_long : PrimeWindows.Gap.Published.printed →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Extract.After

PrimeWindows.Gap.Differences.frequency : PrimeWindows.Gap.Flanks.Universal →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Flanks.Follows

PrimeWindows.Gap.OneProgression.corollary : PrimeWindows.Gap.OneProgression.reported →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Extract.After

@PrimeWindows.Gap.OneProgression.available : ∀ {H : Finset ℕ},
  PrimeWindows.Gap.Admissible H → ∀ (t : ℕ), ∃ c, PrimeWindows.Gap.OneProgression.goodClass H t c

@PrimeWindows.Gap.OneProgression.capture : ∀ {k : ℕ},
  PrimeWindows.Gap.OneProgression.OneMean k → PrimeWindows.Gap.Extract.Counts.MeetsAll k PrimeWindows.Gap.Extract.After

PrimeWindows.Gap.OneProgression.rows : PrimeWindows.Gap.OneProgression.OneMean 34 →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Extract.After

PrimeWindows.Gap.Frequency.six_from_scores : (∀ (H : Finset ℕ),
    H.card = 34 →
      ∀ (adm : PrimeWindows.Gap.Admissible H),
        ∃ φ D, PrimeWindows.Gap.TrialBounds.Analytic φ (PrimeWindows.Gap.OneProgression.chosen adm) D) →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Extract.After

PrimeWindows.Gap.Frequency.frequency_rows : PrimeWindows.Gap.Frequency.Inputs →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Flanks.Follows ∧
    PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Extract.After

PrimeWindows.Gap.Frequency.cited_rows : (∀ (H : Finset ℕ),
    H.card = 34 →
      PrimeWindows.Gap.Admissible H →
        ∃ φ D,
          PrimeWindows.Gap.Frequency.Narrow φ ∧
            PrimeWindows.Gap.Frequency.RegularV D ∧ PrimeWindows.Gap.Frequency.Primary φ D) →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Flanks.Follows ∧
    PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Extract.After

PrimeWindows.Gap.Frequency.threshold : (∀ (H : Finset ℕ),
    H.card = 34 →
      PrimeWindows.Gap.Admissible H →
        ∃ φ D,
          PrimeWindows.Gap.Frequency.Narrow φ ∧
            PrimeWindows.Gap.Frequency.RegularV D ∧ PrimeWindows.Gap.Frequency.Advantage φ D) →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Flanks.Follows ∧
    PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Extract.After

@PrimeWindows.Gap.Extract.Modular.certificate : ∀ {E : ℕ → Prop},
  PrimeWindows.Gap.Extract.Captures E →
    ∀ {N L : ℕ}, 14 * N ≤ L + 2 → 474 * N ≤ 6084 * (PrimeWindows.Gap.Extract.Tally E 0 L + 1)

@PrimeWindows.Gap.Extract.Modular.shifted_certificate : ∀ {E : ℕ → Prop},
  PrimeWindows.Gap.Extract.Captures E →
    ∀ {N L : ℕ}, 14 * N ≤ L + 2 → 2809 * N ≤ 36054 * (PrimeWindows.Gap.Extract.Tally E 0 L + 1)

@PrimeWindows.Gap.Extract.Modular.million_shifted : ∀ {E : ℕ → Prop},
  PrimeWindows.Gap.Extract.Captures E → 5565 ≤ PrimeWindows.Gap.Extract.Tally E 0 1000000

PrimeWindows.Gap.one_million : PrimeWindows.Gap.OneProgression.reported →
  5565 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Extract.After 0 1000000

PrimeWindows.Gap.Frequency.FullRoots.many : (∀ (H : Finset ℕ),
    H.card = 34 → PrimeWindows.Gap.Admissible H → PrimeWindows.Gap.Frequency.FullRoots.Signal H) →
  5565 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Flanks.Follows 0 1000000 ∧
    5565 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Extract.After 0 1000000

PrimeWindows.Gap.Extract.Modular.Triad.ford : PrimeWindows.Gap.Extract.Counts.Linear 50 →
  3471 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Extract.After 0 1000000

@PrimeWindows.Gap.Extract.Modular.Triad.certificate : ∀ {E : ℕ → Prop},
  PrimeWindows.Gap.Extract.Counts.MeetsAll 50 E →
    ∀ {N L : ℕ}, 6 * N ≤ L + 2 → 99 * N ≤ 4753 * (PrimeWindows.Gap.Extract.Tally E 0 L + 1)

@PrimeWindows.Gap.Dyadic.tagged : ∀ {k : ℕ}, PrimeWindows.Gap.Dyadic k → PrimeWindows.Gap.Tagged k

@PrimeWindows.Gap.Tagged.meets : ∀ {k : ℕ},
  PrimeWindows.Gap.Tagged k → PrimeWindows.Gap.Extract.Counts.MeetsAll k PrimeWindows.Gap.Extract.After

PrimeWindows.Gap.Extract.Barrier.all_large : ∀ (k : ℕ),
  48 < k → PrimeWindows.Gap.Extract.Counts.MeetsAll k PrimeWindows.Gap.Extract.Barrier.multiples

PrimeWindows.Gap.Extract.Barrier.tally : ∀ (L : ℕ),
  PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Extract.Barrier.multiples 0 L = L / 210

@PrimeWindows.Gap.Extract.Barrier.ceiling : ∀ {k t : ℕ},
  48 < k →
    (∀ (E : ℕ → Prop), PrimeWindows.Gap.Extract.Counts.MeetsAll k E → t ≤ PrimeWindows.Gap.Extract.Tally E 0 1000000) →
      t ≤ 4761

PrimeWindows.Gap.Extract.Barrier.no_transfer : ¬∀ (E : ℕ → Prop),
    PrimeWindows.Gap.Extract.Counts.MeetsAll 50 E → 5596 ≤ PrimeWindows.Gap.Extract.Tally E 0 1000000

@PrimeWindows.Gap.Extract.Modular.Triad.balance : ∀ {N a u v b c : ℕ},
  N ≤ 48 * (a + u + v) + u →
    b + c = 97 → 2 ≤ b → b < c → N ≤ b * a + c * v → N ≤ b * u + c * a → 2403 * N ≤ 115345 * (a + u + v)

@PrimeWindows.Gap.Extract.Modular.Triad.budget : ∀ {N a u v b c : ℕ},
  115345 * (a + u + v) < 2403 * N →
    N ≤ 48 * (a + u + v) + u →
      u ≤ v → b + c ≤ 97 → 1 ≤ b → N ≤ b * a + c * v → N ≤ b * u + c * a → b = 1 ∧ 0 < c ∧ c ≤ 96

@PrimeWindows.Gap.Extract.Modular.Triad.mirror : ∀ {X Y D U V S : Finset ℕ} {y : ℕ},
  X ⊆ U ∪ PrimeWindows.Gap.Extract.Modular.sums S D →
    Y ⊆ D ∪ PrimeWindows.Gap.Extract.Modular.sums S V →
      S.Nonempty →
        (∀ x ∈ X, ∀ z ∈ S, z < x → x ≤ y → z + (y - x) ∈ Y) →
          (∀ t ∈ Y, t < y → t ∈ D) →
            have K := {x ∈ X | x ∉ U ∧ x ≤ y ∧ y - x ∈ V};
            K.card + Y.card ≤ 1 + D.card + S.card * V.card

@PrimeWindows.Gap.Extract.Modular.Triad.refill : ∀ {X D U K : Finset ℕ} (y : ℕ),
  0 ∈ D →
    ∃ C ⊆ X,
      (∀ x ∈ C, x ∉ U ∧ x ∉ Finset.image (fun x => y + x) U ∧ x ∉ K) ∧
        ¬PrimeWindows.Gap.Extract.Meets (fun x => x ∈ D) C ∧ X.card ≤ 2 * U.card + K.card + C.card * D.card

@PrimeWindows.Gap.Extract.Modular.Triad.split_cover : ∀ {A I D : Finset ℕ}
  {r : PrimeWindows.Gap.Extract.Modular.Triad.Z3},
  A ⊆ PrimeWindows.Gap.Extract.Modular.Triad.part I 0 ∪ PrimeWindows.Gap.Extract.Modular.Triad.part I r →
    ∀ (t : PrimeWindows.Gap.Extract.Modular.Triad.Z3),
      PrimeWindows.Gap.Extract.Modular.Triad.part I t ⊆ PrimeWindows.Gap.Extract.Modular.sums A D →
        PrimeWindows.Gap.Extract.Modular.Triad.part I t ⊆
          PrimeWindows.Gap.Extract.Modular.sums (PrimeWindows.Gap.Extract.Modular.Triad.part A 0)
              (PrimeWindows.Gap.Extract.Modular.Triad.part D t) ∪
            PrimeWindows.Gap.Extract.Modular.sums (PrimeWindows.Gap.Extract.Modular.Triad.part A r)
              (PrimeWindows.Gap.Extract.Modular.Triad.part D (t - r))

PrimeWindows.Gap.Extract.Modular.Triad.choose_side : ∀ (D : Finset ℕ),
  ∃ r,
    r ≠ 0 ∧
      r ≠ -r ∧
        (PrimeWindows.Gap.Extract.Modular.Triad.part D r).card ≤
            (PrimeWindows.Gap.Extract.Modular.Triad.part D (-r)).card ∧
          (PrimeWindows.Gap.Extract.Modular.Triad.part D 0).card +
                (PrimeWindows.Gap.Extract.Modular.Triad.part D r).card +
              (PrimeWindows.Gap.Extract.Modular.Triad.part D (-r)).card =
            D.card

@PrimeWindows.Gap.Extract.Modular.Triad.two_anchors : ∀ {F I : Finset ℕ} {r : PrimeWindows.Gap.Extract.Modular.Triad.Z3}
  {y : ℕ},
  r ≠ 0 →
    0 ∈ I →
      0 ∈ F →
        PrimeWindows.Gap.Extract.Modular.Triad.SafePair I F r →
          y ∈ PrimeWindows.Gap.Extract.Modular.Triad.part I 0 →
            y ∉ PrimeWindows.Gap.Extract.Modular.Triad.part F 0 →
              (PrimeWindows.Gap.Extract.Modular.Triad.part I r).card ≤
                2 * (PrimeWindows.Gap.Extract.Modular.Triad.part F r).card +
                    (PrimeWindows.Gap.Extract.Modular.Triad.clash (PrimeWindows.Gap.Extract.Modular.Triad.part I r)
                        (PrimeWindows.Gap.Extract.Modular.Triad.part F r)
                        (PrimeWindows.Gap.Extract.Modular.Triad.part F (-r)) y).card +
                  95 * (PrimeWindows.Gap.Extract.Modular.Triad.part F 0).card

@PrimeWindows.Gap.Extract.Modular.Triad.reflect_y : ∀ {n : ℕ} {F S : Finset ℕ}
  {r : PrimeWindows.Gap.Extract.Modular.Triad.Z3},
  r ≠ 0 →
    0 < n →
      0 ∈ F →
        PrimeWindows.Gap.Extract.Modular.Triad.SafePair (Finset.range (3 * n)) F r →
          S ⊆ PrimeWindows.Gap.Extract.Modular.Triad.part (Finset.range (3 * n)) r →
            S.Nonempty →
              PrimeWindows.Gap.Extract.Modular.Triad.part (Finset.range (3 * n)) r ⊆
                  PrimeWindows.Gap.Extract.Modular.Triad.part F r ∪
                    PrimeWindows.Gap.Extract.Modular.sums S (PrimeWindows.Gap.Extract.Modular.Triad.part F 0) →
                PrimeWindows.Gap.Extract.Modular.Triad.part (Finset.range (3 * n)) 0 ⊆
                    PrimeWindows.Gap.Extract.Modular.Triad.part F 0 ∪
                      PrimeWindows.Gap.Extract.Modular.sums S (PrimeWindows.Gap.Extract.Modular.Triad.part F (-r)) →
                  (PrimeWindows.Gap.Extract.Modular.Triad.part F 0).card < n →
                    2 * n ≤
                      2 * (PrimeWindows.Gap.Extract.Modular.Triad.part F r).card + 1 +
                            (PrimeWindows.Gap.Extract.Modular.Triad.part F 0).card +
                          S.card * (PrimeWindows.Gap.Extract.Modular.Triad.part F (-r)).card +
                        95 * (PrimeWindows.Gap.Extract.Modular.Triad.part F 0).card

@PrimeWindows.Gap.Extract.Modular.Triad.reject : ∀ {n : ℕ} {F : Finset ℕ}
  {r : PrimeWindows.Gap.Extract.Modular.Triad.Z3},
  r ≠ 0 →
    0 ∈ F →
      PrimeWindows.Gap.Extract.Modular.Triad.SafePair (Finset.range (3 * n)) F r →
        (PrimeWindows.Gap.Extract.Modular.Triad.part F 0).card +
                (PrimeWindows.Gap.Extract.Modular.Triad.part F r).card +
              (PrimeWindows.Gap.Extract.Modular.Triad.part F (-r)).card =
            F.card →
          115345 * F.card < 2403 * n →
            n ≤ 48 * F.card + (PrimeWindows.Gap.Extract.Modular.Triad.part F r).card →
              (PrimeWindows.Gap.Extract.Modular.Triad.part F r).card ≤
                  (PrimeWindows.Gap.Extract.Modular.Triad.part F (-r)).card →
                False

@PrimeWindows.Gap.Extract.Modular.Triad.all_cutoffs : ∀ {E : ℕ → Prop},
  PrimeWindows.Gap.Extract.Counts.MeetsAll 50 E →
    ∀ {n L : ℕ}, 6 * n ≤ L + 2 → 2403 * n ≤ 115345 * (PrimeWindows.Gap.Extract.Tally E 0 L + 1)

@PrimeWindows.Gap.Extract.Modular.Triad.refined : ∀ {E : ℕ → Prop},
  PrimeWindows.Gap.Extract.Counts.MeetsAll 50 E → 3472 ≤ PrimeWindows.Gap.Extract.Tally E 0 1000000

@PrimeWindows.Gap.Extract.Modular.Triad.folded : ∀ {t a b e f : ℕ},
  ¬3 ∣ t →
    a < b →
      e = 0 ∨ e = t →
        f = 0 ∨ f = t →
          PrimeWindows.Gap.Extract.Modular.Triad.foldDist t (3 * b + f - (3 * a + e) + (3 * a + e - (3 * b + f))) =
            b - a

@PrimeWindows.Gap.Extract.Modular.Triad.early : ∀ {F : Finset ℕ} {m : ℕ},
  0 ∈ F →
    F.card ≤ m →
      ∃ A z,
        48 ≤ A.card ∧
          ¬PrimeWindows.Gap.Extract.Meets (fun x => x ∈ F) A ∧ (∀ i ∈ A, i ≤ 47 * m) ∧ ∀ i ∈ A, i = z ∨ i ≤ 46 * m

@PrimeWindows.Gap.Extract.Modular.Triad.force : ∀ {E : ℕ → Prop},
  PrimeWindows.Gap.Extract.Counts.MeetsAll 50 E →
    ∀ {P Q : Finset ℕ} {k u t L : ℕ},
      ¬3 ∣ t →
        PrimeWindows.Gap.Extract.Wins k P 48 →
          PrimeWindows.Gap.Extract.Wins 50 Q u →
            (∀ p ∈ Finset.range 51, Nat.Prime p → p ∣ 2 ∨ p = 3 ∨ p ∈ P ∨ p ∈ Q) →
              (∀ p ∈ P, p ∣ t) →
                141 * (PrimeWindows.Gap.Extract.Modular.allowed E L).card + t ≤ L / 2 ∧ u ≤ 2 * k ∨
                    141 * (PrimeWindows.Gap.Extract.Modular.allowed E L).card ≤ L / 2 ∧
                      138 * (PrimeWindows.Gap.Extract.Modular.allowed E L).card + t ≤ L / 2 ∧ u < 2 * k →
                  t ∈ PrimeWindows.Gap.Extract.Modular.allowed E L

@PrimeWindows.Gap.Extract.Modular.Triad.shift77 : ∀ {E : ℕ → Prop},
  PrimeWindows.Gap.Extract.Counts.MeetsAll 50 E →
    ∀ {t L : ℕ},
      ¬3 ∣ t →
        77 ∣ t →
          141 * (PrimeWindows.Gap.Extract.Modular.allowed E L).card + t ≤ L / 2 →
            t ∈ PrimeWindows.Gap.Extract.Modular.allowed E L

@PrimeWindows.Gap.Extract.Modular.Triad.shift385 : ∀ {E : ℕ → Prop},
  PrimeWindows.Gap.Extract.Counts.MeetsAll 50 E →
    ∀ {t L : ℕ},
      ¬3 ∣ t →
        385 ∣ t →
          141 * (PrimeWindows.Gap.Extract.Modular.allowed E L).card ≤ L / 2 ∧
              138 * (PrimeWindows.Gap.Extract.Modular.allowed E L).card + t ≤ L / 2 →
            t ∈ PrimeWindows.Gap.Extract.Modular.allowed E L

@PrimeWindows.Gap.Extract.Modular.Triad.shift455 : ∀ {E : ℕ → Prop},
  PrimeWindows.Gap.Extract.Counts.MeetsAll 50 E →
    ∀ {t L : ℕ},
      ¬3 ∣ t →
        455 ∣ t →
          141 * (PrimeWindows.Gap.Extract.Modular.allowed E L).card + t ≤ L / 2 →
            t ∈ PrimeWindows.Gap.Extract.Modular.allowed E L

@PrimeWindows.Gap.Extract.Modular.Triad.shift715 : ∀ {E : ℕ → Prop},
  PrimeWindows.Gap.Extract.Counts.MeetsAll 50 E →
    ∀ {t L : ℕ},
      ¬3 ∣ t →
        715 ∣ t →
          141 * (PrimeWindows.Gap.Extract.Modular.allowed E L).card + t ≤ L / 2 →
            t ∈ PrimeWindows.Gap.Extract.Modular.allowed E L

@PrimeWindows.Gap.Extract.Modular.Triad.grid_bounds : ∀ {d a : ℕ} {r : PrimeWindows.Gap.Extract.Modular.Triad.Z3},
  ¬3 ∣ d →
    r ≠ 0 →
      (a / d + 1) / 3 ≤ (PrimeWindows.Gap.Extract.Modular.Triad.grid d a r).card ∧
        (PrimeWindows.Gap.Extract.Modular.Triad.grid d a r).card ≤ (a / d + 2) / 3

@PrimeWindows.Gap.Extract.Modular.Triad.distinct : ∀ {a b : ℕ} {r : PrimeWindows.Gap.Extract.Modular.Triad.Z3},
  r ≠ 0 →
    PrimeWindows.Gap.Extract.Modular.Triad.bins a b ≤
      (PrimeWindows.Gap.Extract.Modular.Triad.grid 77 a r ∪ PrimeWindows.Gap.Extract.Modular.Triad.grid 455 a r ∪
            PrimeWindows.Gap.Extract.Modular.Triad.grid 715 a r ∪
          PrimeWindows.Gap.Extract.Modular.Triad.grid 385 b r).card

@PrimeWindows.Gap.Extract.Modular.Triad.occupied : ∀ {E : ℕ → Prop},
  PrimeWindows.Gap.Extract.Counts.MeetsAll 50 E →
    ∀ {L m : ℕ},
      (PrimeWindows.Gap.Extract.Modular.allowed E L).card ≤ m →
        141 * m ≤ L / 2 →
          ∀ {r : PrimeWindows.Gap.Extract.Modular.Triad.Z3},
            r ≠ 0 →
              PrimeWindows.Gap.Extract.Modular.Triad.bins (L / 2 - 141 * m) (L / 2 - 138 * m) ≤
                (PrimeWindows.Gap.Extract.Modular.Triad.part (PrimeWindows.Gap.Extract.Modular.allowed E L) r).card

@PrimeWindows.Gap.Extract.Modular.Triad.endpoints : ∀ {n m t j : ℤ},
  3 * t ≤ m →
    2 ≤ j →
      j ≤ 48 →
        9025 * m < 188 * n + 8839 * t →
          2401 * m < 50 * n + 2353 * t →
            (97 - j) ^ 2 * m < (2 * (97 - j) - j) * n + ((97 - j) ^ 2 - j * (97 - j) + j ^ 2) * t

@PrimeWindows.Gap.Extract.Modular.Triad.crowded : ∀ {n m t a u v b c : ℕ},
  a + u + v ≤ m →
    t ≤ u →
      u ≤ v →
        3 * t ≤ m →
          9025 * m < 188 * n + 8839 * t →
            2401 * m < 50 * n + 2353 * t →
              96 * m + 1 < 2 * n + 94 * t →
                b + c ≤ 97 → 1 ≤ b → n ≤ b * a + c * v → n ≤ b * u + c * a → b = 1 ∧ 0 < c ∧ c ≤ 96

@PrimeWindows.Gap.Extract.Modular.Triad.no_cover : ∀ {n m t : ℕ} {F : Finset ℕ}
  {r : PrimeWindows.Gap.Extract.Modular.Triad.Z3},
  r ≠ 0 →
    0 ∈ F →
      PrimeWindows.Gap.Extract.Modular.Triad.SafePair (Finset.range (3 * n)) F r →
        (PrimeWindows.Gap.Extract.Modular.Triad.part F 0).card +
                (PrimeWindows.Gap.Extract.Modular.Triad.part F r).card +
              (PrimeWindows.Gap.Extract.Modular.Triad.part F (-r)).card ≤
            m →
          t ≤ (PrimeWindows.Gap.Extract.Modular.Triad.part F r).card →
            (PrimeWindows.Gap.Extract.Modular.Triad.part F r).card ≤
                (PrimeWindows.Gap.Extract.Modular.Triad.part F (-r)).card →
              3 * t ≤ m →
                9025 * m < 188 * n + 8839 * t → 2401 * m < 50 * n + 2353 * t → 96 * m + 1 < 2 * n + 94 * t → False

@PrimeWindows.Gap.Extract.Modular.Triad.paired_bound : ∀ {E : ℕ → Prop},
  PrimeWindows.Gap.Extract.Counts.MeetsAll 50 E →
    ∀ {L n m t : ℕ},
      6 * n ≤ L + 2 →
        141 * m ≤ L / 2 →
          t ≤ PrimeWindows.Gap.Extract.Modular.Triad.bins (L / 2 - 141 * m) (L / 2 - 138 * m) →
            3 * t ≤ m →
              9025 * m < 188 * n + 8839 * t →
                2401 * m < 50 * n + 2353 * t → 96 * m + 1 < 2 * n + 94 * t → m ≤ PrimeWindows.Gap.Extract.Tally E 0 L

@PrimeWindows.Gap.Extract.Modular.Triad.paired_million : ∀ {E : ℕ → Prop},
  PrimeWindows.Gap.Extract.Counts.MeetsAll 50 E → ∀ {L : ℕ}, 1000000 ≤ L → 3507 ≤ PrimeWindows.Gap.Extract.Tally E 0 L

@PrimeWindows.Gap.Extract.Modular.Triad.rounded_bins : ∀ {L m : ℕ},
  141 * m ≤ L / 2 →
    81 * L ≤
      30030 * PrimeWindows.Gap.Extract.Modular.Triad.bins (L / 2 - 141 * m) (L / 2 - 138 * m) + 22764 * m + 140029

@PrimeWindows.Gap.Extract.Modular.Triad.all_paired : ∀ {E : ℕ → Prop},
  PrimeWindows.Gap.Extract.Counts.MeetsAll 50 E →
    ∀ (L : ℕ), PrimeWindows.Gap.Extract.Modular.Triad.floor50 L ≤ PrimeWindows.Gap.Extract.Tally E 0 L

@PrimeWindows.Gap.Extract.Modular.Triad.smaller_price : ∀ {t : ℕ} {U D : Finset ℕ},
  U ⊆ D →
    PrimeWindows.Gap.Extract.Modular.Triad.price t D + U.card ≤
      D.card + PrimeWindows.Gap.Extract.Modular.Triad.price t U

@PrimeWindows.Gap.Extract.Modular.Triad.force_net : ∀ {E : ℕ → Prop},
  PrimeWindows.Gap.Extract.Counts.MeetsAll 50 E →
    ∀ {P Q : Finset ℕ} {k u t L : ℕ},
      ¬3 ∣ t →
        PrimeWindows.Gap.Extract.Wins k P 48 →
          PrimeWindows.Gap.Extract.Wins 50 Q u →
            (∀ p ∈ Finset.range 51, Nat.Prime p → p ∣ 2 ∨ p = 3 ∨ p ∈ P ∨ p ∈ Q) →
              (∀ p ∈ P, p ∣ t) →
                141 * PrimeWindows.Gap.Extract.Modular.Triad.price t (PrimeWindows.Gap.Extract.Modular.allowed E L) +
                          t ≤
                        L / 2 ∧
                      u ≤ 2 * k ∨
                    141 *
                          PrimeWindows.Gap.Extract.Modular.Triad.price t
                            (PrimeWindows.Gap.Extract.Modular.allowed E L) ≤
                        L / 2 ∧
                      138 *
                              PrimeWindows.Gap.Extract.Modular.Triad.price t
                                (PrimeWindows.Gap.Extract.Modular.allowed E L) +
                            t ≤
                          L / 2 ∧
                        u < 2 * k →
                  t ∈ PrimeWindows.Gap.Extract.Modular.allowed E L

@PrimeWindows.Gap.Extract.Modular.Triad.net77 : ∀ {E : ℕ → Prop},
  PrimeWindows.Gap.Extract.Counts.MeetsAll 50 E →
    ∀ {t L : ℕ},
      ¬3 ∣ t →
        77 ∣ t →
          141 * PrimeWindows.Gap.Extract.Modular.Triad.price t (PrimeWindows.Gap.Extract.Modular.allowed E L) + t ≤
              L / 2 →
            t ∈ PrimeWindows.Gap.Extract.Modular.allowed E L

@PrimeWindows.Gap.Extract.Modular.Triad.by_bins : ∀ {E : ℕ → Prop},
  PrimeWindows.Gap.Extract.Counts.MeetsAll 50 E →
    ∀ {L n m t : ℕ},
      6 * n ≤ L + 2 →
        ((PrimeWindows.Gap.Extract.Modular.allowed E L).card ≤ m →
            ∀ (r : PrimeWindows.Gap.Extract.Modular.Triad.Z3),
              r ≠ 0 →
                t ≤
                  (PrimeWindows.Gap.Extract.Modular.Triad.part (PrimeWindows.Gap.Extract.Modular.allowed E L) r).card) →
          3 * t ≤ m →
            9025 * m < 188 * n + 8839 * t →
              2401 * m < 50 * n + 2353 * t → 96 * m + 1 < 2 * n + 94 * t → m ≤ PrimeWindows.Gap.Extract.Tally E 0 L

@PrimeWindows.Gap.Extract.Modular.Triad.seed_mem : ∀ {E : ℕ → Prop},
  PrimeWindows.Gap.Extract.Counts.MeetsAll 50 E →
    (PrimeWindows.Gap.Extract.Modular.allowed E 1000000).card ≤ 3509 →
      ∀ {i : ℕ},
        PrimeWindows.Gap.Extract.Modular.Triad.inSeed i → i ∈ PrimeWindows.Gap.Extract.Modular.allowed E 1000000

@PrimeWindows.Gap.Extract.Modular.Triad.extra77 : ∀ {E : ℕ → Prop},
  PrimeWindows.Gap.Extract.Counts.MeetsAll 50 E →
    (PrimeWindows.Gap.Extract.Modular.allowed E 1000000).card ≤ 3509 →
      ∀ {i : ℕ} (U : Finset ℕ),
        (∀ u ∈ U, PrimeWindows.Gap.Extract.Modular.Triad.inSeed u) →
          141 * (3509 + PrimeWindows.Gap.Extract.Modular.Triad.price i U) + i ≤ 500000 + 141 * U.card →
            ¬3 ∣ i → 77 ∣ i → i ∈ PrimeWindows.Gap.Extract.Modular.allowed E 1000000

@PrimeWindows.Gap.Extract.Modular.Triad.forced_more : ∀ {E : ℕ → Prop},
  PrimeWindows.Gap.Extract.Counts.MeetsAll 50 E →
    (PrimeWindows.Gap.Extract.Modular.allowed E 1000000).card ≤ 3509 →
      ∀ {i : ℕ},
        PrimeWindows.Gap.Extract.Modular.Triad.inSeed i ∨ i = 5236 ∨ i = 5467 ∨ i = 5698 ∨ i = 5621 →
          i ∈ PrimeWindows.Gap.Extract.Modular.allowed E 1000000

@PrimeWindows.Gap.Extract.Modular.Triad.new_bin : ∀ {E : ℕ → Prop},
  PrimeWindows.Gap.Extract.Counts.MeetsAll 50 E →
    (PrimeWindows.Gap.Extract.Modular.allowed E 1000000).card ≤ 3509 →
      ∀ (r : PrimeWindows.Gap.Extract.Modular.Triad.Z3),
        r ≠ 0 →
          39 ≤ (PrimeWindows.Gap.Extract.Modular.Triad.part (PrimeWindows.Gap.Extract.Modular.allowed E 1000000) r).card

@PrimeWindows.Gap.Extract.Modular.Triad.net_count : ∀ {E : ℕ → Prop},
  PrimeWindows.Gap.Extract.Counts.MeetsAll 50 E → 3509 ≤ PrimeWindows.Gap.Extract.Tally E 0 1000000

@PrimeWindows.Gap.Extract.Modular.Triad.net_million : ∀ {E : ℕ → Prop},
  PrimeWindows.Gap.Extract.Counts.MeetsAll 50 E → ∀ {L : ℕ}, 1000000 ≤ L → 3509 ≤ PrimeWindows.Gap.Extract.Tally E 0 L

@PrimeWindows.Gap.WindowSurplus.least : ∀ {H : Finset ℕ} {x : ℕ} (d : PrimeWindows.Gap.Erase.Data H x) {f : ℕ → ℝ}
  (n : ℕ), PrimeWindows.Gap.WindowSurplus.clipped d n ≤ f n ↔ 0 ≤ f n ∧ d.T n ≤ f n

@PrimeWindows.Gap.WindowSurplus.saving_nonneg : ∀ {H : Finset ℕ} {x : ℕ} (φ : PrimeWindows.Gap.Localize.Test)
  (c : ℕ → ℕ) (d : PrimeWindows.Gap.Erase.Data H x), 0 ≤ PrimeWindows.Gap.WindowSurplus.saving φ c d

@PrimeWindows.Gap.WindowSurplus.budget_identity : ∀ {H : Finset ℕ} {x : ℕ} (φ : PrimeWindows.Gap.Localize.Test)
  (c : ℕ → ℕ) (d : PrimeWindows.Gap.Erase.Data H x),
  63110546155e-16 + PrimeWindows.Gap.WindowSurplus.saving φ c d - PrimeWindows.Gap.WindowSurplus.lost φ c d =
    PrimeWindows.Gap.Erase.charge φ c d -
      PrimeWindows.Gap.TrialBounds.avg x φ c (PrimeWindows.Gap.WindowSurplus.clipped d)

@PrimeWindows.Gap.WindowSurplus.sufficient : ∀ {H : Finset ℕ} {x : ℕ} (φ : PrimeWindows.Gap.Localize.Test) (c : ℕ → ℕ)
  (d : PrimeWindows.Gap.Erase.Data H x),
  PrimeWindows.Gap.WindowSurplus.lost φ c d < 63110546155e-16 + PrimeWindows.Gap.WindowSurplus.saving φ c d →
    ∃ n ∈ PrimeWindows.Gap.Localize.band x c, 1 < (PrimeWindows.Gap.Progression.hits H n).card

PrimeWindows.Gap.WindowSurplus.tags : PrimeWindows.Gap.WindowSurplus.Test34 → PrimeWindows.Gap.Tagged 34

PrimeWindows.Gap.WindowSurplus.of_limits : PrimeWindows.Gap.Erase.Limits → PrimeWindows.Gap.WindowSurplus.Test34

PrimeWindows.Gap.WindowSurplus.results : PrimeWindows.Gap.WindowSurplus.Test34 →
  5596 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Extract.After 0 1000000 ∧
    PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Extract.After

PrimeWindows.Gap.Extract.Modular.from_average : (∀ (H : Finset ℕ),
    H.card = 34 →
      PrimeWindows.Gap.Admissible H →
        ∃ v o,
          PrimeWindows.Gap.Frequency.Primary PrimeWindows.Gap.Frequency.FullRoots.fixedTest
            (PrimeWindows.Gap.Frequency.FullRoots.data H v o)) →
  5596 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Flanks.Follows 0 1000000 ∧
    PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Flanks.Follows

PrimeWindows.Gap.Extract.Modular.arbitrary : PrimeWindows.Gap.DHL 34 →
  5596 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Progression.Smooth.Pair 0 1000000

@PrimeWindows.Gap.Extract.Modular.Last.pair : ∀ {E : ℕ → Prop} {N L : ℕ},
  PrimeWindows.Gap.Extract.Captures E →
    14 * N ≤ L + 2 →
      ∀ {A : Finset ℕ},
        A ⊆ Finset.range (7 * N) →
          A.card = 89 →
            ¬PrimeWindows.Gap.Extract.Meets (fun x => x ∈ PrimeWindows.Gap.Extract.Modular.allowed E L) A →
              (∀ x ∈ Finset.range (7 * N),
                  x ∉ PrimeWindows.Gap.Extract.Modular.sums A (PrimeWindows.Gap.Extract.Modular.allowed E L) →
                    ∀ s ∈ A, s < x) →
                ∀ {i j : ℕ},
                  i ∈ Finset.range (7 * N) →
                    j ∈ Finset.range (7 * N) →
                      i ∉ PrimeWindows.Gap.Extract.Modular.sums A (PrimeWindows.Gap.Extract.Modular.allowed E L) →
                        j ∉ PrimeWindows.Gap.Extract.Modular.sums A (PrimeWindows.Gap.Extract.Modular.allowed E L) →
                          i < j → j - i ∈ PrimeWindows.Gap.Extract.Modular.allowed E L

@PrimeWindows.Gap.Extract.Modular.Last.adjacent : ∀ {C D : Finset ℕ},
  0 ∈ D →
    (∀ i ∈ C, ∀ j ∈ C, i < j → j - i ∈ D) →
      ∀ {r s : PrimeWindows.Gap.Extract.Modular.Z},
        0 < PrimeWindows.Gap.Extract.Modular.mass C r →
          0 < PrimeWindows.Gap.Extract.Modular.mass C s →
            PrimeWindows.Gap.Extract.Modular.mass C r + PrimeWindows.Gap.Extract.Modular.mass C s ≤
              PrimeWindows.Gap.Extract.Modular.mass D (r - s) + PrimeWindows.Gap.Extract.Modular.mass D (s - r) + 1

@PrimeWindows.Gap.Extract.Modular.Last.vacancy : ∀ {A B D : Finset ℕ} {N M : ℕ}
  {t : PrimeWindows.Gap.Extract.Modular.Z},
  (∀ (r : PrimeWindows.Gap.Extract.Modular.Z), r ≠ 0 → N ≤ PrimeWindows.Gap.Extract.Modular.ways B D r) →
    PrimeWindows.Gap.Extract.Modular.mass A t = M →
      (∀ (i : PrimeWindows.Gap.Extract.Modular.Z), PrimeWindows.Gap.Extract.Modular.mass A i ≤ M) →
        7 * (M * N) + PrimeWindows.Gap.Extract.Modular.act B (PrimeWindows.Gap.Extract.Modular.ways A D) t ≤
          M * (B.card * D.card) + A.card * N

@PrimeWindows.Gap.Extract.Modular.Last.row_limit : ∀ {A B D : Finset ℕ} {N : ℕ},
  A.card = 90 →
    B.card = 78 →
      (∀ (i : PrimeWindows.Gap.Extract.Modular.Z), N ≤ PrimeWindows.Gap.Extract.Modular.ways A D i) →
        (∀ (r : PrimeWindows.Gap.Extract.Modular.Z), r ≠ 0 → N ≤ PrimeWindows.Gap.Extract.Modular.ways B D r) →
          1092 * D.card < 86 * N →
            ∀ (i : PrimeWindows.Gap.Extract.Modular.Z), PrimeWindows.Gap.Extract.Modular.mass A i ≤ 13

@PrimeWindows.Gap.Extract.Modular.Last.residual : ∀ {A B D : Finset ℕ} {N : ℕ},
  A.card = 89 →
    (∀ (i : PrimeWindows.Gap.Extract.Modular.Z), PrimeWindows.Gap.Extract.Modular.mass A i ≤ 13) →
      B.card = 78 →
        (∀ (r : PrimeWindows.Gap.Extract.Modular.Z), r ≠ 0 → N ≤ PrimeWindows.Gap.Extract.Modular.ways B D r) →
          ∀ {t : PrimeWindows.Gap.Extract.Modular.Z},
            PrimeWindows.Gap.Extract.Modular.mass A t = 13 →
              80 * N ≤
                PrimeWindows.Gap.Extract.Modular.ways B
                    (Finset.range (7 * N) \ PrimeWindows.Gap.Extract.Modular.sums A D) t +
                  1014 * D.card

@PrimeWindows.Gap.Extract.Modular.Last.two_slices : ∀ {B C D : Finset ℕ} {N : ℕ},
  B.card = 78 →
    0 ∈ D →
      (∀ i ∈ C, ∀ j ∈ C, i < j → j - i ∈ D) →
        (∀ (x : PrimeWindows.Gap.Extract.Modular.Z), N + PrimeWindows.Gap.Extract.Modular.mass D x ≤ 13 * D.card) →
          ∀ {t : PrimeWindows.Gap.Extract.Modular.Z},
            N + 13 * PrimeWindows.Gap.Extract.Modular.mass D t ≤ 13 * D.card →
              ∀ (r : PrimeWindows.Gap.Extract.Modular.Z),
                PrimeWindows.Gap.Extract.Modular.ways B C (r + t) + PrimeWindows.Gap.Extract.Modular.ways B C r +
                    84 * N ≤
                  1092 * D.card + 78

@PrimeWindows.Gap.Extract.Modular.Last.threshold : ∀ {E : ℕ → Prop},
  PrimeWindows.Gap.Extract.Captures E →
    ∀ {N L : ℕ}, 14 * N ≤ L + 2 → 244 * N ≤ 3120 * (PrimeWindows.Gap.Extract.Tally E 0 L + 1) + 78

@PrimeWindows.Gap.Extract.Modular.Last.result : ∀ {E : ℕ → Prop},
  PrimeWindows.Gap.Extract.Captures E → 5596 ≤ PrimeWindows.Gap.Extract.Tally E 0 1000000

PrimeWindows.Gap.last_million : PrimeWindows.Gap.OneProgression.reported →
  5596 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Extract.After 0 1000000

PrimeWindows.Gap.Frequency.FullRoots.last_many : (∀ (H : Finset ℕ),
    H.card = 34 → PrimeWindows.Gap.Admissible H → PrimeWindows.Gap.Frequency.FullRoots.Signal H) →
  5596 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Flanks.Follows 0 1000000 ∧
    5596 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Extract.After 0 1000000

@Calculator.BenchSignals.seven : ∀ {E : ℕ → Prop},
  PrimeWindows.Gap.Extract.Captures E →
    ∀ (L : ℕ), Calculator.BenchSignals.sizes34 L ≤ PrimeWindows.Gap.Extract.Tally E 0 L

@PrimeWindows.Gap.Extract.Modular.Last.budget : ∀ {D : Finset ℕ} {N : ℕ} {B : Finset ℕ},
  B.card = 78 →
    (∀ (r : PrimeWindows.Gap.Extract.Modular.Z), r ≠ 0 → N ≤ PrimeWindows.Gap.Extract.Modular.ways B D r) →
      6 * N + PrimeWindows.Gap.Extract.Modular.ways B D 0 ≤ 78 * D.card ∧
        ∀ (r : PrimeWindows.Gap.Extract.Modular.Z),
          r ≠ 0 →
            5 * N + PrimeWindows.Gap.Extract.Modular.ways B D 0 + PrimeWindows.Gap.Extract.Modular.ways B D r ≤
              78 * D.card

@PrimeWindows.Gap.Extract.Modular.Last.identity : ∀ {B D : Finset ℕ} {N : ℕ},
  B.card = 78 →
    (∀ (i : PrimeWindows.Gap.Extract.Modular.Z), 600 * PrimeWindows.Gap.Extract.Modular.mass D i ≤ 11 * N) →
      ∀ (r : PrimeWindows.Gap.Extract.Modular.Z),
        PrimeWindows.Gap.Extract.Modular.act B (PrimeWindows.Gap.Extract.Modular.Last.lack D N) r +
            600 * PrimeWindows.Gap.Extract.Modular.ways B D r =
          858 * N

@PrimeWindows.Gap.Extract.Modular.Last.top : ∀ {B D : Finset ℕ} {N : ℕ},
  B.card = 78 →
    (∀ (i : PrimeWindows.Gap.Extract.Modular.Z), 600 * PrimeWindows.Gap.Extract.Modular.mass D i ≤ 11 * N) →
      (∀ (i : PrimeWindows.Gap.Extract.Modular.Z), i ≠ 0 → N ≤ PrimeWindows.Gap.Extract.Modular.ways B D i) →
        600 * D.card ≤ 47 * N →
          0 < N →
            ∀ {j : PrimeWindows.Gap.Extract.Modular.Z},
              (∀ (i : PrimeWindows.Gap.Extract.Modular.Z),
                  PrimeWindows.Gap.Extract.Modular.mass B i ≤ PrimeWindows.Gap.Extract.Modular.mass B j) →
                27 ≤ PrimeWindows.Gap.Extract.Modular.mass B j

@PrimeWindows.Gap.Extract.Modular.Last.outside : ∀ {B D : Finset ℕ} {N h : ℕ} {j : PrimeWindows.Gap.Extract.Modular.Z},
  B.card = 78 →
    (∀ (i : PrimeWindows.Gap.Extract.Modular.Z), 600 * PrimeWindows.Gap.Extract.Modular.mass D i ≤ 11 * N) →
      (∀ (i : PrimeWindows.Gap.Extract.Modular.Z), i ≠ 0 → N ≤ PrimeWindows.Gap.Extract.Modular.ways B D i) →
        h ≤ PrimeWindows.Gap.Extract.Modular.mass B j →
          ∀ (i : PrimeWindows.Gap.Extract.Modular.Z),
            i ≠ -j → 11 * h * N ≤ h * (600 * PrimeWindows.Gap.Extract.Modular.mass D i) + 258 * N

@PrimeWindows.Gap.Extract.Modular.Last.improve : ∀ {B D : Finset ℕ} {N h : ℕ} {j : PrimeWindows.Gap.Extract.Modular.Z},
  B.card = 78 →
    (∀ (i : PrimeWindows.Gap.Extract.Modular.Z), 600 * PrimeWindows.Gap.Extract.Modular.mass D i ≤ 11 * N) →
      (∀ (i : PrimeWindows.Gap.Extract.Modular.Z), i ≠ 0 → N ≤ PrimeWindows.Gap.Extract.Modular.ways B D i) →
        600 * D.card ≤ 47 * N →
          0 < N →
            h ≤ PrimeWindows.Gap.Extract.Modular.mass B j →
              (78 - PrimeWindows.Gap.Extract.Modular.mass B j) * (11 * h - 258) ≤ 66 * h

@PrimeWindows.Gap.Extract.Modular.Last.focus : ∀ {B D : Finset ℕ} {N : ℕ} {j : PrimeWindows.Gap.Extract.Modular.Z},
  B.card = 78 →
    (∀ (i : PrimeWindows.Gap.Extract.Modular.Z), 600 * PrimeWindows.Gap.Extract.Modular.mass D i ≤ 11 * N) →
      (∀ (i : PrimeWindows.Gap.Extract.Modular.Z), i ≠ 0 → N ≤ PrimeWindows.Gap.Extract.Modular.ways B D i) →
        600 * D.card ≤ 47 * N →
          0 < N →
            (∀ (i : PrimeWindows.Gap.Extract.Modular.Z),
                PrimeWindows.Gap.Extract.Modular.mass B i ≤ PrimeWindows.Gap.Extract.Modular.mass B j) →
              69 ≤ PrimeWindows.Gap.Extract.Modular.mass B j

@PrimeWindows.Gap.Extract.Modular.Last.either : ∀ {B D : Finset ℕ} {N : ℕ} {j : PrimeWindows.Gap.Extract.Modular.Z},
  B.card = 78 →
    (∀ (i : PrimeWindows.Gap.Extract.Modular.Z), 600 * PrimeWindows.Gap.Extract.Modular.mass D i ≤ 11 * N) →
      (∀ (i : PrimeWindows.Gap.Extract.Modular.Z), i ≠ 0 → N ≤ PrimeWindows.Gap.Extract.Modular.ways B D i) →
        600 * D.card ≤ 47 * N →
          69 ≤ PrimeWindows.Gap.Extract.Modular.mass B j →
            ∀ (i : PrimeWindows.Gap.Extract.Modular.Z),
              2400 * (PrimeWindows.Gap.Extract.Modular.mass D (-j) + PrimeWindows.Gap.Extract.Modular.mass D i) ≤ 35 * N

@PrimeWindows.Gap.Extract.Modular.Last.combined_slices : ∀ {B C D : Finset ℕ} {N : ℕ}
  {j : PrimeWindows.Gap.Extract.Modular.Z},
  B.card = 78 →
    0 ∈ D →
      (∀ i ∈ C, ∀ j ∈ C, i < j → j - i ∈ D) →
        (∀ (i : PrimeWindows.Gap.Extract.Modular.Z),
            2400 * (PrimeWindows.Gap.Extract.Modular.mass D (-j) + PrimeWindows.Gap.Extract.Modular.mass D i) ≤
              35 * N) →
          ∀ (r : PrimeWindows.Gap.Extract.Modular.Z),
            2400 * (PrimeWindows.Gap.Extract.Modular.ways B C (r + j) + PrimeWindows.Gap.Extract.Modular.ways B C r) ≤
              78 * (35 * N + 2400)

@PrimeWindows.Gap.Extract.Modular.Last.alternatives : ∀ {E : ℕ → Prop},
  PrimeWindows.Gap.Extract.Captures E →
    ∀ {N L : ℕ},
      14 * N ≤ L + 2 →
        244 * N ≤ 3120 * (PrimeWindows.Gap.Extract.Tally E 0 L + 1) + 78 ∧
          47 * N < 600 * (PrimeWindows.Gap.Extract.Tally E 0 L + 1) + 24 ∧
            (31200 < N → 47 * N < 600 * (PrimeWindows.Gap.Extract.Tally E 0 L + 1))

@PrimeWindows.Gap.Extract.Modular.Last.uniform : ∀ {E : ℕ → Prop},
  PrimeWindows.Gap.Extract.Captures E →
    ∀ {N L : ℕ}, 14 * N ≤ L + 2 → 47 * N < 600 * (PrimeWindows.Gap.Extract.Tally E 0 L + 1) + 24

@PrimeWindows.Gap.Extract.Modular.Last.stronger : ∀ {E : ℕ → Prop},
  PrimeWindows.Gap.Extract.Captures E →
    ∀ {N L : ℕ}, 14 * N ≤ L + 2 → 31200 < N → 47 * N < 600 * (PrimeWindows.Gap.Extract.Tally E 0 L + 1)

@PrimeWindows.Gap.Frequency.Selective.net_le : ∀ {H : Finset ℕ} {x : ℕ} (φ : PrimeWindows.Gap.Localize.Test)
  (d : PrimeWindows.Gap.Erase.Data H x),
  PrimeWindows.Gap.Frequency.gain φ d (PrimeWindows.Gap.Frequency.cheaper d) ≤
    PrimeWindows.Gap.Frequency.Selective.useful φ d

@PrimeWindows.Gap.Frequency.Selective.dominates : ∀ {H : Finset ℕ} {x : ℕ} (φ : PrimeWindows.Gap.Localize.Test)
  (d : PrimeWindows.Gap.Erase.Data H x) (i : ℕ),
  max 0 (PrimeWindows.Gap.Frequency.Selective.score φ d i) ≤
    PrimeWindows.Gap.TrialBounds.avg x φ (fun x => i) fun n => max 0 (PrimeWindows.Gap.Frequency.Selective.excess d n)

@PrimeWindows.Gap.Frequency.Selective.pay_useful : ∀ {H : Finset ℕ} {x : ℕ},
  H.card = 34 →
    ∀ (d : PrimeWindows.Gap.Erase.Data H x) (φ : PrimeWindows.Gap.Localize.Test),
      PrimeWindows.Gap.Frequency.Selective.useful φ d ≤ 58.535337766 * (PrimeWindows.Gap.Frequency.alt φ d).pairMass

@PrimeWindows.Gap.Frequency.Selective.holds : ∀ {H : Finset ℕ} {φ : PrimeWindows.Gap.Localize.Test}
  {D : (t : ℕ) → PrimeWindows.Gap.Erase.Data H t},
  PrimeWindows.Gap.Frequency.Narrow φ →
    H.card = 34 →
      PrimeWindows.Gap.Admissible H →
        PrimeWindows.Gap.Frequency.RegularV D →
          ∀ {η : ℝ},
            0 < η →
              (∃ᶠ (x : ℕ) in Filter.atTop, η < PrimeWindows.Gap.Frequency.Selective.useful φ (D x)) →
                PrimeWindows.Gap.Extract.Meets PrimeWindows.Gap.Flanks.Follows H

@PrimeWindows.Gap.Frequency.Selective.max_value : ∀ {H : Finset ℕ} {x : ℕ} {φ : PrimeWindows.Gap.Localize.Test}
  {d : PrimeWindows.Gap.Erase.Data H x} {S : Finset ℕ},
  S ⊆ PrimeWindows.Gap.Frequency.samples H x →
    PrimeWindows.Gap.Frequency.Selective.value φ d S ≤ PrimeWindows.Gap.Frequency.Selective.useful φ d

@PrimeWindows.Gap.Frequency.Selective.selected : ∀ {H : Finset ℕ} {x : ℕ} (φ : PrimeWindows.Gap.Localize.Test)
  (d : PrimeWindows.Gap.Erase.Data H x),
  PrimeWindows.Gap.Frequency.Selective.value φ d
      ({i ∈ PrimeWindows.Gap.Frequency.samples H x | 0 < PrimeWindows.Gap.Frequency.Selective.score φ d i}) =
    PrimeWindows.Gap.Frequency.Selective.useful φ d

@PrimeWindows.Gap.Frequency.Selective.lower : ∀ {H : Finset ℕ} {φ : PrimeWindows.Gap.Localize.Test}
  (D : (t : ℕ) → PrimeWindows.Gap.Erase.Data H t) (x i : ℕ) {c : ℝ} {w : ℕ → ℝ},
  (∀ (n : ℕ), PrimeWindows.Gap.Frequency.cheaper (D x) n ≤ w n) →
    c + PrimeWindows.Gap.TrialBounds.avg x φ (fun x => i) w ≤ PrimeWindows.Gap.Erase.charge φ (fun x => i) (D x) →
      c ≤ PrimeWindows.Gap.Frequency.Selective.score φ (D x) i

@PrimeWindows.Gap.Frequency.Selective.mass_share : ∀ {H : Finset ℕ} {x : ℕ} {φ : PrimeWindows.Gap.Localize.Test}
  {d : PrimeWindows.Gap.Erase.Data H x},
  PrimeWindows.Gap.Admissible H →
    ∀ {S : Finset ℕ},
      S ⊆ PrimeWindows.Gap.Frequency.samples H x →
        ∀ {r c : ℝ},
          r * ↑(PrimeWindows.Gap.Frequency.samples H x).card ≤ ↑S.card →
            0 ≤ c →
              (∀ i ∈ S, c ≤ PrimeWindows.Gap.Frequency.Selective.score φ d i) →
                r * c ≤ PrimeWindows.Gap.Frequency.Selective.useful φ d

@PrimeWindows.Gap.Frequency.Selective.frequent : ∀ {H : Finset ℕ} {φ : PrimeWindows.Gap.Localize.Test}
  {D : (t : ℕ) → PrimeWindows.Gap.Erase.Data H t},
  PrimeWindows.Gap.Frequency.Narrow φ →
    H.card = 34 →
      PrimeWindows.Gap.Admissible H →
        PrimeWindows.Gap.Frequency.RegularV D →
          ∀ {r c : ℝ},
            0 < r →
              0 < c →
                (∃ᶠ (x : ℕ) in Filter.atTop,
                    ∃ S ⊆ PrimeWindows.Gap.Frequency.samples H x,
                      r * ↑(PrimeWindows.Gap.Frequency.samples H x).card ≤ ↑S.card ∧
                        ∀ i ∈ S, c ≤ PrimeWindows.Gap.Frequency.Selective.score φ (D x) i) →
                  PrimeWindows.Gap.Extract.Meets PrimeWindows.Gap.Flanks.Follows H

@PrimeWindows.Gap.Frequency.Selective.under_joint : ∀ {H : Finset ℕ} {x : ℕ} {φ : PrimeWindows.Gap.Localize.Test}
  {D : (t : ℕ) → PrimeWindows.Gap.Erase.Data H t} {i : ℕ} {s : PrimeWindows.Gap.Schur.Losses},
  PrimeWindows.Gap.TrialBounds.Moments (D x) φ (fun x => i) s →
    PrimeWindows.Gap.Recompute.adjusted s ≤ PrimeWindows.Gap.Erase.charge φ (fun x => i) (D x) →
      2488801252e-14 ≤ PrimeWindows.Gap.Frequency.Selective.score φ (D x) i

@PrimeWindows.Gap.Frequency.Selective.under_either : ∀ {H : Finset ℕ} {x : ℕ} {φ : PrimeWindows.Gap.Localize.Test}
  {D : (t : ℕ) → PrimeWindows.Gap.Erase.Data H t} {i : ℕ},
  PrimeWindows.Gap.Frequency.Selective.Good φ (D x) i →
    631105459e-14 ≤ PrimeWindows.Gap.Frequency.Selective.score φ (D x) i

@PrimeWindows.Gap.Frequency.Selective.obtain_pair : ∀ {H : Finset ℕ} {φ : PrimeWindows.Gap.Localize.Test}
  {D : (t : ℕ) → PrimeWindows.Gap.Erase.Data H t},
  PrimeWindows.Gap.Frequency.Narrow φ →
    H.card = 34 →
      PrimeWindows.Gap.Admissible H →
        PrimeWindows.Gap.Frequency.RegularV D →
          PrimeWindows.Gap.Frequency.Selective.Portion φ D →
            PrimeWindows.Gap.Extract.Meets PrimeWindows.Gap.Flanks.Follows H

@PrimeWindows.Gap.Frequency.Selective.full_grants : ∀ {H : Finset ℕ} {φ : PrimeWindows.Gap.Localize.Test}
  {D : (t : ℕ) → PrimeWindows.Gap.Erase.Data H t},
  PrimeWindows.Gap.Admissible H →
    PrimeWindows.Gap.Frequency.Primary φ D → PrimeWindows.Gap.Frequency.Selective.Portion φ D

@PrimeWindows.Gap.Frequency.Selective.common_grants : ∀ {H : Finset ℕ} {φ : PrimeWindows.Gap.Localize.Test}
  {D : (t : ℕ) → PrimeWindows.Gap.Erase.Data H t},
  PrimeWindows.Gap.Frequency.Common φ D → PrimeWindows.Gap.Frequency.Selective.Portion φ D

@PrimeWindows.Gap.Frequency.Selective.by_portion : ∀ {H : Finset ℕ} {v : PrimeWindows.Gap.Frequency.FullRoots.Table}
  {o : ℕ → PrimeWindows.Gap.Frequency.FullRoots.Other},
  PrimeWindows.Gap.Admissible H →
    PrimeWindows.Gap.Frequency.Selective.Portion PrimeWindows.Gap.Frequency.FullRoots.fixedTest
        (PrimeWindows.Gap.Frequency.FullRoots.data H v o) →
      PrimeWindows.Gap.Frequency.Selective.Enough H

@PrimeWindows.Gap.Frequency.Selective.by_signal : ∀ {H : Finset ℕ},
  PrimeWindows.Gap.Frequency.FullRoots.Signal H → PrimeWindows.Gap.Frequency.Selective.Enough H

PrimeWindows.Gap.Frequency.Selective.capture : (∀ (H : Finset ℕ),
    H.card = 34 → PrimeWindows.Gap.Admissible H → PrimeWindows.Gap.Frequency.Selective.Enough H) →
  PrimeWindows.Gap.Extract.Captures PrimeWindows.Gap.Flanks.Follows

PrimeWindows.Gap.Frequency.Selective.combined : (∀ (H : Finset ℕ),
    H.card = 34 → PrimeWindows.Gap.Admissible H → PrimeWindows.Gap.Frequency.Selective.Enough H) →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Flanks.Follows ∧
    PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Extract.After ∧
      5596 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Flanks.Follows 0 1000000 ∧
        5596 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Extract.After 0 1000000

PrimeWindows.Gap.Frequency.Selective.via_mixture : (∀ (H : Finset ℕ),
    H.card = 34 →
      PrimeWindows.Gap.Admissible H →
        ∃ v o,
          PrimeWindows.Gap.Frequency.Selective.Portion PrimeWindows.Gap.Frequency.FullRoots.fixedTest
            (PrimeWindows.Gap.Frequency.FullRoots.data H v o)) →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Flanks.Follows ∧
    PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Extract.After ∧
      5596 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Flanks.Follows 0 1000000 ∧
        5596 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Extract.After 0 1000000

@PrimeWindows.Gap.Extract.Modular.Last.accounting : ∀ {N G : ℕ} {A B D : Finset ℕ},
  0 ∈ D →
    D.card ≤ G + 1 →
      A.card ≤ 90 →
        B.card ≤ 78 →
          (∀ (r : PrimeWindows.Gap.Extract.Modular.Z), N ≤ PrimeWindows.Gap.Extract.Modular.ways A D r) →
            (∀ (r : PrimeWindows.Gap.Extract.Modular.Z), r ≠ 0 → N ≤ PrimeWindows.Gap.Extract.Modular.ways B D r) →
              (∀ (ne : A.Nonempty),
                  A.card = 90 →
                    have C := Finset.range (7 * N) \ PrimeWindows.Gap.Extract.Modular.sums (A.erase (A.max' ne)) D;
                    ∀ i ∈ C, ∀ j ∈ C, i < j → j - i ∈ D) →
                244 * N ≤ 3120 * (G + 1) + 78 ∧ 47 * N < 600 * (G + 1) + 24 ∧ (31200 < N → 47 * N < 600 * (G + 1))

@PrimeWindows.Gap.Extract.Modular.Next.three_exits : ∀ {A B D : Finset ℕ} {N : ℕ},
  0 ∈ D →
    31200 < N →
      600 * D.card ≤ 47 * N ∨ N = 71428 ∧ D.card ≤ 5596 →
        Finset.range (7 * N) ⊆ PrimeWindows.Gap.Extract.Modular.sums A D →
          {i ∈ Finset.range (7 * N) | ↑i ≠ 0} ⊆ PrimeWindows.Gap.Extract.Modular.sums B D →
            91 ≤ A.card ∨
              79 ≤ B.card ∨
                ∃ (ne : A.Nonempty),
                  A.card = 90 ∧
                    have C := Finset.range (7 * N) \ PrimeWindows.Gap.Extract.Modular.sums (A.erase (A.max' ne)) D;
                    ∃ i ∈ C, ∃ j ∈ C, i < j ∧ j - i ∉ D

@PrimeWindows.Gap.Extract.Modular.Next.extend : ∀ {A D : Finset ℕ} {N i j : ℕ},
  A ⊆ Finset.range (7 * N) →
    ¬PrimeWindows.Gap.Extract.Meets (fun x => x ∈ D) A →
      Finset.range (7 * N) ⊆ PrimeWindows.Gap.Extract.Modular.sums A D →
        ∀ (ne : A.Nonempty),
          A.card = 90 →
            i ∈ Finset.range (7 * N) \ PrimeWindows.Gap.Extract.Modular.sums (A.erase (A.max' ne)) D →
              j ∈ Finset.range (7 * N) \ PrimeWindows.Gap.Extract.Modular.sums (A.erase (A.max' ne)) D →
                i < j →
                  j - i ∉ D →
                    have T := insert j (insert i (A.erase (A.max' ne)));
                    T ⊆ Finset.range (7 * N) ∧ T.card = 91 ∧ ¬PrimeWindows.Gap.Extract.Meets (fun x => x ∈ D) T

@PrimeWindows.Gap.Extract.Modular.Next.thin : ∀ {D S : Finset ℕ} {L N : ℕ},
  S ⊆ Finset.range (7 * N) →
    ¬PrimeWindows.Gap.Extract.Meets (fun x => x ∈ PrimeWindows.Gap.Extract.Modular.allowed (fun x => x ∈ D) L) S →
      91 ≤ S.card ∨ 79 ≤ S.card ∧ PrimeWindows.Gap.Extract.misses S 7 →
        14 * N ≤ L + 2 → ∃ H, PrimeWindows.Gap.Extract.Modular.Next.Fresh D L H

@PrimeWindows.Gap.Extract.Modular.Next.generate : ∀ {D : Finset ℕ} {L N : ℕ},
  31200 < N →
    14 * N ≤ L + 2 →
      600 * (D.card + 1) ≤ 47 * N ∨ N = 71428 ∧ D.card < 5596 → ∃ H, PrimeWindows.Gap.Extract.Modular.Next.Fresh D L H

PrimeWindows.Gap.Extract.Modular.Next.million : ∀ (D : Finset ℕ),
  D.card < 5596 → ∃ H, PrimeWindows.Gap.Extract.Modular.Next.Fresh D 1000000 H

@PrimeWindows.Gap.Extract.Modular.Next.accept : ∀ {D H : Finset ℕ} {E : ℕ → Prop},
  PrimeWindows.Gap.Extract.Modular.Next.Sound E D →
    PrimeWindows.Gap.Extract.Modular.Next.Fresh D 1000000 H →
      PrimeWindows.Gap.Extract.Meets E H →
        ∃ d ∉ D, PrimeWindows.Gap.Extract.Modular.Next.Sound E (insert d D) ∧ (insert d D).card = D.card + 1

@PrimeWindows.Gap.Extract.Modular.Next.fresh_question : ∀ {S : Finset ℕ} (s : S.card < 5596),
  PrimeWindows.Gap.Extract.Modular.Next.Fresh S 1000000 (PrimeWindows.Gap.Extract.Modular.Next.question S s)

@PrimeWindows.Gap.Extract.Modular.Next.verified : ∀ {D : Finset ℕ} {E : ℕ → Prop} {n : ℕ},
  PrimeWindows.Gap.Extract.Modular.Next.Trace E n D → PrimeWindows.Gap.Extract.Modular.Next.Sound E D ∧ D.card = n

@PrimeWindows.Gap.Extract.Modular.Next.progress : ∀ {E : ℕ → Prop},
  PrimeWindows.Gap.Extract.Modular.Next.OnSelected E →
    ∀ n ≤ 5596, ∃ S, PrimeWindows.Gap.Extract.Modular.Next.Trace E n S

@PrimeWindows.Gap.Extract.Modular.Next.at_goal : ∀ {E : ℕ → Prop},
  PrimeWindows.Gap.Extract.Modular.Next.OnSelected E → 5596 ≤ PrimeWindows.Gap.Extract.Tally E 0 1000000

@PrimeWindows.Gap.Extract.Modular.Next.obstruction : ∀ {E : ℕ → Prop},
  PrimeWindows.Gap.Extract.Tally E 0 1000000 < 5596 →
    ∃ H, PrimeWindows.Gap.Extract.Modular.Next.Fresh ∅ 1000000 H ∧ ¬PrimeWindows.Gap.Extract.Meets E H

PrimeWindows.Gap.Extract.Modular.Next.meaning : ∀ (code d : ℕ),
  d ∈ PrimeWindows.Gap.Extract.Modular.Next.decode code ↔ 0 < d ∧ d ≤ 1000000 ∧ code.testBit d = true

@PrimeWindows.Gap.Extract.Modular.Next.certificate : ∀ {H : Finset ℕ} {code : ℕ},
  H.card = 34 →
    (∀ i ∈ H, i ≤ 1000000) →
      (∀ p ∈ Finset.range 35, Nat.Prime p → ∃ r ∈ Finset.range p, ∀ i ∈ H, i % p ≠ r) →
        (∀ i ∈ H, ∀ j ∈ H, i < j → code.testBit (j - i) = false) →
          PrimeWindows.Gap.Extract.Modular.Next.Fresh (PrimeWindows.Gap.Extract.Modular.Next.decode code) 1000000 H

@PrimeWindows.Gap.Frequency.Selective.mem_pool : ∀ {S H : Finset ℕ},
  H ∈ PrimeWindows.Gap.Frequency.Selective.pool S ↔ PrimeWindows.Gap.Extract.Modular.Next.Fresh S 1000000 H

@PrimeWindows.Gap.Frequency.Selective.nonempty : ∀ {S : Finset ℕ},
  S.card < 5596 → (PrimeWindows.Gap.Frequency.Selective.pool S).Nonempty

@PrimeWindows.Gap.Frequency.Selective.one : ∀ {H : Finset ℕ},
  H.card = 34 →
    PrimeWindows.Gap.Admissible H →
      PrimeWindows.Gap.Frequency.Selective.Enough H → PrimeWindows.Gap.Extract.Meets PrimeWindows.Gap.Flanks.Follows H

PrimeWindows.Gap.Frequency.Selective.size : ∀ (E : ℕ → Prop),
  (PrimeWindows.Gap.Frequency.Selective.known E).card = PrimeWindows.Gap.Extract.Tally E 0 1000000

@PrimeWindows.Gap.Frequency.Selective.blocked : ∀ {H : Finset ℕ} {E : ℕ → Prop},
  H ∈ PrimeWindows.Gap.Frequency.Selective.pool (PrimeWindows.Gap.Frequency.Selective.known E) →
    ¬PrimeWindows.Gap.Extract.Meets E H

@PrimeWindows.Gap.Frequency.Selective.zero : ∀ {H : Finset ℕ} {E : ℕ → Prop},
  (∀ (d : ℕ), PrimeWindows.Gap.Flanks.Follows d → E d) →
    H ∈ PrimeWindows.Gap.Frequency.Selective.pool (PrimeWindows.Gap.Frequency.Selective.known E) →
      ¬PrimeWindows.Gap.Frequency.Selective.Enough H

@PrimeWindows.Gap.Frequency.Selective.obstruction : ∀ {E : ℕ → Prop},
  (∀ (d : ℕ), PrimeWindows.Gap.Flanks.Follows d → E d) →
    PrimeWindows.Gap.Extract.Tally E 0 1000000 < 5596 →
      ∃ S,
        S.card < 5596 ∧
          (PrimeWindows.Gap.Frequency.Selective.pool S).Nonempty ∧
            (∀ H ∈ PrimeWindows.Gap.Frequency.Selective.pool S, ¬PrimeWindows.Gap.Frequency.Selective.Enough H) ∧
              ∀ (v : Finset ℕ → PrimeWindows.Gap.Frequency.FullRoots.Table)
                (o : Finset ℕ → ℕ → PrimeWindows.Gap.Frequency.FullRoots.Other) (e : ℝ),
                0 < e →
                  ∀ᶠ (x : ℕ) in Filter.atTop,
                    ∀ H ∈ PrimeWindows.Gap.Frequency.Selective.pool S,
                      PrimeWindows.Gap.Frequency.Selective.useful PrimeWindows.Gap.Frequency.FullRoots.fixedTest
                          (PrimeWindows.Gap.Frequency.FullRoots.data H (v H) (o H) x) ≤
                        e

PrimeWindows.Gap.Frequency.Selective.adaptive : (∀ (S : Finset ℕ),
    S.card < 5596 → ∃ H ∈ PrimeWindows.Gap.Frequency.Selective.pool S, PrimeWindows.Gap.Frequency.Selective.Enough H) →
  5596 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Flanks.Follows 0 1000000 ∧
    5596 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Extract.After 0 1000000

@PrimeWindows.Gap.Frequency.Selective.moves : ∀ {S : Finset ℕ},
  PrimeWindows.Gap.Frequency.Selective.moving S ↔
    ∃ H ∈ PrimeWindows.Gap.Frequency.Selective.pool S, PrimeWindows.Gap.Frequency.Selective.Enough H

PrimeWindows.Gap.Frequency.Selective.by_moving : (∀ (S : Finset ℕ),
    S.card < 5596 → PrimeWindows.Gap.Frequency.Selective.moving S) →
  5596 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Flanks.Follows 0 1000000 ∧
    5596 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Extract.After 0 1000000

PrimeWindows.Gap.Frequency.Selective.from_density : (∀ (S : Finset ℕ),
    S.card < 5596 →
      ∃ H ∈ PrimeWindows.Gap.Frequency.Selective.pool S,
        ∃ v o,
          PrimeWindows.Gap.Frequency.Selective.Portion PrimeWindows.Gap.Frequency.FullRoots.fixedTest
            (PrimeWindows.Gap.Frequency.FullRoots.data H v o)) →
  5596 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Flanks.Follows 0 1000000 ∧
    5596 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Extract.After 0 1000000

@PrimeWindows.Gap.Frequency.Selective.credit : ∀ {H : Finset ℕ},
  H.card = 34 →
    ∀ (v : PrimeWindows.Gap.Frequency.FullRoots.Table) (o : ℕ → PrimeWindows.Gap.Frequency.FullRoots.Other) (x : ℕ)
      (φ : PrimeWindows.Gap.Localize.Test),
      PrimeWindows.Gap.Frequency.Selective.useful φ (PrimeWindows.Gap.Frequency.FullRoots.data H v o x) ≤
        PrimeWindows.Gap.Frequency.Selective.pooledBank φ H x v

@PrimeWindows.Gap.Frequency.Selective.bank_cap : ∀ {H : Finset ℕ} {x : ℕ} {φ : PrimeWindows.Gap.Localize.Test},
  H.card = 34 →
    ∀ (v : PrimeWindows.Gap.Frequency.FullRoots.Table) (o : PrimeWindows.Gap.Frequency.FullRoots.Other) {n : ℕ},
      n ∈ PrimeWindows.Gap.Frequency.activeSet H φ x →
        PrimeWindows.Gap.Frequency.Selective.localCost H x v n o ≤
          if 1 < (PrimeWindows.Gap.Progression.hits H n).card then
            58.535337766 *
              (PrimeWindows.Gap.Frequency.FullRoots.data H v (fun x => PrimeWindows.Gap.Frequency.Selective.unitProbe)
                      x).y₁
                  n ^
                2
          else 0

@PrimeWindows.Gap.Frequency.Selective.pay_bank : ∀ {H : Finset ℕ},
  H.card = 34 →
    ∀ (v : PrimeWindows.Gap.Frequency.FullRoots.Table) (φ : PrimeWindows.Gap.Localize.Test) (x : ℕ),
      PrimeWindows.Gap.Frequency.Selective.pooledBank φ H x v ≤
        58.535337766 *
          (PrimeWindows.Gap.Frequency.alt φ
              (PrimeWindows.Gap.Frequency.FullRoots.data H v (fun x => PrimeWindows.Gap.Frequency.Selective.unitProbe)
                x)).pairMass

@PrimeWindows.Gap.Frequency.Selective.by_bank : ∀ {H : Finset ℕ} {φ : PrimeWindows.Gap.Localize.Test},
  PrimeWindows.Gap.Frequency.Narrow φ →
    H.card = 34 →
      PrimeWindows.Gap.Admissible H →
        ∀ {v : PrimeWindows.Gap.Frequency.FullRoots.Table} {η : ℝ},
          0 < η →
            (∃ᶠ (x : ℕ) in Filter.atTop, η < PrimeWindows.Gap.Frequency.Selective.pooledBank φ H x v) →
              PrimeWindows.Gap.Extract.Meets PrimeWindows.Gap.Flanks.Follows H

@PrimeWindows.Gap.Frequency.Selective.per_class : ∀ {H : Finset ℕ} {x : ℕ},
  H.card = 34 →
    ∀ {i : ℕ},
      i ∈ PrimeWindows.Gap.Frequency.samples H x →
        ∀ (v : PrimeWindows.Gap.Frequency.FullRoots.Table) (o : PrimeWindows.Gap.Frequency.FullRoots.Other)
          (φ : PrimeWindows.Gap.Localize.Test),
          max 0
              (PrimeWindows.Gap.Frequency.Selective.score φ
                (PrimeWindows.Gap.Frequency.FullRoots.data H v (fun x => o) x) i) ≤
            PrimeWindows.Gap.TrialBounds.avg x φ (fun x => i) (PrimeWindows.Gap.Frequency.Selective.bank H x v)

@PrimeWindows.Gap.Frequency.Selective.portions : ∀ {H : Finset ℕ} {x : ℕ} {φ : PrimeWindows.Gap.Localize.Test},
  H.card = 34 →
    PrimeWindows.Gap.Admissible H →
      ∀ {v : PrimeWindows.Gap.Frequency.FullRoots.Table} {S : Finset ℕ},
        S ⊆ PrimeWindows.Gap.Frequency.samples H x →
          ∀ {r c : ℝ},
            r * ↑(PrimeWindows.Gap.Frequency.samples H x).card ≤ ↑S.card →
              (∀ i ∈ S,
                  ∃ o,
                    c ≤
                      PrimeWindows.Gap.Frequency.Selective.score φ
                        (PrimeWindows.Gap.Frequency.FullRoots.data H v (fun x => o) x) i) →
                0 ≤ c → r * c ≤ PrimeWindows.Gap.Frequency.Selective.pooledBank φ H x v

@PrimeWindows.Gap.Frequency.Selective.separate : ∀ {H : Finset ℕ} {φ : PrimeWindows.Gap.Localize.Test},
  PrimeWindows.Gap.Frequency.Narrow φ →
    H.card = 34 →
      PrimeWindows.Gap.Admissible H →
        ∀ {v : PrimeWindows.Gap.Frequency.FullRoots.Table},
          PrimeWindows.Gap.Frequency.Selective.Mixture φ H v →
            PrimeWindows.Gap.Extract.Meets PrimeWindows.Gap.Flanks.Follows H

PrimeWindows.Gap.Frequency.Selective.all_separate : (∀ (H : Finset ℕ),
    H.card = 34 →
      PrimeWindows.Gap.Admissible H →
        ∃ v, PrimeWindows.Gap.Frequency.Selective.Mixture PrimeWindows.Gap.Frequency.FullRoots.fixedTest H v) →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Flanks.Follows ∧
    PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Extract.After ∧
      5596 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Flanks.Follows 0 1000000 ∧
        5596 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Extract.After 0 1000000

@PrimeWindows.Gap.Extract.Modular.Last.balance : ∀ {B D : Finset ℕ} {U : ℕ},
  B.card = 78 →
    (∀ (i : PrimeWindows.Gap.Extract.Modular.Z), PrimeWindows.Gap.Extract.Modular.mass D i ≤ U) →
      ∀ (i : PrimeWindows.Gap.Extract.Modular.Z),
        PrimeWindows.Gap.Extract.Modular.act B (PrimeWindows.Gap.Extract.Modular.Last.lossAt D U) i +
            PrimeWindows.Gap.Extract.Modular.ways B D i =
          78 * U

@PrimeWindows.Gap.Extract.Modular.Last.spent : ∀ {D : Finset ℕ} {U : ℕ},
  (∀ (i : PrimeWindows.Gap.Extract.Modular.Z), PrimeWindows.Gap.Extract.Modular.mass D i ≤ U) →
    ∑ i, PrimeWindows.Gap.Extract.Modular.Last.lossAt D U i + D.card = 7 * U

@PrimeWindows.Gap.Extract.Modular.Last.one_fee : ∀ {B D : Finset ℕ} {N U : ℕ},
  B.card = 78 →
    (∀ (i : PrimeWindows.Gap.Extract.Modular.Z), PrimeWindows.Gap.Extract.Modular.mass D i ≤ U) →
      (∀ (r : PrimeWindows.Gap.Extract.Modular.Z), r ≠ 0 → N ≤ PrimeWindows.Gap.Extract.Modular.ways B D r) →
        ∀ (j i : PrimeWindows.Gap.Extract.Modular.Z),
          i ≠ -j →
            PrimeWindows.Gap.Extract.Modular.mass B j * (U - PrimeWindows.Gap.Extract.Modular.mass D i) + N ≤ 78 * U

@PrimeWindows.Gap.Extract.Modular.Last.sum_fee : ∀ {B D : Finset ℕ} {j : PrimeWindows.Gap.Extract.Modular.Z}
  {N U T h k : ℕ},
  B.card = 78 →
    (∀ (i : PrimeWindows.Gap.Extract.Modular.Z), PrimeWindows.Gap.Extract.Modular.mass D i ≤ U) →
      (∀ (r : PrimeWindows.Gap.Extract.Modular.Z), r ≠ 0 → N ≤ PrimeWindows.Gap.Extract.Modular.ways B D r) →
        D.card = T →
          PrimeWindows.Gap.Extract.Modular.mass B j ≤ k + h →
            (∀ (i : PrimeWindows.Gap.Extract.Modular.Z), i ≠ j → PrimeWindows.Gap.Extract.Modular.mass B i ≤ k) →
              78 * U + 6 * N ≤ 78 * T + k * (7 * U - T) + h * U

@PrimeWindows.Gap.Extract.Modular.Last.deposit : ∀ {B D : Finset ℕ} {j : PrimeWindows.Gap.Extract.Modular.Z} {k : ℕ},
  B.card = 78 →
    (∀ (i : PrimeWindows.Gap.Extract.Modular.Z), i ≠ -j → k ≤ PrimeWindows.Gap.Extract.Modular.mass D i) →
      (78 - PrimeWindows.Gap.Extract.Modular.mass B j) * k +
          PrimeWindows.Gap.Extract.Modular.mass B j * PrimeWindows.Gap.Extract.Modular.mass D (-j) ≤
        PrimeWindows.Gap.Extract.Modular.ways B D 0

@PrimeWindows.Gap.Extract.Modular.Last.reverse_fee : ∀ {B D : Finset ℕ} {j : PrimeWindows.Gap.Extract.Modular.Z}
  {N U h k : ℕ},
  B.card = 78 →
    (∀ (i : PrimeWindows.Gap.Extract.Modular.Z), PrimeWindows.Gap.Extract.Modular.mass D i ≤ U) →
      (∀ (r : PrimeWindows.Gap.Extract.Modular.Z), r ≠ 0 → N ≤ PrimeWindows.Gap.Extract.Modular.ways B D r) →
        h ≤ PrimeWindows.Gap.Extract.Modular.mass B j →
          78 * U + h * k < h * U + N + h →
            ∀ (i : PrimeWindows.Gap.Extract.Modular.Z), i ≠ -j → k ≤ PrimeWindows.Gap.Extract.Modular.mass D i

@PrimeWindows.Gap.Extract.Modular.Last.peak28 : ∀ {B D : Finset ℕ} {j : PrimeWindows.Gap.Extract.Modular.Z},
  B.card = 78 →
    (∀ (i : PrimeWindows.Gap.Extract.Modular.Z), PrimeWindows.Gap.Extract.Modular.mass D i ≤ 1320) →
      (∀ (r : PrimeWindows.Gap.Extract.Modular.Z), r ≠ 0 → 71428 ≤ PrimeWindows.Gap.Extract.Modular.ways B D r) →
        D.card = 5596 →
          (∀ (i : PrimeWindows.Gap.Extract.Modular.Z),
              PrimeWindows.Gap.Extract.Modular.mass B i ≤ PrimeWindows.Gap.Extract.Modular.mass B j) →
            28 ≤ PrimeWindows.Gap.Extract.Modular.mass B j

@PrimeWindows.Gap.Extract.Modular.Last.peak69 : ∀ {B D : Finset ℕ} {j : PrimeWindows.Gap.Extract.Modular.Z},
  B.card = 78 →
    (∀ (i : PrimeWindows.Gap.Extract.Modular.Z), PrimeWindows.Gap.Extract.Modular.mass D i ≤ 1320) →
      (∀ (r : PrimeWindows.Gap.Extract.Modular.Z), r ≠ 0 → 71428 ≤ PrimeWindows.Gap.Extract.Modular.ways B D r) →
        D.card = 5596 →
          (∀ (i : PrimeWindows.Gap.Extract.Modular.Z),
              PrimeWindows.Gap.Extract.Modular.mass B i ≤ PrimeWindows.Gap.Extract.Modular.mass B j) →
            69 ≤ PrimeWindows.Gap.Extract.Modular.mass B j

@PrimeWindows.Gap.Extract.Modular.Last.ceiling : ∀ {B D : Finset ℕ} {j : PrimeWindows.Gap.Extract.Modular.Z},
  B.card = 78 →
    (∀ (i : PrimeWindows.Gap.Extract.Modular.Z), PrimeWindows.Gap.Extract.Modular.mass D i ≤ 1320) →
      (∀ (r : PrimeWindows.Gap.Extract.Modular.Z), r ≠ 0 → 71428 ≤ PrimeWindows.Gap.Extract.Modular.ways B D r) →
        D.card = 5596 →
          69 ≤ PrimeWindows.Gap.Extract.Modular.mass B j →
            ∀ (i : PrimeWindows.Gap.Extract.Modular.Z), PrimeWindows.Gap.Extract.Modular.mass D i ≤ 1038

@PrimeWindows.Gap.Extract.Modular.Last.reserve : ∀ {B D : Finset ℕ} {j : PrimeWindows.Gap.Extract.Modular.Z} {k : ℕ},
  B.card = 78 →
    (∀ (r : PrimeWindows.Gap.Extract.Modular.Z), r ≠ 0 → 71428 ≤ PrimeWindows.Gap.Extract.Modular.ways B D r) →
      D.card = 5596 →
        (∀ (i : PrimeWindows.Gap.Extract.Modular.Z), i ≠ -j → k ≤ PrimeWindows.Gap.Extract.Modular.mass D i) →
          (78 - PrimeWindows.Gap.Extract.Modular.mass B j) * k +
                PrimeWindows.Gap.Extract.Modular.mass B j * (3 * k - 2641) >
              7920 →
            PrimeWindows.Gap.Extract.Modular.mass D (-j) + 2641 < 3 * k

@PrimeWindows.Gap.Extract.Modular.Last.floors : ∀ {B D : Finset ℕ} {j : PrimeWindows.Gap.Extract.Modular.Z},
  B.card = 78 →
    (∀ (i : PrimeWindows.Gap.Extract.Modular.Z), PrimeWindows.Gap.Extract.Modular.mass D i ≤ 1320) →
      (∀ (r : PrimeWindows.Gap.Extract.Modular.Z), r ≠ 0 → 71428 ≤ PrimeWindows.Gap.Extract.Modular.ways B D r) →
        D.card = 5596 →
          (∀ (i : PrimeWindows.Gap.Extract.Modular.Z),
              PrimeWindows.Gap.Extract.Modular.mass B i ≤ PrimeWindows.Gap.Extract.Modular.mass B j) →
            ∃ k,
              900 ≤ k ∧
                k ≤ 916 ∧
                  PrimeWindows.Gap.Extract.Modular.mass D (-j) + 2641 < 3 * k ∧
                    ∀ (i : PrimeWindows.Gap.Extract.Modular.Z), i ≠ -j → k ≤ PrimeWindows.Gap.Extract.Modular.mass D i

@PrimeWindows.Gap.Extract.Modular.Last.missing : ∀ {A : Finset ℕ},
  A.card = 89 →
    (∀ (i : PrimeWindows.Gap.Extract.Modular.Z), PrimeWindows.Gap.Extract.Modular.mass A i ≤ 13) →
      ∃ s t,
        ∀ (i : PrimeWindows.Gap.Extract.Modular.Z),
          ((PrimeWindows.Gap.Extract.Modular.mass A i + if s = i then 1 else 0) + if t = i then 1 else 0) = 13

@PrimeWindows.Gap.Extract.Modular.Last.boxes : ∀ {A : Finset ℕ} {s t : PrimeWindows.Gap.Extract.Modular.Z},
  PrimeWindows.Gap.Extract.Modular.Last.voids A s t →
    ∀ (D : Finset ℕ) (r : PrimeWindows.Gap.Extract.Modular.Z),
      PrimeWindows.Gap.Extract.Modular.ways A D r + PrimeWindows.Gap.Extract.Modular.mass D (r - s) +
          PrimeWindows.Gap.Extract.Modular.mass D (r - t) =
        13 * D.card

@PrimeWindows.Gap.Extract.Modular.Last.residual_pair : ∀ {A D : Finset ℕ} {s t : PrimeWindows.Gap.Extract.Modular.Z},
  PrimeWindows.Gap.Extract.Modular.Last.voids A s t →
    D.card = 5596 →
      ∀ (r : PrimeWindows.Gap.Extract.Modular.Z),
        PrimeWindows.Gap.Extract.Modular.mass D (r - s) + PrimeWindows.Gap.Extract.Modular.mass D (r - t) ≤
          PrimeWindows.Gap.Extract.Modular.mass (Finset.range (7 * 71428) \ PrimeWindows.Gap.Extract.Modular.sums A D)
              r +
            1320

@PrimeWindows.Gap.Extract.Modular.Last.aim : ∀ {A : Finset ℕ},
  A.card = 89 →
    (∀ (i : PrimeWindows.Gap.Extract.Modular.Z), PrimeWindows.Gap.Extract.Modular.mass A i ≤ 13) →
      ∀ (j : PrimeWindows.Gap.Extract.Modular.Z),
        j ≠ 0 → ∃ s t, PrimeWindows.Gap.Extract.Modular.Last.voids A s t ∧ s + j - t ≠ -j ∧ s + j + j - t ≠ -j

@PrimeWindows.Gap.Extract.Modular.Last.two_voids : ∀ {A D : Finset ℕ} {j : PrimeWindows.Gap.Extract.Modular.Z} {k : ℕ},
  D.card = 5596 →
    0 ∈ D →
      A.card = 89 →
        (∀ (i : PrimeWindows.Gap.Extract.Modular.Z), PrimeWindows.Gap.Extract.Modular.mass A i ≤ 13) →
          900 ≤ k →
            k ≤ 916 →
              PrimeWindows.Gap.Extract.Modular.mass D (-j) + 2641 < 3 * k →
                (∀ (i : PrimeWindows.Gap.Extract.Modular.Z), i ≠ -j → k ≤ PrimeWindows.Gap.Extract.Modular.mass D i) →
                  (have C := Finset.range (7 * 71428) \ PrimeWindows.Gap.Extract.Modular.sums A D;
                    ∀ i ∈ C, ∀ w ∈ C, i < w → w - i ∈ D) →
                    False

@PrimeWindows.Gap.Extract.Modular.Last.marked : ∀ {N G : ℕ} {A B D : Finset ℕ},
  0 ∈ D →
    D.card ≤ G + 1 →
      A.card ≤ 90 →
        B.card ≤ 78 →
          (∀ (r : PrimeWindows.Gap.Extract.Modular.Z), N ≤ PrimeWindows.Gap.Extract.Modular.ways A D r) →
            (∀ (r : PrimeWindows.Gap.Extract.Modular.Z), r ≠ 0 → N ≤ PrimeWindows.Gap.Extract.Modular.ways B D r) →
              (∀ (ne : A.Nonempty),
                  A.card = 90 →
                    have C := Finset.range (7 * N) \ PrimeWindows.Gap.Extract.Modular.sums (A.erase (A.max' ne)) D;
                    ∀ i ∈ C, ∀ j ∈ C, i < j → j - i ∈ D) →
                (244 * N ≤ 3120 * (G + 1) + 78 ∧ 47 * N < 600 * (G + 1) + 24 ∧ (31200 < N → 47 * N < 600 * (G + 1))) ∧
                  (N = 71428 → 5596 ≤ G)

@PrimeWindows.Gap.Extract.Modular.Last.by_two_slots : ∀ {E : ℕ → Prop},
  PrimeWindows.Gap.Extract.Captures E →
    ∀ {N L : ℕ},
      14 * N ≤ L + 2 →
        (244 * N ≤ 3120 * (PrimeWindows.Gap.Extract.Tally E 0 L + 1) + 78 ∧
            47 * N < 600 * (PrimeWindows.Gap.Extract.Tally E 0 L + 1) + 24 ∧
              (31200 < N → 47 * N < 600 * (PrimeWindows.Gap.Extract.Tally E 0 L + 1))) ∧
          (N = 71428 → 5596 ≤ PrimeWindows.Gap.Extract.Tally E 0 L)

@PrimeWindows.Gap.Frequency.Selective.ceiling_if_short : ∀ {E : ℕ → Prop},
  (∀ (d : ℕ), PrimeWindows.Gap.Flanks.Follows d → E d) →
    PrimeWindows.Gap.Extract.Tally E 0 1000000 < 5596 →
      ∃ S,
        S.card < 5596 ∧
          (PrimeWindows.Gap.Frequency.Selective.pool S).Nonempty ∧
            ∀ (v : Finset ℕ → PrimeWindows.Gap.Frequency.FullRoots.Table) (e : ℝ),
              0 < e →
                ∀ᶠ (x : ℕ) in Filter.atTop,
                  ∀ H ∈ PrimeWindows.Gap.Frequency.Selective.pool S,
                    PrimeWindows.Gap.Frequency.Selective.pooledBank PrimeWindows.Gap.Frequency.FullRoots.fixedTest H x
                        (v H) ≤
                      e

PrimeWindows.Gap.Frequency.Selective.flexible_sizes : (∀ (S : Finset ℕ),
    S.card < 5596 → PrimeWindows.Gap.Frequency.Selective.flexible S) →
  5596 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Flanks.Follows 0 1000000 ∧
    5596 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Extract.After 0 1000000

PrimeWindows.Gap.Frequency.Selective.flexible_from_classes : (∀ (S : Finset ℕ),
    S.card < 5596 →
      ∃ H ∈ PrimeWindows.Gap.Frequency.Selective.pool S,
        ∃ v, PrimeWindows.Gap.Frequency.Selective.Mixture PrimeWindows.Gap.Frequency.FullRoots.fixedTest H v) →
  5596 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Flanks.Follows 0 1000000 ∧
    5596 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Extract.After 0 1000000
```

### E7

For 34 shifts, 181 suffices versus 187 by single deletions. For 38, 207 improves the cited 211. For 50, a weighted deletion with triples gives 291 instead of 295.

```lean
PrimeWindows.Gap.Extract.Single.same_size : (∀ (l : List ℕ),
    l.Perm (List.range 11) → PrimeWindows.Gap.Extract.Single.left l 186 < 34) ∧
  (∃ l, l.Perm (List.range 11) ∧ 34 ≤ PrimeWindows.Gap.Extract.Single.left l 187) ∧
    ∀ (S : Finset ℕ), 181 ≤ S.card → ∃ H ⊆ S, H.card = 34 ∧ PrimeWindows.Gap.Admissible H

PrimeWindows.Gap.Extract.Sites38.select : ∀ (S : Finset ℕ),
  207 ≤ S.card → ∃ H ⊆ S, H.card = 38 ∧ PrimeWindows.Gap.Admissible H

PrimeWindows.Gap.Extract.Sites50.select : ∀ (S : Finset ℕ),
  295 ≤ S.card → ∃ H ⊆ S, H.card = 50 ∧ PrimeWindows.Gap.Admissible H

@PrimeWindows.Gap.Extract.Overlap.funds : ∀ {k m p n : ℕ} {S P : Finset ℕ},
  S.card = m →
    ¬PrimeWindows.Gap.Extract.Overlap.Safe k P S →
      0 < p →
        n + m / p ≤ m + 1 →
          PrimeWindows.Gap.Extract.Wins k (P.erase p) n →
            PrimeWindows.Gap.Extract.mass m p ≤ ∑ x ∈ S, PrimeWindows.Gap.Extract.Overlap.bit S p x

@PrimeWindows.Gap.Extract.Overlap.forbidden : ∀ {k m n : ℕ} {S P : Finset ℕ},
  S.card = m →
    ¬PrimeWindows.Gap.Extract.Overlap.Safe k P S →
      ∀ {x : ℕ},
        x ∈ S →
          ∀ (J : Finset ℕ),
            (∀ p ∈ J, 0 < p) →
              n + 1 + ∑ p ∈ J, (m / p - 1) ≤ m →
                PrimeWindows.Gap.Extract.Wins k (P \ J) n → ∑ p ∈ J, PrimeWindows.Gap.Extract.Overlap.bit S p x < J.card

PrimeWindows.Gap.Extract.Weighted50.select : ∀ (S : Finset ℕ),
  291 ≤ S.card → ∃ H ⊆ S, H.card = 50 ∧ PrimeWindows.Gap.Admissible H
```

### E26

For log log log x ≥ 4096 the theorem gives the stronger bound with 25(log x)^2 in the denominator.

```lean
@SingleBase.Pom.Saturate.both : ∀ {x : ℝ},
  SingleBase.Pom.Large x →
    ↑(SingleBase.Pom.pseudoprimes x).card ≤ ↑(SingleBase.Pom.count 2 x) ∧
      ↑(SingleBase.Pom.count 2 x) < SingleBase.Pom.Saturate.revised x ∧
        SingleBase.Pom.Saturate.revised x < SingleBase.Pom.Saturate.earlier x ∧
          25 * SingleBase.Pom.Saturate.earlier x < SingleBase.Pom.Saturate.printed x
```

### E27

The proved range goes through exp((log x/20)^2) under the same size condition.

```lean
@SingleBase.Pom.Saturate.upper : ∀ {x : ℝ},
  SingleBase.Pom.Large x →
    ∀ {A : ℕ},
      2 ≤ A → ↑A ≤ SingleBase.Pom.Saturate.baseLimit x → ↑(SingleBase.Pom.count A x) < SingleBase.Pom.Saturate.revised x

@SingleBase.Pom.Saturate.size : ∀ {x : ℝ},
  SingleBase.Pom.Large x →
    x < SingleBase.Pom.wideRange x ∧ SingleBase.Pom.wideRange x < SingleBase.Pom.Saturate.baseLimit x
```

### E9

The [50-mark statement and sharpness result](../calculator/recurrence/SixGrid.lean) are checked with the [same sieve as E8](../calculator/recurrence/README.md). See the [axiom reports](citations-e8.txt) for the separate replay.

The width 324 is optimal for 34 marks at multiples of six. The recurrence statement uses the same cited weighted average as E8. The rate needs E10. The E16 inputs for one prescribed class sequence per pattern also suffice for the consecutive claim.

```lean
@PrimeWindows.Gap.Extract.least_six : ∀ {H : Finset ℕ},
  PrimeWindows.Gap.Admissible H → 34 ≤ H.card → (∀ i ∈ H, ∀ j ∈ H, 6 ∣ j - i) → ∃ i ∈ H, ∃ j ∈ H, 324 ≤ j - i

@PrimeWindows.Gap.Extract.cover_six : ∀ {E : ℕ → Prop},
  PrimeWindows.Gap.Extract.Captures E → ∀ {q : ℕ}, 0 < q → ∃ j ∈ Finset.Icc 1 54, E (q * (6 * j))

PrimeWindows.Gap.Published.consequences : PrimeWindows.Gap.Published.printed →
  PrimeWindows.Gap.Extract.Star PrimeWindows.Gap.Extract.After 181 ∧
    5555 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Extract.After 0 1000000 ∧
      (∀ (q : ℕ), 0 < q → ∃ j ∈ Finset.Icc 1 54, PrimeWindows.Gap.Extract.After (q * (6 * j))) ∧
        ∀ (r D : ℕ),
          PrimeWindows.Gap.Progression.Smooth.Fits r D →
            ∃ d ≤ D, PrimeWindows.Gap.Progression.Smooth.Regular r d ∧ PrimeWindows.Gap.Extract.After d

PrimeWindows.Gap.Erase.six_rows : PrimeWindows.Gap.Erase.Limits →
  5555 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Extract.After 0 1000000 ∧
    (∀ (q : ℕ), 0 < q → ∃ j ∈ Finset.Icc 1 54, PrimeWindows.Gap.Extract.After (q * (6 * j))) ∧
      (∃ d ≤ 1320, PrimeWindows.Gap.Progression.Smooth.Regular 37 d ∧ PrimeWindows.Gap.Extract.After d) ∧
        (∃ d ≤ 1080, PrimeWindows.Gap.Progression.Smooth.Regular 41 d ∧ PrimeWindows.Gap.Extract.After d) ∧
          (∃ d ≤ 456, PrimeWindows.Gap.Progression.Smooth.Regular 43 d ∧ PrimeWindows.Gap.Extract.After d) ∧
            ∃ d ≤ 336, PrimeWindows.Gap.Progression.Smooth.Regular 47 d ∧ PrimeWindows.Gap.Extract.After d

PrimeWindows.Gap.OneProgression.corollary : PrimeWindows.Gap.OneProgression.reported →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Extract.After

PrimeWindows.Gap.Frequency.six_from_scores : (∀ (H : Finset ℕ),
    H.card = 34 →
      ∀ (adm : PrimeWindows.Gap.Admissible H),
        ∃ φ D, PrimeWindows.Gap.TrialBounds.Analytic φ (PrimeWindows.Gap.OneProgression.chosen adm) D) →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Extract.After

PrimeWindows.Gap.Frequency.frequency_rows : PrimeWindows.Gap.Frequency.Inputs →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Flanks.Follows ∧
    PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Extract.After

PrimeWindows.Gap.Frequency.cited_rows : (∀ (H : Finset ℕ),
    H.card = 34 →
      PrimeWindows.Gap.Admissible H →
        ∃ φ D,
          PrimeWindows.Gap.Frequency.Narrow φ ∧
            PrimeWindows.Gap.Frequency.RegularV D ∧ PrimeWindows.Gap.Frequency.Primary φ D) →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Flanks.Follows ∧
    PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Extract.After

PrimeWindows.Gap.Frequency.threshold : (∀ (H : Finset ℕ),
    H.card = 34 →
      PrimeWindows.Gap.Admissible H →
        ∃ φ D,
          PrimeWindows.Gap.Frequency.Narrow φ ∧
            PrimeWindows.Gap.Frequency.RegularV D ∧ PrimeWindows.Gap.Frequency.Advantage φ D) →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Flanks.Follows ∧
    PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Extract.After
```

### E12

For arbitrary pairs use Song and Yue, Theorem 3.1116. For consecutive primes after arbitrarily long gaps use their Lemma 3.1115 as in E8. Checked all 561 differences of the pattern. The rate needs E10. The E16 inputs for one prescribed class sequence per pattern also suffice for the consecutive claim.

```lean
PrimeWindows.Gap.Progression.Smooth.marks37 : PrimeWindows.Gap.Progression.Smooth.Shape 37 1320
  PrimeWindows.Gap.Progression.Smooth.set37

PrimeWindows.Gap.Published.smooth_sizes : PrimeWindows.Gap.Published.printed →
  (∃ d ≤ 2880, PrimeWindows.Gap.Progression.Smooth.Regular 31 d ∧ PrimeWindows.Gap.Extract.After d) ∧
    (∃ d ≤ 1320, PrimeWindows.Gap.Progression.Smooth.Regular 37 d ∧ PrimeWindows.Gap.Extract.After d) ∧
      (∃ d ≤ 1080, PrimeWindows.Gap.Progression.Smooth.Regular 41 d ∧ PrimeWindows.Gap.Extract.After d) ∧
        (∃ d ≤ 456, PrimeWindows.Gap.Progression.Smooth.Regular 43 d ∧ PrimeWindows.Gap.Extract.After d) ∧
          ∃ d ≤ 336, PrimeWindows.Gap.Progression.Smooth.Regular 47 d ∧ PrimeWindows.Gap.Extract.After d

PrimeWindows.Gap.Erase.six_rows : PrimeWindows.Gap.Erase.Limits →
  5555 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Extract.After 0 1000000 ∧
    (∀ (q : ℕ), 0 < q → ∃ j ∈ Finset.Icc 1 54, PrimeWindows.Gap.Extract.After (q * (6 * j))) ∧
      (∃ d ≤ 1320, PrimeWindows.Gap.Progression.Smooth.Regular 37 d ∧ PrimeWindows.Gap.Extract.After d) ∧
        (∃ d ≤ 1080, PrimeWindows.Gap.Progression.Smooth.Regular 41 d ∧ PrimeWindows.Gap.Extract.After d) ∧
          (∃ d ≤ 456, PrimeWindows.Gap.Progression.Smooth.Regular 43 d ∧ PrimeWindows.Gap.Extract.After d) ∧
            ∃ d ≤ 336, PrimeWindows.Gap.Progression.Smooth.Regular 47 d ∧ PrimeWindows.Gap.Extract.After d

PrimeWindows.Gap.Differences.five : PrimeWindows.Gap.TwoIn PrimeWindows.Gap.Progression.Smooth.set31 →
  PrimeWindows.Gap.TwoIn PrimeWindows.Gap.Progression.Smooth.set37 →
    PrimeWindows.Gap.TwoIn PrimeWindows.Gap.Progression.Smooth.tight41 →
      PrimeWindows.Gap.TwoIn PrimeWindows.Gap.Progression.Smooth.set43 →
        PrimeWindows.Gap.TwoIn PrimeWindows.Gap.Progression.Smooth.set47 →
          PrimeWindows.Gap.Differences.Bounded PrimeWindows.Gap.Progression.Smooth.Pair 31 2880 ∧
            PrimeWindows.Gap.Differences.Bounded PrimeWindows.Gap.Progression.Smooth.Pair 37 1320 ∧
              PrimeWindows.Gap.Differences.Bounded PrimeWindows.Gap.Progression.Smooth.Pair 41 1080 ∧
                PrimeWindows.Gap.Differences.Bounded PrimeWindows.Gap.Progression.Smooth.Pair 43 456 ∧
                  PrimeWindows.Gap.Differences.Bounded PrimeWindows.Gap.Progression.Smooth.Pair 47 336

PrimeWindows.Gap.Differences.arbitrary : PrimeWindows.Gap.DHL 34 →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Progression.Smooth.Pair

PrimeWindows.Gap.Differences.consecutive : PrimeWindows.Gap.Extract.Counts.Linear 34 →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Extract.After

PrimeWindows.Gap.Differences.frequency : PrimeWindows.Gap.Flanks.Universal →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Flanks.Follows

PrimeWindows.Gap.OneProgression.corollary : PrimeWindows.Gap.OneProgression.reported →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Extract.After

PrimeWindows.Gap.Frequency.six_from_scores : (∀ (H : Finset ℕ),
    H.card = 34 →
      ∀ (adm : PrimeWindows.Gap.Admissible H),
        ∃ φ D, PrimeWindows.Gap.TrialBounds.Analytic φ (PrimeWindows.Gap.OneProgression.chosen adm) D) →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Extract.After

PrimeWindows.Gap.Frequency.frequency_rows : PrimeWindows.Gap.Frequency.Inputs →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Flanks.Follows ∧
    PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Extract.After

PrimeWindows.Gap.Frequency.cited_rows : (∀ (H : Finset ℕ),
    H.card = 34 →
      PrimeWindows.Gap.Admissible H →
        ∃ φ D,
          PrimeWindows.Gap.Frequency.Narrow φ ∧
            PrimeWindows.Gap.Frequency.RegularV D ∧ PrimeWindows.Gap.Frequency.Primary φ D) →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Flanks.Follows ∧
    PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Extract.After

PrimeWindows.Gap.Frequency.threshold : (∀ (H : Finset ℕ),
    H.card = 34 →
      PrimeWindows.Gap.Admissible H →
        ∃ φ D,
          PrimeWindows.Gap.Frequency.Narrow φ ∧
            PrimeWindows.Gap.Frequency.RegularV D ∧ PrimeWindows.Gap.Frequency.Advantage φ D) →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Flanks.Follows ∧
    PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Extract.After
```

### E13

For arbitrary pairs use Song and Yue, Theorem 3.1116. For consecutive primes after arbitrarily long gaps use their Lemma 3.1115 as in E8. Checked all 561 differences of the pattern. The rate needs E10. The E16 inputs for one prescribed class sequence per pattern also suffice for the consecutive claim.

```lean
PrimeWindows.Gap.Progression.Smooth.better41 : PrimeWindows.Gap.Progression.Smooth.Shape 41 1080
  PrimeWindows.Gap.Progression.Smooth.tight41

PrimeWindows.Gap.Published.smooth_sizes : PrimeWindows.Gap.Published.printed →
  (∃ d ≤ 2880, PrimeWindows.Gap.Progression.Smooth.Regular 31 d ∧ PrimeWindows.Gap.Extract.After d) ∧
    (∃ d ≤ 1320, PrimeWindows.Gap.Progression.Smooth.Regular 37 d ∧ PrimeWindows.Gap.Extract.After d) ∧
      (∃ d ≤ 1080, PrimeWindows.Gap.Progression.Smooth.Regular 41 d ∧ PrimeWindows.Gap.Extract.After d) ∧
        (∃ d ≤ 456, PrimeWindows.Gap.Progression.Smooth.Regular 43 d ∧ PrimeWindows.Gap.Extract.After d) ∧
          ∃ d ≤ 336, PrimeWindows.Gap.Progression.Smooth.Regular 47 d ∧ PrimeWindows.Gap.Extract.After d

PrimeWindows.Gap.Erase.six_rows : PrimeWindows.Gap.Erase.Limits →
  5555 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Extract.After 0 1000000 ∧
    (∀ (q : ℕ), 0 < q → ∃ j ∈ Finset.Icc 1 54, PrimeWindows.Gap.Extract.After (q * (6 * j))) ∧
      (∃ d ≤ 1320, PrimeWindows.Gap.Progression.Smooth.Regular 37 d ∧ PrimeWindows.Gap.Extract.After d) ∧
        (∃ d ≤ 1080, PrimeWindows.Gap.Progression.Smooth.Regular 41 d ∧ PrimeWindows.Gap.Extract.After d) ∧
          (∃ d ≤ 456, PrimeWindows.Gap.Progression.Smooth.Regular 43 d ∧ PrimeWindows.Gap.Extract.After d) ∧
            ∃ d ≤ 336, PrimeWindows.Gap.Progression.Smooth.Regular 47 d ∧ PrimeWindows.Gap.Extract.After d

PrimeWindows.Gap.Differences.five : PrimeWindows.Gap.TwoIn PrimeWindows.Gap.Progression.Smooth.set31 →
  PrimeWindows.Gap.TwoIn PrimeWindows.Gap.Progression.Smooth.set37 →
    PrimeWindows.Gap.TwoIn PrimeWindows.Gap.Progression.Smooth.tight41 →
      PrimeWindows.Gap.TwoIn PrimeWindows.Gap.Progression.Smooth.set43 →
        PrimeWindows.Gap.TwoIn PrimeWindows.Gap.Progression.Smooth.set47 →
          PrimeWindows.Gap.Differences.Bounded PrimeWindows.Gap.Progression.Smooth.Pair 31 2880 ∧
            PrimeWindows.Gap.Differences.Bounded PrimeWindows.Gap.Progression.Smooth.Pair 37 1320 ∧
              PrimeWindows.Gap.Differences.Bounded PrimeWindows.Gap.Progression.Smooth.Pair 41 1080 ∧
                PrimeWindows.Gap.Differences.Bounded PrimeWindows.Gap.Progression.Smooth.Pair 43 456 ∧
                  PrimeWindows.Gap.Differences.Bounded PrimeWindows.Gap.Progression.Smooth.Pair 47 336

PrimeWindows.Gap.Differences.arbitrary : PrimeWindows.Gap.DHL 34 →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Progression.Smooth.Pair

PrimeWindows.Gap.Differences.consecutive : PrimeWindows.Gap.Extract.Counts.Linear 34 →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Extract.After

PrimeWindows.Gap.Differences.frequency : PrimeWindows.Gap.Flanks.Universal →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Flanks.Follows

PrimeWindows.Gap.OneProgression.corollary : PrimeWindows.Gap.OneProgression.reported →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Extract.After

PrimeWindows.Gap.Frequency.six_from_scores : (∀ (H : Finset ℕ),
    H.card = 34 →
      ∀ (adm : PrimeWindows.Gap.Admissible H),
        ∃ φ D, PrimeWindows.Gap.TrialBounds.Analytic φ (PrimeWindows.Gap.OneProgression.chosen adm) D) →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Extract.After

PrimeWindows.Gap.Frequency.frequency_rows : PrimeWindows.Gap.Frequency.Inputs →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Flanks.Follows ∧
    PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Extract.After

PrimeWindows.Gap.Frequency.cited_rows : (∀ (H : Finset ℕ),
    H.card = 34 →
      PrimeWindows.Gap.Admissible H →
        ∃ φ D,
          PrimeWindows.Gap.Frequency.Narrow φ ∧
            PrimeWindows.Gap.Frequency.RegularV D ∧ PrimeWindows.Gap.Frequency.Primary φ D) →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Flanks.Follows ∧
    PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Extract.After

PrimeWindows.Gap.Frequency.threshold : (∀ (H : Finset ℕ),
    H.card = 34 →
      PrimeWindows.Gap.Admissible H →
        ∃ φ D,
          PrimeWindows.Gap.Frequency.Narrow φ ∧
            PrimeWindows.Gap.Frequency.RegularV D ∧ PrimeWindows.Gap.Frequency.Advantage φ D) →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Flanks.Follows ∧
    PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Extract.After
```

### E14

For arbitrary pairs use Song and Yue, Theorem 3.1116. For consecutive primes after arbitrarily long gaps use their Lemma 3.1115 as in E8. Checked all 561 differences of the pattern. The rate needs E10. The E16 inputs for one prescribed class sequence per pattern also suffice for the consecutive claim.

```lean
PrimeWindows.Gap.Progression.Smooth.marks43 : PrimeWindows.Gap.Progression.Smooth.Shape 43 456
  PrimeWindows.Gap.Progression.Smooth.set43

PrimeWindows.Gap.Published.smooth_sizes : PrimeWindows.Gap.Published.printed →
  (∃ d ≤ 2880, PrimeWindows.Gap.Progression.Smooth.Regular 31 d ∧ PrimeWindows.Gap.Extract.After d) ∧
    (∃ d ≤ 1320, PrimeWindows.Gap.Progression.Smooth.Regular 37 d ∧ PrimeWindows.Gap.Extract.After d) ∧
      (∃ d ≤ 1080, PrimeWindows.Gap.Progression.Smooth.Regular 41 d ∧ PrimeWindows.Gap.Extract.After d) ∧
        (∃ d ≤ 456, PrimeWindows.Gap.Progression.Smooth.Regular 43 d ∧ PrimeWindows.Gap.Extract.After d) ∧
          ∃ d ≤ 336, PrimeWindows.Gap.Progression.Smooth.Regular 47 d ∧ PrimeWindows.Gap.Extract.After d

PrimeWindows.Gap.Erase.six_rows : PrimeWindows.Gap.Erase.Limits →
  5555 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Extract.After 0 1000000 ∧
    (∀ (q : ℕ), 0 < q → ∃ j ∈ Finset.Icc 1 54, PrimeWindows.Gap.Extract.After (q * (6 * j))) ∧
      (∃ d ≤ 1320, PrimeWindows.Gap.Progression.Smooth.Regular 37 d ∧ PrimeWindows.Gap.Extract.After d) ∧
        (∃ d ≤ 1080, PrimeWindows.Gap.Progression.Smooth.Regular 41 d ∧ PrimeWindows.Gap.Extract.After d) ∧
          (∃ d ≤ 456, PrimeWindows.Gap.Progression.Smooth.Regular 43 d ∧ PrimeWindows.Gap.Extract.After d) ∧
            ∃ d ≤ 336, PrimeWindows.Gap.Progression.Smooth.Regular 47 d ∧ PrimeWindows.Gap.Extract.After d

PrimeWindows.Gap.Differences.five : PrimeWindows.Gap.TwoIn PrimeWindows.Gap.Progression.Smooth.set31 →
  PrimeWindows.Gap.TwoIn PrimeWindows.Gap.Progression.Smooth.set37 →
    PrimeWindows.Gap.TwoIn PrimeWindows.Gap.Progression.Smooth.tight41 →
      PrimeWindows.Gap.TwoIn PrimeWindows.Gap.Progression.Smooth.set43 →
        PrimeWindows.Gap.TwoIn PrimeWindows.Gap.Progression.Smooth.set47 →
          PrimeWindows.Gap.Differences.Bounded PrimeWindows.Gap.Progression.Smooth.Pair 31 2880 ∧
            PrimeWindows.Gap.Differences.Bounded PrimeWindows.Gap.Progression.Smooth.Pair 37 1320 ∧
              PrimeWindows.Gap.Differences.Bounded PrimeWindows.Gap.Progression.Smooth.Pair 41 1080 ∧
                PrimeWindows.Gap.Differences.Bounded PrimeWindows.Gap.Progression.Smooth.Pair 43 456 ∧
                  PrimeWindows.Gap.Differences.Bounded PrimeWindows.Gap.Progression.Smooth.Pair 47 336

PrimeWindows.Gap.Differences.arbitrary : PrimeWindows.Gap.DHL 34 →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Progression.Smooth.Pair

PrimeWindows.Gap.Differences.consecutive : PrimeWindows.Gap.Extract.Counts.Linear 34 →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Extract.After

PrimeWindows.Gap.Differences.frequency : PrimeWindows.Gap.Flanks.Universal →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Flanks.Follows

PrimeWindows.Gap.OneProgression.corollary : PrimeWindows.Gap.OneProgression.reported →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Extract.After

PrimeWindows.Gap.Frequency.six_from_scores : (∀ (H : Finset ℕ),
    H.card = 34 →
      ∀ (adm : PrimeWindows.Gap.Admissible H),
        ∃ φ D, PrimeWindows.Gap.TrialBounds.Analytic φ (PrimeWindows.Gap.OneProgression.chosen adm) D) →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Extract.After

PrimeWindows.Gap.Frequency.frequency_rows : PrimeWindows.Gap.Frequency.Inputs →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Flanks.Follows ∧
    PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Extract.After

PrimeWindows.Gap.Frequency.cited_rows : (∀ (H : Finset ℕ),
    H.card = 34 →
      PrimeWindows.Gap.Admissible H →
        ∃ φ D,
          PrimeWindows.Gap.Frequency.Narrow φ ∧
            PrimeWindows.Gap.Frequency.RegularV D ∧ PrimeWindows.Gap.Frequency.Primary φ D) →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Flanks.Follows ∧
    PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Extract.After

PrimeWindows.Gap.Frequency.threshold : (∀ (H : Finset ℕ),
    H.card = 34 →
      PrimeWindows.Gap.Admissible H →
        ∃ φ D,
          PrimeWindows.Gap.Frequency.Narrow φ ∧
            PrimeWindows.Gap.Frequency.RegularV D ∧ PrimeWindows.Gap.Frequency.Advantage φ D) →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Flanks.Follows ∧
    PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Extract.After
```

### E15

For arbitrary pairs use Song and Yue, Theorem 3.1116. For consecutive primes after arbitrarily long gaps use their Lemma 3.1115 as in E8. Checked all 561 differences of the pattern. The rate needs E10. The E16 inputs for one prescribed class sequence per pattern also suffice for the consecutive claim.

```lean
PrimeWindows.Gap.Progression.Smooth.marks47 : PrimeWindows.Gap.Progression.Smooth.Shape 47 336
  PrimeWindows.Gap.Progression.Smooth.set47

PrimeWindows.Gap.Published.smooth_sizes : PrimeWindows.Gap.Published.printed →
  (∃ d ≤ 2880, PrimeWindows.Gap.Progression.Smooth.Regular 31 d ∧ PrimeWindows.Gap.Extract.After d) ∧
    (∃ d ≤ 1320, PrimeWindows.Gap.Progression.Smooth.Regular 37 d ∧ PrimeWindows.Gap.Extract.After d) ∧
      (∃ d ≤ 1080, PrimeWindows.Gap.Progression.Smooth.Regular 41 d ∧ PrimeWindows.Gap.Extract.After d) ∧
        (∃ d ≤ 456, PrimeWindows.Gap.Progression.Smooth.Regular 43 d ∧ PrimeWindows.Gap.Extract.After d) ∧
          ∃ d ≤ 336, PrimeWindows.Gap.Progression.Smooth.Regular 47 d ∧ PrimeWindows.Gap.Extract.After d

PrimeWindows.Gap.Erase.six_rows : PrimeWindows.Gap.Erase.Limits →
  5555 ≤ PrimeWindows.Gap.Extract.Tally PrimeWindows.Gap.Extract.After 0 1000000 ∧
    (∀ (q : ℕ), 0 < q → ∃ j ∈ Finset.Icc 1 54, PrimeWindows.Gap.Extract.After (q * (6 * j))) ∧
      (∃ d ≤ 1320, PrimeWindows.Gap.Progression.Smooth.Regular 37 d ∧ PrimeWindows.Gap.Extract.After d) ∧
        (∃ d ≤ 1080, PrimeWindows.Gap.Progression.Smooth.Regular 41 d ∧ PrimeWindows.Gap.Extract.After d) ∧
          (∃ d ≤ 456, PrimeWindows.Gap.Progression.Smooth.Regular 43 d ∧ PrimeWindows.Gap.Extract.After d) ∧
            ∃ d ≤ 336, PrimeWindows.Gap.Progression.Smooth.Regular 47 d ∧ PrimeWindows.Gap.Extract.After d

PrimeWindows.Gap.Differences.five : PrimeWindows.Gap.TwoIn PrimeWindows.Gap.Progression.Smooth.set31 →
  PrimeWindows.Gap.TwoIn PrimeWindows.Gap.Progression.Smooth.set37 →
    PrimeWindows.Gap.TwoIn PrimeWindows.Gap.Progression.Smooth.tight41 →
      PrimeWindows.Gap.TwoIn PrimeWindows.Gap.Progression.Smooth.set43 →
        PrimeWindows.Gap.TwoIn PrimeWindows.Gap.Progression.Smooth.set47 →
          PrimeWindows.Gap.Differences.Bounded PrimeWindows.Gap.Progression.Smooth.Pair 31 2880 ∧
            PrimeWindows.Gap.Differences.Bounded PrimeWindows.Gap.Progression.Smooth.Pair 37 1320 ∧
              PrimeWindows.Gap.Differences.Bounded PrimeWindows.Gap.Progression.Smooth.Pair 41 1080 ∧
                PrimeWindows.Gap.Differences.Bounded PrimeWindows.Gap.Progression.Smooth.Pair 43 456 ∧
                  PrimeWindows.Gap.Differences.Bounded PrimeWindows.Gap.Progression.Smooth.Pair 47 336

PrimeWindows.Gap.Differences.arbitrary : PrimeWindows.Gap.DHL 34 →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Progression.Smooth.Pair

PrimeWindows.Gap.Differences.consecutive : PrimeWindows.Gap.Extract.Counts.Linear 34 →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Extract.After

PrimeWindows.Gap.Differences.frequency : PrimeWindows.Gap.Flanks.Universal →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Flanks.Follows

PrimeWindows.Gap.OneProgression.corollary : PrimeWindows.Gap.OneProgression.reported →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Extract.After

PrimeWindows.Gap.Frequency.six_from_scores : (∀ (H : Finset ℕ),
    H.card = 34 →
      ∀ (adm : PrimeWindows.Gap.Admissible H),
        ∃ φ D, PrimeWindows.Gap.TrialBounds.Analytic φ (PrimeWindows.Gap.OneProgression.chosen adm) D) →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Extract.After

PrimeWindows.Gap.Frequency.frequency_rows : PrimeWindows.Gap.Frequency.Inputs →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Flanks.Follows ∧
    PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Extract.After

PrimeWindows.Gap.Frequency.cited_rows : (∀ (H : Finset ℕ),
    H.card = 34 →
      PrimeWindows.Gap.Admissible H →
        ∃ φ D,
          PrimeWindows.Gap.Frequency.Narrow φ ∧
            PrimeWindows.Gap.Frequency.RegularV D ∧ PrimeWindows.Gap.Frequency.Primary φ D) →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Flanks.Follows ∧
    PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Extract.After

PrimeWindows.Gap.Frequency.threshold : (∀ (H : Finset ℕ),
    H.card = 34 →
      PrimeWindows.Gap.Admissible H →
        ∃ φ D,
          PrimeWindows.Gap.Frequency.Narrow φ ∧
            PrimeWindows.Gap.Frequency.RegularV D ∧ PrimeWindows.Gap.Frequency.Advantage φ D) →
  PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Flanks.Follows ∧
    PrimeWindows.Gap.Differences.Rows PrimeWindows.Gap.Extract.After
```

### E16

The margin exceeds 26.01468994 ppm given the first-block estimate, the profile and loss bounds and the signed prime-hit bound. The product comparison now follows in Lean for bounded profiles on distinct tuples on 34 shifts with squarefree products at most x^(1/3) and coprime to the wheel.

```lean
PrimeWindows.Gap.Recompute.original_targets : 26.01456 <
    (PrimeWindows.Gap.Recompute.adjusted PrimeWindows.Gap.Recompute.integralLoss /
          PrimeWindows.Gap.Recompute.value0 PrimeWindows.Gap.Recompute.integralLoss -
        1) *
      10 ^ 6 ∧
  26.05109 <
      (PrimeWindows.Gap.Recompute.adjusted PrimeWindows.Gap.Recompute.integralLoss /
            PrimeWindows.Gap.Recompute.value1 PrimeWindows.Gap.Recompute.integralLoss -
          1) *
        10 ^ 6 ∧
    (PrimeWindows.Gap.Recompute.fullCharge -
          PrimeWindows.Gap.Recompute.adjusted PrimeWindows.Gap.Recompute.integralLoss /
            PrimeWindows.Gap.Recompute.value0 PrimeWindows.Gap.Recompute.integralLoss) /
        (PrimeWindows.Gap.Recompute.fullCharge - 1) <
      0.999968087

PrimeWindows.Gap.Recompute.scores_from_data : 26.01468 < (PrimeWindows.Gap.Recompute.evaluated0 - 1) * 10 ^ 6 ∧
  26.05122 < (PrimeWindows.Gap.Recompute.evaluated1 - 1) * 10 ^ 6 ∧
    2455973e-11 <
      (PrimeWindows.Gap.Recompute.adjusted PrimeWindows.Gap.Recompute.integralLoss -
            PrimeWindows.Gap.Recompute.value1 PrimeWindows.Gap.Recompute.integralLoss) /
          1.013366659 -
        6 * 7 / 10 ^ 14

PrimeWindows.Gap.Recompute.five_integrals : PrimeWindows.Gap.Renewal.cost PrimeWindows.Gap.Renewal.Buchstab.integral
      PrimeWindows.Gap.Knots.Line.v ≤
    140741907e-11 ∧
  PrimeWindows.Gap.Renewal.cost PrimeWindows.Gap.Renewal.Buchstab.integral PrimeWindows.Gap.Knots.Line.u ≤
      111962366e-11 ∧
    PrimeWindows.Gap.Renewal.cost PrimeWindows.Gap.Renewal.Buchstab.integral PrimeWindows.Gap.Renewal.delta ≤
        139660189e-11 ∧
      PrimeWindows.Gap.Renewal.Omitted.finalCost PrimeWindows.Gap.Renewal.Buchstab.integral
            PrimeWindows.Gap.Renewal.Omitted.outer ≤
          6770427053e-11 ∧
        PrimeWindows.Gap.Renewal.Omitted.finalCost PrimeWindows.Gap.Renewal.Buchstab.integral
            PrimeWindows.Gap.Renewal.Omitted.inner ≤
          4002914143e-11

PrimeWindows.Gap.Recompute.refined_targets : 1.00002601468 *
      PrimeWindows.Gap.Recompute.value0 PrimeWindows.Gap.Recompute.integralLoss <
    PrimeWindows.Gap.Recompute.adjusted PrimeWindows.Gap.Recompute.integralLoss ∧
  1.00002605122 * PrimeWindows.Gap.Recompute.value1 PrimeWindows.Gap.Recompute.integralLoss <
      PrimeWindows.Gap.Recompute.adjusted PrimeWindows.Gap.Recompute.integralLoss ∧
    1.013366659 * 2455973e-11 <
      PrimeWindows.Gap.Recompute.adjusted PrimeWindows.Gap.Recompute.integralLoss -
        PrimeWindows.Gap.Recompute.value1 PrimeWindows.Gap.Recompute.integralLoss

@PrimeWindows.Gap.Renewal.Buchstab.profiles : ∀ {m : PrimeWindows.Gap.Knots.Line → ℕ → ℝ},
  PrimeWindows.Gap.Renewal.Buchstab.Profiles m → PrimeWindows.Gap.Renewal.ValidInput m

@PrimeWindows.Gap.Renewal.Buchstab.charge : ∀ {y : ℝ} {ρ v : ℝ → ℝ},
  PrimeWindows.Gap.Renewal.Buchstab.Prefix y v →
    y ≤ 7e-3 → (∀ x ≥ 0, ρ x ≤ 1) → PrimeWindows.Gap.Renewal.Buchstab.missing ρ v y ≤ 0.121

@PrimeWindows.Gap.TrialBounds.cancel_limit : ∀ {H : Finset ℕ} {φ : PrimeWindows.Gap.Localize.Test} {c : ℕ → ℕ}
  {D : (t : ℕ) → PrimeWindows.Gap.Erase.Data H t},
  (∀ (e : ℝ), 0 < e → ∀ᶠ (t : ℕ) in Filter.atTop, PrimeWindows.Gap.TrialBounds.Match (D t) φ c e) →
    ∀ (r : ℝ),
      0 < r →
        ∀ᶠ (t : ℕ) in Filter.atTop,
          |PrimeWindows.Gap.TrialBounds.avg t φ c
                  (PrimeWindows.Gap.TrialBounds.cross (D t) PrimeWindows.Gap.Bare.Price.source)| ≤
              r ∧
            |PrimeWindows.Gap.TrialBounds.avg t φ c
                  (PrimeWindows.Gap.TrialBounds.cross (D t) PrimeWindows.Gap.Schur.fresh)| ≤
              r

@PrimeWindows.Gap.TrialBounds.recover_moments : ∀ {H : Finset ℕ} {x : ℕ} {d : PrimeWindows.Gap.Erase.Data H x}
  {φ : PrimeWindows.Gap.Localize.Test} {c : ℕ → ℕ} {s : PrimeWindows.Gap.Schur.Losses},
  PrimeWindows.Gap.TrialBounds.Match d φ c (PrimeWindows.Gap.TrialBounds.tol / 8) →
    PrimeWindows.Gap.TrialBounds.avg x φ c d.firstBlock ≤
        PrimeWindows.Gap.Recompute.coarse + PrimeWindows.Gap.TrialBounds.tol →
      PrimeWindows.Gap.TrialBounds.Control d s (PrimeWindows.Gap.TrialBounds.tol / 8) →
        PrimeWindows.Gap.TrialBounds.Moments d φ c s

@PrimeWindows.Gap.TrialBounds.three : ∀ {H : Finset ℕ} (φ : PrimeWindows.Gap.Localize.Test) (c : ℕ → ℕ)
  (D : (t : ℕ) → PrimeWindows.Gap.Erase.Data H t),
  PrimeWindows.Gap.TrialBounds.Rows φ c D →
    26.01468994 < (PrimeWindows.Gap.TrialBounds.oldLimit φ c D - 1) * 10 ^ 6 ∧
      26.05122716 < (PrimeWindows.Gap.TrialBounds.revisedLimit φ c D - 1) * 10 ^ 6 ∧
        ∀ (G : ℝ),
          1 < G →
            G ≤ PrimeWindows.Gap.Recompute.fullCharge →
              (G - PrimeWindows.Gap.TrialBounds.oldLimit φ c D) / (G - 1) < 0.99996808629

@PrimeWindows.Gap.RootBasis.discrepancy : ∀ {φ : PrimeWindows.Gap.Localize.Test} {L : ℝ} {x : ℕ},
  0 < x →
    PrimeWindows.Gap.RootBasis.Lip φ L →
      ∀ (M : ℕ),
        0 < M →
          ∀ (a : ℕ),
            |(PrimeWindows.Gap.RootBasis.sample (Finset.Ioc x (2 * x)) (PrimeWindows.Gap.RootBasis.wt φ x) M a fun x =>
                    1) -
                  1 / ↑M| ≤
              2 * L / ↑x

@PrimeWindows.Gap.RootBasis.elementary_eu : ∀ {x : ℕ},
  1 < x → ∏ p ∈ x.primesLE, PrimeWindows.Gap.RootBasis.eu p ≤ 4 + 16 * Real.log ↑x

@PrimeWindows.Gap.RootBasis.disputes : ∀ {H R : Finset ℕ},
  H.card = 34 →
    ∀ {x : ℕ},
      0 < PrimeWindows.Gap.Localize.cutoff x →
        PrimeWindows.Gap.Localize.cutoff x ≤ x →
          1 ≤ Real.log ↑x →
            ∀ {F : ℕ → ℕ → PrimeWindows.Gap.RootBasis.Site H},
              PrimeWindows.Gap.RootBasis.Visible
                  (PrimeWindows.Gap.RootBasis.rough (PrimeWindows.Gap.Localize.cutoff x) x) R F →
                ∑ i ∈ R,
                    ∑ j ∈ R,
                      PrimeWindows.Gap.RootBasis.diffMass
                        (PrimeWindows.Gap.RootBasis.rough (PrimeWindows.Gap.Localize.cutoff x) x) F i j ≤
                  (20 * PrimeWindows.Gap.Erase.scale x) ^ 34 *
                    PrimeWindows.Gap.RootBasis.err (PrimeWindows.Gap.Localize.cutoff x)

@PrimeWindows.Gap.RootBasis.total_cost : ∀ {H R : Finset ℕ} {x : ℕ},
  H.card = 34 →
    PrimeWindows.Gap.Localize.cutoff x ≤ x →
      1 ≤ Real.log ↑x →
        ∀ {F : ℕ → ℕ → PrimeWindows.Gap.RootBasis.Site H},
          PrimeWindows.Gap.RootBasis.Visible (PrimeWindows.Gap.RootBasis.rough (PrimeWindows.Gap.Localize.cutoff x) x) R
              F →
            (∀ i ∈ R,
                ↑(PrimeWindows.Gap.RootBasis.num
                      (PrimeWindows.Gap.RootBasis.occupied
                        (PrimeWindows.Gap.RootBasis.rough (PrimeWindows.Gap.Localize.cutoff x) x) (F i))) ≤
                  PrimeWindows.Gap.RootBasis.ceiling x) →
              ∑ i ∈ R,
                  PrimeWindows.Gap.RootBasis.cost
                    (PrimeWindows.Gap.RootBasis.rough (PrimeWindows.Gap.Localize.cutoff x) x) (F i) ≤
                PrimeWindows.Gap.RootBasis.ceiling x * (20 * PrimeWindows.Gap.Erase.scale x) ^ 272

@PrimeWindows.Gap.RootBasis.finite : ∀ {H : Finset ℕ} {x : ℕ} {φ : PrimeWindows.Gap.Localize.Test} {L K : ℝ}
  {d : PrimeWindows.Gap.Erase.Data H x},
  PrimeWindows.Gap.RootBasis.Late x →
    PrimeWindows.Gap.RootBasis.Lip φ L →
      ∀ (c : ℕ → ℕ),
        (∀ i ∈ H, i ≤ PrimeWindows.Gap.Localize.cutoff x) →
          H.card = 34 →
            PrimeWindows.Gap.RootBasis.Legal d.roots →
              PrimeWindows.Gap.RootBasis.Bounded d K →
                PrimeWindows.Gap.TrialBounds.Match d φ c (PrimeWindows.Gap.RootBasis.priceError x L K)

PrimeWindows.Gap.RootBasis.error_zero : ∀ (L K : ℝ),
  Filter.Tendsto (fun x => PrimeWindows.Gap.RootBasis.priceError x L K) Filter.atTop (nhds 0)

@PrimeWindows.Gap.RootBasis.automatic : ∀ {H : Finset ℕ} (φ : PrimeWindows.Gap.Localize.Test) (c : ℕ → ℕ)
  {D : (x : ℕ) → PrimeWindows.Gap.Erase.Data H x},
  PrimeWindows.Gap.RootBasis.Valid D →
    ∀ (e : ℝ), 0 < e → ∀ᶠ (x : ℕ) in Filter.atTop, PrimeWindows.Gap.TrialBounds.Match (D x) φ c e

@PrimeWindows.Gap.TrialBounds.reduced_three : ∀ {H : Finset ℕ} (φ : PrimeWindows.Gap.Localize.Test) (c : ℕ → ℕ)
  (D : (t : ℕ) → PrimeWindows.Gap.Erase.Data H t),
  PrimeWindows.Gap.TrialBounds.Analytic φ c D →
    26.01468994 < (PrimeWindows.Gap.TrialBounds.oldLimit φ c D - 1) * 10 ^ 6 ∧
      26.05122716 < (PrimeWindows.Gap.TrialBounds.revisedLimit φ c D - 1) * 10 ^ 6 ∧
        ∀ (G : ℝ),
          1 < G →
            G ≤ PrimeWindows.Gap.Recompute.fullCharge →
              (G - PrimeWindows.Gap.TrialBounds.oldLimit φ c D) / (G - 1) < 0.99996808629
```

### E17

The revised margin exceeds 26.05122716 ppm under E16’s other inputs. Both mixed terms vanish by the new product proof.

```lean
PrimeWindows.Gap.Recompute.original_targets : 26.01456 <
    (PrimeWindows.Gap.Recompute.adjusted PrimeWindows.Gap.Recompute.integralLoss /
          PrimeWindows.Gap.Recompute.value0 PrimeWindows.Gap.Recompute.integralLoss -
        1) *
      10 ^ 6 ∧
  26.05109 <
      (PrimeWindows.Gap.Recompute.adjusted PrimeWindows.Gap.Recompute.integralLoss /
            PrimeWindows.Gap.Recompute.value1 PrimeWindows.Gap.Recompute.integralLoss -
          1) *
        10 ^ 6 ∧
    (PrimeWindows.Gap.Recompute.fullCharge -
          PrimeWindows.Gap.Recompute.adjusted PrimeWindows.Gap.Recompute.integralLoss /
            PrimeWindows.Gap.Recompute.value0 PrimeWindows.Gap.Recompute.integralLoss) /
        (PrimeWindows.Gap.Recompute.fullCharge - 1) <
      0.999968087

PrimeWindows.Gap.Recompute.scores_from_data : 26.01468 < (PrimeWindows.Gap.Recompute.evaluated0 - 1) * 10 ^ 6 ∧
  26.05122 < (PrimeWindows.Gap.Recompute.evaluated1 - 1) * 10 ^ 6 ∧
    2455973e-11 <
      (PrimeWindows.Gap.Recompute.adjusted PrimeWindows.Gap.Recompute.integralLoss -
            PrimeWindows.Gap.Recompute.value1 PrimeWindows.Gap.Recompute.integralLoss) /
          1.013366659 -
        6 * 7 / 10 ^ 14

PrimeWindows.Gap.Recompute.five_integrals : PrimeWindows.Gap.Renewal.cost PrimeWindows.Gap.Renewal.Buchstab.integral
      PrimeWindows.Gap.Knots.Line.v ≤
    140741907e-11 ∧
  PrimeWindows.Gap.Renewal.cost PrimeWindows.Gap.Renewal.Buchstab.integral PrimeWindows.Gap.Knots.Line.u ≤
      111962366e-11 ∧
    PrimeWindows.Gap.Renewal.cost PrimeWindows.Gap.Renewal.Buchstab.integral PrimeWindows.Gap.Renewal.delta ≤
        139660189e-11 ∧
      PrimeWindows.Gap.Renewal.Omitted.finalCost PrimeWindows.Gap.Renewal.Buchstab.integral
            PrimeWindows.Gap.Renewal.Omitted.outer ≤
          6770427053e-11 ∧
        PrimeWindows.Gap.Renewal.Omitted.finalCost PrimeWindows.Gap.Renewal.Buchstab.integral
            PrimeWindows.Gap.Renewal.Omitted.inner ≤
          4002914143e-11

PrimeWindows.Gap.Recompute.refined_targets : 1.00002601468 *
      PrimeWindows.Gap.Recompute.value0 PrimeWindows.Gap.Recompute.integralLoss <
    PrimeWindows.Gap.Recompute.adjusted PrimeWindows.Gap.Recompute.integralLoss ∧
  1.00002605122 * PrimeWindows.Gap.Recompute.value1 PrimeWindows.Gap.Recompute.integralLoss <
      PrimeWindows.Gap.Recompute.adjusted PrimeWindows.Gap.Recompute.integralLoss ∧
    1.013366659 * 2455973e-11 <
      PrimeWindows.Gap.Recompute.adjusted PrimeWindows.Gap.Recompute.integralLoss -
        PrimeWindows.Gap.Recompute.value1 PrimeWindows.Gap.Recompute.integralLoss

@PrimeWindows.Gap.Renewal.Buchstab.profiles : ∀ {m : PrimeWindows.Gap.Knots.Line → ℕ → ℝ},
  PrimeWindows.Gap.Renewal.Buchstab.Profiles m → PrimeWindows.Gap.Renewal.ValidInput m

@PrimeWindows.Gap.Renewal.Buchstab.charge : ∀ {y : ℝ} {ρ v : ℝ → ℝ},
  PrimeWindows.Gap.Renewal.Buchstab.Prefix y v →
    y ≤ 7e-3 → (∀ x ≥ 0, ρ x ≤ 1) → PrimeWindows.Gap.Renewal.Buchstab.missing ρ v y ≤ 0.121

@PrimeWindows.Gap.TrialBounds.cancel_limit : ∀ {H : Finset ℕ} {φ : PrimeWindows.Gap.Localize.Test} {c : ℕ → ℕ}
  {D : (t : ℕ) → PrimeWindows.Gap.Erase.Data H t},
  (∀ (e : ℝ), 0 < e → ∀ᶠ (t : ℕ) in Filter.atTop, PrimeWindows.Gap.TrialBounds.Match (D t) φ c e) →
    ∀ (r : ℝ),
      0 < r →
        ∀ᶠ (t : ℕ) in Filter.atTop,
          |PrimeWindows.Gap.TrialBounds.avg t φ c
                  (PrimeWindows.Gap.TrialBounds.cross (D t) PrimeWindows.Gap.Bare.Price.source)| ≤
              r ∧
            |PrimeWindows.Gap.TrialBounds.avg t φ c
                  (PrimeWindows.Gap.TrialBounds.cross (D t) PrimeWindows.Gap.Schur.fresh)| ≤
              r

@PrimeWindows.Gap.TrialBounds.recover_moments : ∀ {H : Finset ℕ} {x : ℕ} {d : PrimeWindows.Gap.Erase.Data H x}
  {φ : PrimeWindows.Gap.Localize.Test} {c : ℕ → ℕ} {s : PrimeWindows.Gap.Schur.Losses},
  PrimeWindows.Gap.TrialBounds.Match d φ c (PrimeWindows.Gap.TrialBounds.tol / 8) →
    PrimeWindows.Gap.TrialBounds.avg x φ c d.firstBlock ≤
        PrimeWindows.Gap.Recompute.coarse + PrimeWindows.Gap.TrialBounds.tol →
      PrimeWindows.Gap.TrialBounds.Control d s (PrimeWindows.Gap.TrialBounds.tol / 8) →
        PrimeWindows.Gap.TrialBounds.Moments d φ c s

@PrimeWindows.Gap.TrialBounds.three : ∀ {H : Finset ℕ} (φ : PrimeWindows.Gap.Localize.Test) (c : ℕ → ℕ)
  (D : (t : ℕ) → PrimeWindows.Gap.Erase.Data H t),
  PrimeWindows.Gap.TrialBounds.Rows φ c D →
    26.01468994 < (PrimeWindows.Gap.TrialBounds.oldLimit φ c D - 1) * 10 ^ 6 ∧
      26.05122716 < (PrimeWindows.Gap.TrialBounds.revisedLimit φ c D - 1) * 10 ^ 6 ∧
        ∀ (G : ℝ),
          1 < G →
            G ≤ PrimeWindows.Gap.Recompute.fullCharge →
              (G - PrimeWindows.Gap.TrialBounds.oldLimit φ c D) / (G - 1) < 0.99996808629

@PrimeWindows.Gap.RootBasis.discrepancy : ∀ {φ : PrimeWindows.Gap.Localize.Test} {L : ℝ} {x : ℕ},
  0 < x →
    PrimeWindows.Gap.RootBasis.Lip φ L →
      ∀ (M : ℕ),
        0 < M →
          ∀ (a : ℕ),
            |(PrimeWindows.Gap.RootBasis.sample (Finset.Ioc x (2 * x)) (PrimeWindows.Gap.RootBasis.wt φ x) M a fun x =>
                    1) -
                  1 / ↑M| ≤
              2 * L / ↑x

@PrimeWindows.Gap.RootBasis.elementary_eu : ∀ {x : ℕ},
  1 < x → ∏ p ∈ x.primesLE, PrimeWindows.Gap.RootBasis.eu p ≤ 4 + 16 * Real.log ↑x

@PrimeWindows.Gap.RootBasis.disputes : ∀ {H R : Finset ℕ},
  H.card = 34 →
    ∀ {x : ℕ},
      0 < PrimeWindows.Gap.Localize.cutoff x →
        PrimeWindows.Gap.Localize.cutoff x ≤ x →
          1 ≤ Real.log ↑x →
            ∀ {F : ℕ → ℕ → PrimeWindows.Gap.RootBasis.Site H},
              PrimeWindows.Gap.RootBasis.Visible
                  (PrimeWindows.Gap.RootBasis.rough (PrimeWindows.Gap.Localize.cutoff x) x) R F →
                ∑ i ∈ R,
                    ∑ j ∈ R,
                      PrimeWindows.Gap.RootBasis.diffMass
                        (PrimeWindows.Gap.RootBasis.rough (PrimeWindows.Gap.Localize.cutoff x) x) F i j ≤
                  (20 * PrimeWindows.Gap.Erase.scale x) ^ 34 *
                    PrimeWindows.Gap.RootBasis.err (PrimeWindows.Gap.Localize.cutoff x)

@PrimeWindows.Gap.RootBasis.total_cost : ∀ {H R : Finset ℕ} {x : ℕ},
  H.card = 34 →
    PrimeWindows.Gap.Localize.cutoff x ≤ x →
      1 ≤ Real.log ↑x →
        ∀ {F : ℕ → ℕ → PrimeWindows.Gap.RootBasis.Site H},
          PrimeWindows.Gap.RootBasis.Visible (PrimeWindows.Gap.RootBasis.rough (PrimeWindows.Gap.Localize.cutoff x) x) R
              F →
            (∀ i ∈ R,
                ↑(PrimeWindows.Gap.RootBasis.num
                      (PrimeWindows.Gap.RootBasis.occupied
                        (PrimeWindows.Gap.RootBasis.rough (PrimeWindows.Gap.Localize.cutoff x) x) (F i))) ≤
                  PrimeWindows.Gap.RootBasis.ceiling x) →
              ∑ i ∈ R,
                  PrimeWindows.Gap.RootBasis.cost
                    (PrimeWindows.Gap.RootBasis.rough (PrimeWindows.Gap.Localize.cutoff x) x) (F i) ≤
                PrimeWindows.Gap.RootBasis.ceiling x * (20 * PrimeWindows.Gap.Erase.scale x) ^ 272

@PrimeWindows.Gap.RootBasis.finite : ∀ {H : Finset ℕ} {x : ℕ} {φ : PrimeWindows.Gap.Localize.Test} {L K : ℝ}
  {d : PrimeWindows.Gap.Erase.Data H x},
  PrimeWindows.Gap.RootBasis.Late x →
    PrimeWindows.Gap.RootBasis.Lip φ L →
      ∀ (c : ℕ → ℕ),
        (∀ i ∈ H, i ≤ PrimeWindows.Gap.Localize.cutoff x) →
          H.card = 34 →
            PrimeWindows.Gap.RootBasis.Legal d.roots →
              PrimeWindows.Gap.RootBasis.Bounded d K →
                PrimeWindows.Gap.TrialBounds.Match d φ c (PrimeWindows.Gap.RootBasis.priceError x L K)

PrimeWindows.Gap.RootBasis.error_zero : ∀ (L K : ℝ),
  Filter.Tendsto (fun x => PrimeWindows.Gap.RootBasis.priceError x L K) Filter.atTop (nhds 0)

@PrimeWindows.Gap.RootBasis.automatic : ∀ {H : Finset ℕ} (φ : PrimeWindows.Gap.Localize.Test) (c : ℕ → ℕ)
  {D : (x : ℕ) → PrimeWindows.Gap.Erase.Data H x},
  PrimeWindows.Gap.RootBasis.Valid D →
    ∀ (e : ℝ), 0 < e → ∀ᶠ (x : ℕ) in Filter.atTop, PrimeWindows.Gap.TrialBounds.Match (D x) φ c e

@PrimeWindows.Gap.TrialBounds.reduced_three : ∀ {H : Finset ℕ} (φ : PrimeWindows.Gap.Localize.Test) (c : ℕ → ℕ)
  (D : (t : ℕ) → PrimeWindows.Gap.Erase.Data H t),
  PrimeWindows.Gap.TrialBounds.Analytic φ c D →
    26.01468994 < (PrimeWindows.Gap.TrialBounds.oldLimit φ c D - 1) * 10 ^ 6 ∧
      26.05122716 < (PrimeWindows.Gap.TrialBounds.revisedLimit φ c D - 1) * 10 ^ 6 ∧
        ∀ (G : ℝ),
          1 < G →
            G ≤ PrimeWindows.Gap.Recompute.fullCharge →
              (G - PrimeWindows.Gap.TrialBounds.oldLimit φ c D) / (G - 1) < 0.99996808629
```

### E18

E16 and the insertion bound on the score before losses give a loss fraction below 0.99996808629.

```lean
PrimeWindows.Gap.Recompute.original_targets : 26.01456 <
    (PrimeWindows.Gap.Recompute.adjusted PrimeWindows.Gap.Recompute.integralLoss /
          PrimeWindows.Gap.Recompute.value0 PrimeWindows.Gap.Recompute.integralLoss -
        1) *
      10 ^ 6 ∧
  26.05109 <
      (PrimeWindows.Gap.Recompute.adjusted PrimeWindows.Gap.Recompute.integralLoss /
            PrimeWindows.Gap.Recompute.value1 PrimeWindows.Gap.Recompute.integralLoss -
          1) *
        10 ^ 6 ∧
    (PrimeWindows.Gap.Recompute.fullCharge -
          PrimeWindows.Gap.Recompute.adjusted PrimeWindows.Gap.Recompute.integralLoss /
            PrimeWindows.Gap.Recompute.value0 PrimeWindows.Gap.Recompute.integralLoss) /
        (PrimeWindows.Gap.Recompute.fullCharge - 1) <
      0.999968087

PrimeWindows.Gap.Recompute.saved : (PrimeWindows.Gap.Recompute.fullCharge - PrimeWindows.Gap.Recompute.evaluated0) /
    (PrimeWindows.Gap.Recompute.fullCharge - 1) <
  0.9999680863

PrimeWindows.Gap.Recompute.five_integrals : PrimeWindows.Gap.Renewal.cost PrimeWindows.Gap.Renewal.Buchstab.integral
      PrimeWindows.Gap.Knots.Line.v ≤
    140741907e-11 ∧
  PrimeWindows.Gap.Renewal.cost PrimeWindows.Gap.Renewal.Buchstab.integral PrimeWindows.Gap.Knots.Line.u ≤
      111962366e-11 ∧
    PrimeWindows.Gap.Renewal.cost PrimeWindows.Gap.Renewal.Buchstab.integral PrimeWindows.Gap.Renewal.delta ≤
        139660189e-11 ∧
      PrimeWindows.Gap.Renewal.Omitted.finalCost PrimeWindows.Gap.Renewal.Buchstab.integral
            PrimeWindows.Gap.Renewal.Omitted.outer ≤
          6770427053e-11 ∧
        PrimeWindows.Gap.Renewal.Omitted.finalCost PrimeWindows.Gap.Renewal.Buchstab.integral
            PrimeWindows.Gap.Renewal.Omitted.inner ≤
          4002914143e-11

PrimeWindows.Gap.Recompute.refined_targets : 1.00002601468 *
      PrimeWindows.Gap.Recompute.value0 PrimeWindows.Gap.Recompute.integralLoss <
    PrimeWindows.Gap.Recompute.adjusted PrimeWindows.Gap.Recompute.integralLoss ∧
  1.00002605122 * PrimeWindows.Gap.Recompute.value1 PrimeWindows.Gap.Recompute.integralLoss <
      PrimeWindows.Gap.Recompute.adjusted PrimeWindows.Gap.Recompute.integralLoss ∧
    1.013366659 * 2455973e-11 <
      PrimeWindows.Gap.Recompute.adjusted PrimeWindows.Gap.Recompute.integralLoss -
        PrimeWindows.Gap.Recompute.value1 PrimeWindows.Gap.Recompute.integralLoss

@PrimeWindows.Gap.Renewal.Buchstab.profiles : ∀ {m : PrimeWindows.Gap.Knots.Line → ℕ → ℝ},
  PrimeWindows.Gap.Renewal.Buchstab.Profiles m → PrimeWindows.Gap.Renewal.ValidInput m

@PrimeWindows.Gap.Renewal.Buchstab.charge : ∀ {y : ℝ} {ρ v : ℝ → ℝ},
  PrimeWindows.Gap.Renewal.Buchstab.Prefix y v →
    y ≤ 7e-3 → (∀ x ≥ 0, ρ x ≤ 1) → PrimeWindows.Gap.Renewal.Buchstab.missing ρ v y ≤ 0.121

@PrimeWindows.Gap.TrialBounds.cancel_limit : ∀ {H : Finset ℕ} {φ : PrimeWindows.Gap.Localize.Test} {c : ℕ → ℕ}
  {D : (t : ℕ) → PrimeWindows.Gap.Erase.Data H t},
  (∀ (e : ℝ), 0 < e → ∀ᶠ (t : ℕ) in Filter.atTop, PrimeWindows.Gap.TrialBounds.Match (D t) φ c e) →
    ∀ (r : ℝ),
      0 < r →
        ∀ᶠ (t : ℕ) in Filter.atTop,
          |PrimeWindows.Gap.TrialBounds.avg t φ c
                  (PrimeWindows.Gap.TrialBounds.cross (D t) PrimeWindows.Gap.Bare.Price.source)| ≤
              r ∧
            |PrimeWindows.Gap.TrialBounds.avg t φ c
                  (PrimeWindows.Gap.TrialBounds.cross (D t) PrimeWindows.Gap.Schur.fresh)| ≤
              r

@PrimeWindows.Gap.TrialBounds.recover_moments : ∀ {H : Finset ℕ} {x : ℕ} {d : PrimeWindows.Gap.Erase.Data H x}
  {φ : PrimeWindows.Gap.Localize.Test} {c : ℕ → ℕ} {s : PrimeWindows.Gap.Schur.Losses},
  PrimeWindows.Gap.TrialBounds.Match d φ c (PrimeWindows.Gap.TrialBounds.tol / 8) →
    PrimeWindows.Gap.TrialBounds.avg x φ c d.firstBlock ≤
        PrimeWindows.Gap.Recompute.coarse + PrimeWindows.Gap.TrialBounds.tol →
      PrimeWindows.Gap.TrialBounds.Control d s (PrimeWindows.Gap.TrialBounds.tol / 8) →
        PrimeWindows.Gap.TrialBounds.Moments d φ c s

@PrimeWindows.Gap.TrialBounds.three : ∀ {H : Finset ℕ} (φ : PrimeWindows.Gap.Localize.Test) (c : ℕ → ℕ)
  (D : (t : ℕ) → PrimeWindows.Gap.Erase.Data H t),
  PrimeWindows.Gap.TrialBounds.Rows φ c D →
    26.01468994 < (PrimeWindows.Gap.TrialBounds.oldLimit φ c D - 1) * 10 ^ 6 ∧
      26.05122716 < (PrimeWindows.Gap.TrialBounds.revisedLimit φ c D - 1) * 10 ^ 6 ∧
        ∀ (G : ℝ),
          1 < G →
            G ≤ PrimeWindows.Gap.Recompute.fullCharge →
              (G - PrimeWindows.Gap.TrialBounds.oldLimit φ c D) / (G - 1) < 0.99996808629

@PrimeWindows.Gap.RootBasis.discrepancy : ∀ {φ : PrimeWindows.Gap.Localize.Test} {L : ℝ} {x : ℕ},
  0 < x →
    PrimeWindows.Gap.RootBasis.Lip φ L →
      ∀ (M : ℕ),
        0 < M →
          ∀ (a : ℕ),
            |(PrimeWindows.Gap.RootBasis.sample (Finset.Ioc x (2 * x)) (PrimeWindows.Gap.RootBasis.wt φ x) M a fun x =>
                    1) -
                  1 / ↑M| ≤
              2 * L / ↑x

@PrimeWindows.Gap.RootBasis.elementary_eu : ∀ {x : ℕ},
  1 < x → ∏ p ∈ x.primesLE, PrimeWindows.Gap.RootBasis.eu p ≤ 4 + 16 * Real.log ↑x

@PrimeWindows.Gap.RootBasis.disputes : ∀ {H R : Finset ℕ},
  H.card = 34 →
    ∀ {x : ℕ},
      0 < PrimeWindows.Gap.Localize.cutoff x →
        PrimeWindows.Gap.Localize.cutoff x ≤ x →
          1 ≤ Real.log ↑x →
            ∀ {F : ℕ → ℕ → PrimeWindows.Gap.RootBasis.Site H},
              PrimeWindows.Gap.RootBasis.Visible
                  (PrimeWindows.Gap.RootBasis.rough (PrimeWindows.Gap.Localize.cutoff x) x) R F →
                ∑ i ∈ R,
                    ∑ j ∈ R,
                      PrimeWindows.Gap.RootBasis.diffMass
                        (PrimeWindows.Gap.RootBasis.rough (PrimeWindows.Gap.Localize.cutoff x) x) F i j ≤
                  (20 * PrimeWindows.Gap.Erase.scale x) ^ 34 *
                    PrimeWindows.Gap.RootBasis.err (PrimeWindows.Gap.Localize.cutoff x)

@PrimeWindows.Gap.RootBasis.total_cost : ∀ {H R : Finset ℕ} {x : ℕ},
  H.card = 34 →
    PrimeWindows.Gap.Localize.cutoff x ≤ x →
      1 ≤ Real.log ↑x →
        ∀ {F : ℕ → ℕ → PrimeWindows.Gap.RootBasis.Site H},
          PrimeWindows.Gap.RootBasis.Visible (PrimeWindows.Gap.RootBasis.rough (PrimeWindows.Gap.Localize.cutoff x) x) R
              F →
            (∀ i ∈ R,
                ↑(PrimeWindows.Gap.RootBasis.num
                      (PrimeWindows.Gap.RootBasis.occupied
                        (PrimeWindows.Gap.RootBasis.rough (PrimeWindows.Gap.Localize.cutoff x) x) (F i))) ≤
                  PrimeWindows.Gap.RootBasis.ceiling x) →
              ∑ i ∈ R,
                  PrimeWindows.Gap.RootBasis.cost
                    (PrimeWindows.Gap.RootBasis.rough (PrimeWindows.Gap.Localize.cutoff x) x) (F i) ≤
                PrimeWindows.Gap.RootBasis.ceiling x * (20 * PrimeWindows.Gap.Erase.scale x) ^ 272

@PrimeWindows.Gap.RootBasis.finite : ∀ {H : Finset ℕ} {x : ℕ} {φ : PrimeWindows.Gap.Localize.Test} {L K : ℝ}
  {d : PrimeWindows.Gap.Erase.Data H x},
  PrimeWindows.Gap.RootBasis.Late x →
    PrimeWindows.Gap.RootBasis.Lip φ L →
      ∀ (c : ℕ → ℕ),
        (∀ i ∈ H, i ≤ PrimeWindows.Gap.Localize.cutoff x) →
          H.card = 34 →
            PrimeWindows.Gap.RootBasis.Legal d.roots →
              PrimeWindows.Gap.RootBasis.Bounded d K →
                PrimeWindows.Gap.TrialBounds.Match d φ c (PrimeWindows.Gap.RootBasis.priceError x L K)

PrimeWindows.Gap.RootBasis.error_zero : ∀ (L K : ℝ),
  Filter.Tendsto (fun x => PrimeWindows.Gap.RootBasis.priceError x L K) Filter.atTop (nhds 0)

@PrimeWindows.Gap.RootBasis.automatic : ∀ {H : Finset ℕ} (φ : PrimeWindows.Gap.Localize.Test) (c : ℕ → ℕ)
  {D : (x : ℕ) → PrimeWindows.Gap.Erase.Data H x},
  PrimeWindows.Gap.RootBasis.Valid D →
    ∀ (e : ℝ), 0 < e → ∀ᶠ (x : ℕ) in Filter.atTop, PrimeWindows.Gap.TrialBounds.Match (D x) φ c e

@PrimeWindows.Gap.TrialBounds.reduced_three : ∀ {H : Finset ℕ} (φ : PrimeWindows.Gap.Localize.Test) (c : ℕ → ℕ)
  (D : (t : ℕ) → PrimeWindows.Gap.Erase.Data H t),
  PrimeWindows.Gap.TrialBounds.Analytic φ c D →
    26.01468994 < (PrimeWindows.Gap.TrialBounds.oldLimit φ c D - 1) * 10 ^ 6 ∧
      26.05122716 < (PrimeWindows.Gap.TrialBounds.revisedLimit φ c D - 1) * 10 ^ 6 ∧
        ∀ (G : ℝ),
          1 < G →
            G ≤ PrimeWindows.Gap.Recompute.fullCharge →
              (G - PrimeWindows.Gap.TrialBounds.oldLimit φ c D) / (G - 1) < 0.99996808629
```

### E22

The direct E21 inputs and the exclusion bound at 3/4 give 0.353038660935258. The stronger E21 inputs give 0.353433399618458 with the same exclusion.

```lean
Calculator.SharpRows.retained : PrimeWindows.Benchmark.LargePool 1.288268806639959 →
  PrimeWindows.Benchmark.StripPrice 3 4 PrimeWindows.Benchmark.SieveDigits.K →
    PrimeWindows.Benchmark.SmallPool 0.35310448789840

Calculator.ChenCharge.supply : PrimeWindows.Benchmark.LargePool 1.288370991895976 →
  PrimeWindows.Benchmark.StripPrice 3 4 PrimeWindows.Benchmark.SieveDigits.K →
    PrimeWindows.Benchmark.StripPrice 3372 5000 PrimeWindows.Benchmark.SieveDigits.K →
      PrimeWindows.Benchmark.SmallPool 0.35320667315441 ∧ PrimeWindows.Benchmark.Supply 3372 5000 782185011164e-14

@Calculator.ChenCharge.stronger : ∀ {g : ℝ},
  Calculator.ChenCharge.Inputs g →
    PrimeWindows.Benchmark.StripPrice 3 4 (min g PrimeWindows.Benchmark.SieveDigits.K) →
      PrimeWindows.Benchmark.StripPrice 3372 5000 (min g PrimeWindows.Benchmark.SieveDigits.K) →
        PrimeWindows.Benchmark.SmallPool 0.35321752293967 ∧ PrimeWindows.Benchmark.Supply 3372 5000 783269989690e-14

@Calculator.ChenCharge.route : ∀ {g : ℝ},
  Calculator.ChenCharge.Rows →
    Calculator.SharpRows.Ordinary →
      0 ≤ g →
        PrimeWindows.Benchmark.Overlap.After Calculator.ChenCharge.extra (Calculator.ChenCharge.scaled g) →
          PrimeWindows.Triple.Price PrimeWindows.Triple.r12 PrimeWindows.Benchmark.SieveDigits.K
              (PrimeWindows.Regions.UnionPrice.deduction 420 1680 1680) →
            PrimeWindows.Triple.Price PrimeWindows.Triple.r13 PrimeWindows.Benchmark.SieveDigits.K
                (PrimeWindows.Regions.UnionPrice.deduction 700 1440 1440) →
              PrimeWindows.Triple.Price PrimeWindows.Triple.r14 PrimeWindows.Benchmark.SieveDigits.K
                  (PrimeWindows.Regions.UnionPrice.deduction 1440 1680 0) →
                (g ≤ Calculator.ChenCharge.crossing PrimeWindows.Benchmark.SieveDigits.K Calculator.ChenCharge.denseJ →
                    PrimeWindows.Triple.Cost g 0) →
                  PrimeWindows.Benchmark.StripPrice 3 4 (min g PrimeWindows.Benchmark.SieveDigits.K) →
                    PrimeWindows.Benchmark.StripPrice 3372 5000 (min g PrimeWindows.Benchmark.SieveDigits.K) →
                      PrimeWindows.Benchmark.LargePool 1.288370991895976 ∧
                        PrimeWindows.Benchmark.SmallPool 0.35321752293967 ∧
                          PrimeWindows.Benchmark.Supply 3372 5000 783269989690e-14

Calculator.ChenCharge.limits : 2619746520455e-14 < Calculator.ChenCharge.due ∧
  Calculator.ChenCharge.due < 2619746520456e-14 ∧
    1610478222415e-14 < Calculator.ChenCharge.due - Calculator.ChenCharge.denseJ ∧
      Calculator.ChenCharge.due - Calculator.ChenCharge.denseJ < 1610478222416e-14 ∧
        949263377945e-14 < Calculator.ChenCharge.due - Calculator.LiveValues.liveC ∧
          Calculator.ChenCharge.due - Calculator.LiveValues.liveC < 949263377946e-14

Calculator.ChenCharge.required : ∀ (c j : ℝ),
  1.2881656798 ≤ Calculator.LiveValues.livePool PrimeWindows.Benchmark.SieveDigits.K c j ↔
    Calculator.ChenCharge.due ≤ c + j

@Calculator.ChenCharge.bill_of_parts : ∀ {c j : ℝ},
  PrimeWindows.Benchmark.Overlap.After Calculator.ChenCharge.extra c →
    PrimeWindows.Triple.Cost PrimeWindows.Benchmark.SieveDigits.K j → Calculator.ChenCharge.enough (c + j)

@Calculator.ChenCharge.accept : ∀ {z : ℝ},
  Calculator.ChenCharge.Rows →
    Calculator.SharpRows.Ordinary →
      Calculator.ChenCharge.enough z →
        PrimeWindows.Benchmark.LargePool (Calculator.LiveValues.livePool PrimeWindows.Benchmark.SieveDigits.K z 0)

@Calculator.ChenCharge.restore : ∀ {z : ℝ},
  Calculator.ChenCharge.Rows →
    Calculator.SharpRows.Ordinary →
      Calculator.ChenCharge.enough z →
        Calculator.ChenCharge.due ≤ z →
          PrimeWindows.Benchmark.StripPrice 3 4 PrimeWindows.Benchmark.SieveDigits.K →
            PrimeWindows.Benchmark.StripPrice 3372 5000 PrimeWindows.Benchmark.SieveDigits.K →
              Calculator.ChenCharge.originals

Calculator.ChenCharge.recovery : Calculator.ChenCharge.Rows →
  Calculator.SharpRows.Ordinary →
    Calculator.ChenCharge.high Calculator.ChenCharge.extra 0.22986421777584 →
      PrimeWindows.Triple.Cost PrimeWindows.Benchmark.SieveDigits.K Calculator.ChenCharge.denseJ →
        PrimeWindows.Benchmark.StripPrice 3 4 PrimeWindows.Benchmark.SieveDigits.K →
          PrimeWindows.Benchmark.StripPrice 3372 5000 PrimeWindows.Benchmark.SieveDigits.K →
            Calculator.ChenCharge.originals

Calculator.ChenCharge.li_strips : PrimeWindows.Benchmark.LargePool 1.288401377014254 →
  PrimeWindows.Benchmark.StripPrice 3 4 PrimeWindows.Benchmark.SieveDigits.K →
    PrimeWindows.Benchmark.StripPrice 3372 5000 PrimeWindows.Benchmark.SieveDigits.K →
      PrimeWindows.Benchmark.SmallPool 0.353237058272697 ∧ PrimeWindows.Benchmark.Supply 3372 5000 785223522992e-14

Calculator.ChenCharge.shared : Calculator.ChenCharge.Rows →
  Calculator.SharpRows.Ordinary →
    PrimeWindows.Benchmark.Overlap.After Calculator.ChenCharge.extra
        (Calculator.ChenCharge.scaled Calculator.TwinCharge.li) →
      PrimeWindows.Triple.Cost PrimeWindows.Benchmark.SieveDigits.K Calculator.ChenCharge.denseJ →
        PrimeWindows.Benchmark.StripPrice 3 4 PrimeWindows.Benchmark.SieveDigits.K →
          PrimeWindows.Benchmark.StripPrice 3372 5000 PrimeWindows.Benchmark.SieveDigits.K →
            PrimeWindows.Benchmark.LargePool 1.288401377014254 ∧
              PrimeWindows.Benchmark.SmallPool 0.353237058272697 ∧
                PrimeWindows.Benchmark.Supply 3372 5000 785223522992e-14

Calculator.SharedWindow.rates : Calculator.SharedWindow.WindowInputs →
  PrimeWindows.Benchmark.CountLimit Calculator.SharedWindow.upperRate ∧
    PrimeWindows.Benchmark.SmallPool Calculator.SharedWindow.keptRate

Calculator.SharedWindow.room : Calculator.LateWindow.room 9 Calculator.SharedWindow.upperRate
      Calculator.SharedWindow.keptRate =
    -6665115038622e-15 ∧
  Calculator.LateWindow.room 10 Calculator.SharedWindow.upperRate Calculator.SharedWindow.keptRate = 0.346571943234075

Calculator.SharedWindow.joint : ∀ (u v r : ℝ),
  r < Calculator.LateWindow.room 9 (Calculator.SharedWindow.upperRate - u) (Calculator.SharedWindow.keptRate + v) ↔
    6665115038622e-15 + r < u + 9 * v

Calculator.SharedWindow.ticks : ∀ (i : ℕ),
  0 < Calculator.LateWindow.room 9 (Calculator.SharedWindow.upperRate - ↑i * 5e-4) Calculator.SharedWindow.keptRate ↔
    14 ≤ i

Calculator.SharedWindow.finite_ticks : ∀ (i : ℕ),
  0 < Calculator.headroom 9 (Calculator.SharedWindow.upperRate - ↑i * 5e-4) Calculator.SharedWindow.keptRate ↔ 26 ≤ i

Calculator.SharedWindow.ten : Calculator.SharedWindow.WindowInputs →
  ∀ {r g : ℝ},
    0 ≤ r →
      0 ≤ g →
        r + g < 0.346571943234075 →
          Calculator.Rejections 10 r →
            ∀ (B : ℕ),
              ∃ y > B,
                g * PrimeWindows.Benchmark.forecast y <
                  PrimeWindows.Benchmark.primeCount (10 * y) - PrimeWindows.Benchmark.primeCount y

Calculator.Switching.stronger_strips : PrimeWindows.Benchmark.LargePool 1.288402127014254 →
  PrimeWindows.Benchmark.StripPrice 3 4 PrimeWindows.Benchmark.SieveDigits.K →
    PrimeWindows.Benchmark.StripPrice 3372 5000 PrimeWindows.Benchmark.SieveDigits.K →
      PrimeWindows.Benchmark.SmallPool 0.353237808272697 ∧ PrimeWindows.Benchmark.Supply 3372 5000 785298522992e-14

Calculator.Switching.live_pool : Calculator.ChenCharge.Rows →
  Calculator.SharpRows.Ordinary →
    PrimeWindows.Benchmark.Overlap.After Calculator.ChenCharge.extra
        (Calculator.ChenCharge.scaled Calculator.TwinCharge.li) →
      PrimeWindows.Triple.Cost PrimeWindows.Benchmark.SieveDigits.K Calculator.ChenCharge.denseJ →
        PrimeWindows.Benchmark.LargePool 1.288402127014254

Calculator.Switching.Revised.detail : Calculator.Switching.AP →
  Calculator.Switching.Boxes20 →
    Calculator.Switching.Boxes21 →
      Calculator.TwinCharge.Alternative.first →
        Calculator.TwinCharge.Alternative.extra →
          PrimeWindows.PairBand.PairSieve →
            Calculator.ChenCharge.Rows →
              Calculator.SharpRows.Ordinary →
                PrimeWindows.Benchmark.Overlap.After Calculator.ChenCharge.extra
                    (Calculator.ChenCharge.scaled Calculator.TwinCharge.li) →
                  PrimeWindows.Benchmark.StripPrice 3 4 PrimeWindows.Benchmark.SieveDigits.K →
                    PrimeWindows.Benchmark.StripPrice 3372 5000 PrimeWindows.Benchmark.SieveDigits.K →
                      PrimeWindows.Benchmark.CountLimit Calculator.Switching.base20 ∧
                        PrimeWindows.Benchmark.LargePool 1.288402127014254 ∧
                          PrimeWindows.Benchmark.SmallPool Calculator.Switching.Revised.rate ∧
                            PrimeWindows.Benchmark.Supply 3372 5000 785298522992e-14

Calculator.Switching.Revised.using_fees : Calculator.Switching.AP →
  Calculator.Switching.FeePlan.Route Calculator.Switching.Choice.upper
      (Calculator.Switching.priceNew PrimeWindows.Benchmark.SieveDigits.K) →
    Calculator.Switching.FeePlan.Route Calculator.Switching.Choice.lower Calculator.Switching.bill21 →
      Calculator.TwinCharge.up Calculator.Switching.signed20 Calculator.Switching.net20 →
        Calculator.ChenCharge.low Calculator.ChenCharge.marked 10.59552783 →
          PrimeWindows.Benchmark.StripPrice 3 4 PrimeWindows.Benchmark.SieveDigits.K →
            PrimeWindows.Benchmark.StripPrice 3372 5000 PrimeWindows.Benchmark.SieveDigits.K →
              PrimeWindows.Benchmark.CountLimit Calculator.Switching.base20 ∧
                PrimeWindows.Benchmark.LargePool 1.288402127014254 ∧
                  PrimeWindows.Benchmark.SmallPool Calculator.Switching.Revised.rate ∧
                    PrimeWindows.Benchmark.Supply 3372 5000 785298522992e-14

Calculator.Switching.Revised.rates : Calculator.SharedWindow.WindowInputs →
  PrimeWindows.Benchmark.CountLimit Calculator.SharedWindow.upperRate ∧
    PrimeWindows.Benchmark.SmallPool Calculator.Switching.Revised.rate

Calculator.Switching.Revised.room : Calculator.LateWindow.room 9 Calculator.SharedWindow.upperRate
      Calculator.Switching.Revised.rate =
    -6658365038622e-15 ∧
  Calculator.LateWindow.room 10 Calculator.SharedWindow.upperRate Calculator.Switching.Revised.rate = 0.346579443234075

Calculator.Switching.Revised.joint : ∀ (u v r : ℝ),
  r < Calculator.LateWindow.room 9 (Calculator.SharedWindow.upperRate - u) (Calculator.Switching.Revised.rate + v) ↔
    6658365038622e-15 + r < u + 9 * v

Calculator.Switching.Revised.ticks : ∀ (i : ℕ),
  0 < Calculator.LateWindow.room 9 (Calculator.SharedWindow.upperRate - ↑i * 5e-4) Calculator.Switching.Revised.rate ↔
    14 ≤ i

Calculator.Switching.Revised.finite_ticks : ∀ (i : ℕ),
  0 < Calculator.headroom 9 (Calculator.SharedWindow.upperRate - ↑i * 5e-4) Calculator.Switching.Revised.rate ↔ 26 ≤ i

Calculator.Switching.Revised.ten : Calculator.SharedWindow.WindowInputs →
  ∀ {r g : ℝ},
    0 ≤ r →
      0 ≤ g →
        r + g < 0.346579443234075 →
          Calculator.Rejections 10 r →
            ∀ (B : ℕ),
              ∃ y > B,
                g * PrimeWindows.Benchmark.forecast y <
                  PrimeWindows.Benchmark.primeCount (10 * y) - PrimeWindows.Benchmark.primeCount y

Calculator.Switching.Revised.Switched.margin : Calculator.LateWindow.room 9 Calculator.Switching.base20
      Calculator.Switching.Revised.rate =
    -6073297329501282e-18 ∧
  Calculator.LateWindow.room 10 Calculator.Switching.base20 Calculator.Switching.Revised.rate = 0.347164510943195718

Calculator.Switching.Revised.Switched.reduced_joint : ∀ (u v r : ℝ),
  r < Calculator.LateWindow.room 9 (Calculator.Switching.base20 - u) (Calculator.Switching.Revised.rate + v) ↔
    6073297329501282e-18 + r < u + 9 * v

Calculator.Switching.Revised.Switched.reduced_ticks : ∀ (i : ℕ),
  0 < Calculator.LateWindow.room 9 (Calculator.Switching.base20 - ↑i * 5e-4) Calculator.Switching.Revised.rate ↔ 13 ≤ i

Calculator.Switching.Revised.Switched.reduced_finite_ticks : ∀ (i : ℕ),
  0 < Calculator.headroom 9 (Calculator.Switching.base20 - ↑i * 5e-4) Calculator.Switching.Revised.rate ↔ 25 ≤ i

Calculator.BenchSignals.released_rounding : ∀ (k six layer : ℝ),
  Calculator.BenchSignals.fullPool k six layer = Calculator.LiveValues.livePool k six layer + 75e-8

Calculator.BenchSignals.reference : Calculator.BenchSignals.sizes34 1000000 = 5596 ∧
  Calculator.BenchSignals.sizes50 1000000 = 3509 ∧
    Calculator.BenchSignals.fullLi Calculator.LiveValues.liveCorrection = Calculator.SharedWindow.upperRate ∧
      Calculator.upper PrimeWindows.Benchmark.SieveDigits.K
            (Calculator.LiveValues.livePair + Calculator.LiveValues.liveCorrection) ≤
          Calculator.Switching.base20 ∧
        Calculator.BenchSignals.fullPool PrimeWindows.Benchmark.SieveDigits.K
              (Calculator.BenchSignals.earnedSix Calculator.LiveValues.liveC) Calculator.ChenCharge.denseJ ≥
            1.288402127014254 ∧
          1.288402127014254 - Calculator.debitHi ≥ Calculator.Switching.Revised.rate

Calculator.Switching.More.joint : Calculator.ChenCharge.Rows →
  Calculator.SharpRows.Ordinary →
    PrimeWindows.Benchmark.Overlap.After Calculator.ChenCharge.extra Calculator.Switching.More.credit →
      PrimeWindows.Triple.Cost PrimeWindows.Benchmark.SieveDigits.K Calculator.ChenCharge.denseJ →
        PrimeWindows.Benchmark.LargePool 1.288597718360015

Calculator.Switching.More.with_strips : PrimeWindows.Benchmark.LargePool 1.288597718360015 →
  PrimeWindows.Benchmark.StripPrice 3 4 PrimeWindows.Benchmark.SieveDigits.K →
    PrimeWindows.Benchmark.StripPrice 3372 5000 PrimeWindows.Benchmark.SieveDigits.K →
      PrimeWindows.Benchmark.SmallPool 0.353433399618458 ∧ PrimeWindows.Benchmark.Supply 3372 5000 8048576575688e-15

Calculator.Switching.More.all_three : Calculator.ChenCharge.Rows →
  Calculator.SharpRows.Ordinary →
    PrimeWindows.Benchmark.Overlap.After Calculator.ChenCharge.extra Calculator.Switching.More.credit →
      PrimeWindows.Triple.Cost PrimeWindows.Benchmark.SieveDigits.K Calculator.Switching.More.directSum →
        PrimeWindows.Benchmark.StripPrice 3 4 PrimeWindows.Benchmark.SieveDigits.K →
          PrimeWindows.Benchmark.StripPrice 3372 5000 PrimeWindows.Benchmark.SieveDigits.K →
            PrimeWindows.Benchmark.LargePool 1.288202979676815 ∧
              PrimeWindows.Benchmark.SmallPool 0.353038660935258 ∧
                PrimeWindows.Benchmark.Supply 3372 5000 7653837892488e-15

Calculator.BenchSignals.carried : Calculator.BenchSignals.missingAtNine (Calculator.BenchSignals.groupCredit 147003e-8)
      Calculator.GroupPrice.Bonus.strong =
    4235684386177e-15 ∧
  Calculator.BenchSignals.missingAtNine (Calculator.BenchSignals.groupCredit 147003e-8)
      Calculator.GroupPrice.Bonus.light =
    7788332534977e-15

Calculator.BenchSignals.inputs_live : Calculator.BenchSignals.directTripleCredit ≤
    PrimeWindows.Regions.SinglePrice.saving ∧
  Calculator.BenchSignals.bothSixCredits ≤ Calculator.Switching.More.credit

Calculator.BenchSignals.displayed : 1.288202979676815 ≤
    Calculator.BenchSignals.fullPool PrimeWindows.Benchmark.SieveDigits.K Calculator.BenchSignals.bothSixCredits
      Calculator.BenchSignals.directTripleCredit ∧
  Calculator.BenchSignals.fullPool PrimeWindows.Benchmark.SieveDigits.K Calculator.BenchSignals.bothSixCredits
        Calculator.BenchSignals.directTripleCredit <
      1.288202979676816 ∧
    1.288597718360015 ≤
        Calculator.BenchSignals.fullPool PrimeWindows.Benchmark.SieveDigits.K Calculator.BenchSignals.bothSixCredits
          Calculator.ChenCharge.denseJ ∧
      Calculator.BenchSignals.fullPool PrimeWindows.Benchmark.SieveDigits.K Calculator.BenchSignals.bothSixCredits
          Calculator.ChenCharge.denseJ <
        1.288597718360016
```

### E23

The direct E21 inputs and the exclusion bound at 3372/5000 give 0.007653837892488. The stronger E21 inputs give 0.008048576575688 with the same exclusion.

```lean
Calculator.SharpRows.tight : PrimeWindows.Benchmark.LargePool 1.288268806639959 →
  PrimeWindows.Benchmark.StripPrice 3372 5000 PrimeWindows.Benchmark.SieveDigits.K →
    PrimeWindows.Benchmark.Supply 3372 5000 771966485563e-14

Calculator.ChenCharge.supply : PrimeWindows.Benchmark.LargePool 1.288370991895976 →
  PrimeWindows.Benchmark.StripPrice 3 4 PrimeWindows.Benchmark.SieveDigits.K →
    PrimeWindows.Benchmark.StripPrice 3372 5000 PrimeWindows.Benchmark.SieveDigits.K →
      PrimeWindows.Benchmark.SmallPool 0.35320667315441 ∧ PrimeWindows.Benchmark.Supply 3372 5000 782185011164e-14

@Calculator.ChenCharge.stronger : ∀ {g : ℝ},
  Calculator.ChenCharge.Inputs g →
    PrimeWindows.Benchmark.StripPrice 3 4 (min g PrimeWindows.Benchmark.SieveDigits.K) →
      PrimeWindows.Benchmark.StripPrice 3372 5000 (min g PrimeWindows.Benchmark.SieveDigits.K) →
        PrimeWindows.Benchmark.SmallPool 0.35321752293967 ∧ PrimeWindows.Benchmark.Supply 3372 5000 783269989690e-14

@Calculator.ChenCharge.route : ∀ {g : ℝ},
  Calculator.ChenCharge.Rows →
    Calculator.SharpRows.Ordinary →
      0 ≤ g →
        PrimeWindows.Benchmark.Overlap.After Calculator.ChenCharge.extra (Calculator.ChenCharge.scaled g) →
          PrimeWindows.Triple.Price PrimeWindows.Triple.r12 PrimeWindows.Benchmark.SieveDigits.K
              (PrimeWindows.Regions.UnionPrice.deduction 420 1680 1680) →
            PrimeWindows.Triple.Price PrimeWindows.Triple.r13 PrimeWindows.Benchmark.SieveDigits.K
                (PrimeWindows.Regions.UnionPrice.deduction 700 1440 1440) →
              PrimeWindows.Triple.Price PrimeWindows.Triple.r14 PrimeWindows.Benchmark.SieveDigits.K
                  (PrimeWindows.Regions.UnionPrice.deduction 1440 1680 0) →
                (g ≤ Calculator.ChenCharge.crossing PrimeWindows.Benchmark.SieveDigits.K Calculator.ChenCharge.denseJ →
                    PrimeWindows.Triple.Cost g 0) →
                  PrimeWindows.Benchmark.StripPrice 3 4 (min g PrimeWindows.Benchmark.SieveDigits.K) →
                    PrimeWindows.Benchmark.StripPrice 3372 5000 (min g PrimeWindows.Benchmark.SieveDigits.K) →
                      PrimeWindows.Benchmark.LargePool 1.288370991895976 ∧
                        PrimeWindows.Benchmark.SmallPool 0.35321752293967 ∧
                          PrimeWindows.Benchmark.Supply 3372 5000 783269989690e-14

Calculator.ChenCharge.limits : 2619746520455e-14 < Calculator.ChenCharge.due ∧
  Calculator.ChenCharge.due < 2619746520456e-14 ∧
    1610478222415e-14 < Calculator.ChenCharge.due - Calculator.ChenCharge.denseJ ∧
      Calculator.ChenCharge.due - Calculator.ChenCharge.denseJ < 1610478222416e-14 ∧
        949263377945e-14 < Calculator.ChenCharge.due - Calculator.LiveValues.liveC ∧
          Calculator.ChenCharge.due - Calculator.LiveValues.liveC < 949263377946e-14

Calculator.ChenCharge.required : ∀ (c j : ℝ),
  1.2881656798 ≤ Calculator.LiveValues.livePool PrimeWindows.Benchmark.SieveDigits.K c j ↔
    Calculator.ChenCharge.due ≤ c + j

@Calculator.ChenCharge.bill_of_parts : ∀ {c j : ℝ},
  PrimeWindows.Benchmark.Overlap.After Calculator.ChenCharge.extra c →
    PrimeWindows.Triple.Cost PrimeWindows.Benchmark.SieveDigits.K j → Calculator.ChenCharge.enough (c + j)

@Calculator.ChenCharge.accept : ∀ {z : ℝ},
  Calculator.ChenCharge.Rows →
    Calculator.SharpRows.Ordinary →
      Calculator.ChenCharge.enough z →
        PrimeWindows.Benchmark.LargePool (Calculator.LiveValues.livePool PrimeWindows.Benchmark.SieveDigits.K z 0)

@Calculator.ChenCharge.restore : ∀ {z : ℝ},
  Calculator.ChenCharge.Rows →
    Calculator.SharpRows.Ordinary →
      Calculator.ChenCharge.enough z →
        Calculator.ChenCharge.due ≤ z →
          PrimeWindows.Benchmark.StripPrice 3 4 PrimeWindows.Benchmark.SieveDigits.K →
            PrimeWindows.Benchmark.StripPrice 3372 5000 PrimeWindows.Benchmark.SieveDigits.K →
              Calculator.ChenCharge.originals

Calculator.ChenCharge.recovery : Calculator.ChenCharge.Rows →
  Calculator.SharpRows.Ordinary →
    Calculator.ChenCharge.high Calculator.ChenCharge.extra 0.22986421777584 →
      PrimeWindows.Triple.Cost PrimeWindows.Benchmark.SieveDigits.K Calculator.ChenCharge.denseJ →
        PrimeWindows.Benchmark.StripPrice 3 4 PrimeWindows.Benchmark.SieveDigits.K →
          PrimeWindows.Benchmark.StripPrice 3372 5000 PrimeWindows.Benchmark.SieveDigits.K →
            Calculator.ChenCharge.originals

Calculator.ChenCharge.li_strips : PrimeWindows.Benchmark.LargePool 1.288401377014254 →
  PrimeWindows.Benchmark.StripPrice 3 4 PrimeWindows.Benchmark.SieveDigits.K →
    PrimeWindows.Benchmark.StripPrice 3372 5000 PrimeWindows.Benchmark.SieveDigits.K →
      PrimeWindows.Benchmark.SmallPool 0.353237058272697 ∧ PrimeWindows.Benchmark.Supply 3372 5000 785223522992e-14

Calculator.ChenCharge.shared : Calculator.ChenCharge.Rows →
  Calculator.SharpRows.Ordinary →
    PrimeWindows.Benchmark.Overlap.After Calculator.ChenCharge.extra
        (Calculator.ChenCharge.scaled Calculator.TwinCharge.li) →
      PrimeWindows.Triple.Cost PrimeWindows.Benchmark.SieveDigits.K Calculator.ChenCharge.denseJ →
        PrimeWindows.Benchmark.StripPrice 3 4 PrimeWindows.Benchmark.SieveDigits.K →
          PrimeWindows.Benchmark.StripPrice 3372 5000 PrimeWindows.Benchmark.SieveDigits.K →
            PrimeWindows.Benchmark.LargePool 1.288401377014254 ∧
              PrimeWindows.Benchmark.SmallPool 0.353237058272697 ∧
                PrimeWindows.Benchmark.Supply 3372 5000 785223522992e-14

Calculator.Switching.stronger_strips : PrimeWindows.Benchmark.LargePool 1.288402127014254 →
  PrimeWindows.Benchmark.StripPrice 3 4 PrimeWindows.Benchmark.SieveDigits.K →
    PrimeWindows.Benchmark.StripPrice 3372 5000 PrimeWindows.Benchmark.SieveDigits.K →
      PrimeWindows.Benchmark.SmallPool 0.353237808272697 ∧ PrimeWindows.Benchmark.Supply 3372 5000 785298522992e-14

Calculator.Switching.live_pool : Calculator.ChenCharge.Rows →
  Calculator.SharpRows.Ordinary →
    PrimeWindows.Benchmark.Overlap.After Calculator.ChenCharge.extra
        (Calculator.ChenCharge.scaled Calculator.TwinCharge.li) →
      PrimeWindows.Triple.Cost PrimeWindows.Benchmark.SieveDigits.K Calculator.ChenCharge.denseJ →
        PrimeWindows.Benchmark.LargePool 1.288402127014254

Calculator.BenchSignals.released_rounding : ∀ (k six layer : ℝ),
  Calculator.BenchSignals.fullPool k six layer = Calculator.LiveValues.livePool k six layer + 75e-8

Calculator.BenchSignals.reference : Calculator.BenchSignals.sizes34 1000000 = 5596 ∧
  Calculator.BenchSignals.sizes50 1000000 = 3509 ∧
    Calculator.BenchSignals.fullLi Calculator.LiveValues.liveCorrection = Calculator.SharedWindow.upperRate ∧
      Calculator.upper PrimeWindows.Benchmark.SieveDigits.K
            (Calculator.LiveValues.livePair + Calculator.LiveValues.liveCorrection) ≤
          Calculator.Switching.base20 ∧
        Calculator.BenchSignals.fullPool PrimeWindows.Benchmark.SieveDigits.K
              (Calculator.BenchSignals.earnedSix Calculator.LiveValues.liveC) Calculator.ChenCharge.denseJ ≥
            1.288402127014254 ∧
          1.288402127014254 - Calculator.debitHi ≥ Calculator.Switching.Revised.rate

Calculator.Switching.More.joint : Calculator.ChenCharge.Rows →
  Calculator.SharpRows.Ordinary →
    PrimeWindows.Benchmark.Overlap.After Calculator.ChenCharge.extra Calculator.Switching.More.credit →
      PrimeWindows.Triple.Cost PrimeWindows.Benchmark.SieveDigits.K Calculator.ChenCharge.denseJ →
        PrimeWindows.Benchmark.LargePool 1.288597718360015

Calculator.Switching.More.with_strips : PrimeWindows.Benchmark.LargePool 1.288597718360015 →
  PrimeWindows.Benchmark.StripPrice 3 4 PrimeWindows.Benchmark.SieveDigits.K →
    PrimeWindows.Benchmark.StripPrice 3372 5000 PrimeWindows.Benchmark.SieveDigits.K →
      PrimeWindows.Benchmark.SmallPool 0.353433399618458 ∧ PrimeWindows.Benchmark.Supply 3372 5000 8048576575688e-15

Calculator.Switching.More.all_three : Calculator.ChenCharge.Rows →
  Calculator.SharpRows.Ordinary →
    PrimeWindows.Benchmark.Overlap.After Calculator.ChenCharge.extra Calculator.Switching.More.credit →
      PrimeWindows.Triple.Cost PrimeWindows.Benchmark.SieveDigits.K Calculator.Switching.More.directSum →
        PrimeWindows.Benchmark.StripPrice 3 4 PrimeWindows.Benchmark.SieveDigits.K →
          PrimeWindows.Benchmark.StripPrice 3372 5000 PrimeWindows.Benchmark.SieveDigits.K →
            PrimeWindows.Benchmark.LargePool 1.288202979676815 ∧
              PrimeWindows.Benchmark.SmallPool 0.353038660935258 ∧
                PrimeWindows.Benchmark.Supply 3372 5000 7653837892488e-15

Calculator.BenchSignals.carried : Calculator.BenchSignals.missingAtNine (Calculator.BenchSignals.groupCredit 147003e-8)
      Calculator.GroupPrice.Bonus.strong =
    4235684386177e-15 ∧
  Calculator.BenchSignals.missingAtNine (Calculator.BenchSignals.groupCredit 147003e-8)
      Calculator.GroupPrice.Bonus.light =
    7788332534977e-15

Calculator.BenchSignals.inputs_live : Calculator.BenchSignals.directTripleCredit ≤
    PrimeWindows.Regions.SinglePrice.saving ∧
  Calculator.BenchSignals.bothSixCredits ≤ Calculator.Switching.More.credit

Calculator.BenchSignals.displayed : 1.288202979676815 ≤
    Calculator.BenchSignals.fullPool PrimeWindows.Benchmark.SieveDigits.K Calculator.BenchSignals.bothSixCredits
      Calculator.BenchSignals.directTripleCredit ∧
  Calculator.BenchSignals.fullPool PrimeWindows.Benchmark.SieveDigits.K Calculator.BenchSignals.bothSixCredits
        Calculator.BenchSignals.directTripleCredit <
      1.288202979676816 ∧
    1.288597718360015 ≤
        Calculator.BenchSignals.fullPool PrimeWindows.Benchmark.SieveDigits.K Calculator.BenchSignals.bothSixCredits
          Calculator.ChenCharge.denseJ ∧
      Calculator.BenchSignals.fullPool PrimeWindows.Benchmark.SieveDigits.K Calculator.BenchSignals.bothSixCredits
          Calculator.ChenCharge.denseJ <
        1.288597718360016
```

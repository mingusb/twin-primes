/* The two-filter worksheet and this panel share the same normalized T/M.
   Only the area shaded as conditional reads that trial input. */
(()=>{
'use strict';
const $=s=>document.getElementById(s), M=TwinMoments, {q}=Twin;
const file='https://github.com/mingusb/twin-primes/blob/main/research/gap-two/';
let scenario;
function fmt(v,k=6,dir='nearest') {
  if(v.n===0n)return '0';
  if(v.n<0n)return '−'+fmt(v.mul(-1),k,dir==='up'?'down':dir==='down'?'up':dir);
  if(v.cmp('0.0001')<0 || v.cmp(1e8)>=0) {
    const {power,mantissa}=v.scientific();
    return mantissa.str(k,dir).replace(/\.?0+$/,'')+' × 10<sup>'+power+'</sup>';
  }
  return v.str(k,dir).replace(/\.?0+$/,'');
}
const form=(v,dir)=>'<span class="momVal" title="'+v.toString()+'">'+fmt(v,6,dir)+'</span>';
const int=x=>BigInt(x).toLocaleString('en-US');
const text=s=>s.value.trim();
const section=$('moments');
section.innerHTML=`
  <div class="momTop"><div><div class="kicker"><i></i> Weighted sums · gap two</div>
    <h2>How many sums tell us the twin count?</h2></div>
    <a href="${file}LiftPlan.lean" target="_blank" rel="noopener">Lean proof ↗</a>
  </div>
  <p class="momIntro">For each prime <i>p</i> in (<i>X</i>, 2<i>X</i>], count the prime factors of <i>p</i> + 2, including repeats. Call that count <i>k</i>. Add up <i>t</i><sup>k−1</sup> to get F(<i>t</i>). A twin contributes one point. Step 1 cancels every two-factor miss. Step 2 cancels the three-factor misses, and so on.</p>
  <div class="momMath" role="math" aria-label="Start with H zero of t equal to F of t. At step j, subtract the preceding score from two to the j times the preceding score at half t. Divide by two to the j minus one.">
    <span>H<sub>0</sub>(t) = F(t)</span>
    <span class="momStep">H<sub>j</sub>(t) =
      <span class="momFrac"><span>2<sup>j</sup> H<sub>j−1</sub>(t/2) − H<sub>j−1</sub>(t)</span><span>2<sup>j</sup> − 1</span></span></span>
  </div>
  <div class="momGrid">
    <div class="momSetup">
      <div class="momFields">
        <label>Left endpoint X<input id="momentX" type="text" value="1e12" spellcheck="false" maxlength="512" inputmode="text"></label>
        <label>Steps m<select id="momentOrder"><option value="auto">Auto · count</option>${Array.from({length:M.maxOrder+1},(_,i)=>'<option value="'+i+'">'+i+(i===1?' · original':'')+'</option>').join('')}</select></label>
        <label>Rate r<select id="momentRate"><option value="paper">1 / (2 ln ln X)</option><option>1/2</option><option>1/4</option><option>1/8</option><option>1/16</option></select></label>
        <label>Error per sum ±δ<input id="momentError" value="0.05" type="text" inputmode="decimal" maxlength="80"></label>
      </div>
      <div class="momDivider" id="momentList"></div>
      <p id="momentWidth"></p>
      <div class="momActions"><button id="momentFirst">Original test</button><button id="momentAuto">Use automatic order</button><button id="momentReset">Reset</button></div>
    </div>
    <div class="momPanel" aria-live="polite" aria-atomic="true">
      <div class="label">Number of sums · worst case on this grid</div>
      <div id="momentVerdict"></div>
      <div id="momentMetrics"></div>
      <div id="momentReason"></div>
    </div>
  </div>
  <details class="momMore" id="momentCompare"><summary>Why can’t fewer sums always work?</summary>
    <p>The guarantee is for the first n inputs at r, r/2, …, r/2<sup>n−1</sup>. Compare any two lists of nonnegative whole-number counts below the same population ceiling. If the same readings can come from a list with one twin and a list with none, a guaranteed count is impossible at that precision.</p>
    <p><strong>Try two different answers with identical inputs.</strong> Set r = 1/8. With six readings and no error, even knowing that both lists total 10,880,317,305 does not resolve the count. The rows show how many starts have each number of prime factors in the neighbor. They are constructed lists, independent of prime data.</p>
    <div id="momentExamples"></div>
    <div class="momActions"><button id="momentCollisionDemo">Load the six identical sums</button></div>
    <p>The corrected score is Z = H<sub>m</sub> − (−1)<sup>m</sup>bP/2 where b bounds the contribution of any miss, and P caps the number of starts. The error is at most bP/2 + κ<sub>m</sub>δ. We use the first m for which this is below ½. Any nonzero error on the inputs must be included in δ.</p>
    <p>For the paper rate r = 1/(2 ln ln X), one more issue arises. Keep the number of inputs fixed as X grows. For any fixed positive integer K, eventually even an error as small as r<sup>K</sup> can hide changes of up to a positive constant times M / ln ln X in the twin count in a table, including changes as large as √X. This remains true if we are given the exact total and the counts for two through K + 1 factors. We need more inputs, greater precision or additional facts about primes.</p>
    <p><a href="${file}LiftMinimax.lean">Minimum at a trillion ↗</a> &nbsp; <a href="${file}ChenWidth.lean">Limits with fixed input count ↗</a> &nbsp; <a href="${file}LiftExactSamples.lean">Identical sums ↗</a></p>
  </details>
  <div class="momAdapt"><h3>Let the sums choose what to cancel</h3>
    <p>Take three consecutive scores <i>x</i>, <i>y</i>, <i>z</i> after the same odd number of steps. Each starts at half the previous weight. For exact inputs with <i>y</i> &gt; <i>x</i>, locate (z − y)/(y − x) between consecutive powers of ½. That identifies the two factor counts whose cancellation gives the best lower bound from these three scores.</p>
    <div class="momMath"><span>a = 2<sup>−k</sup>, b = a/2</span><span>b ≤ (z − y)/(y − x) ≤ a</span>
      <span class="momStep">T ≥ <span class="momFrac"><span>z − (a + b)y + abx</span><span>(1 − a)(1 − b)</span></span></span></div>
    <p>Here T counts twin pairs. This rule cancels misses with k + 1 and k + 2 factors. Optimality is among linear combinations of these three scores that give every twin one point and every composite at most zero. We retain the original bounds as well.</p>
    <button id="momentAdaptDemo">See the same four sums give −31 and 1</button>
  </div>
  <p id="momentProblem" role="alert" hidden></p>
  <details class="momMore"><summary>Enter weighted sums to recover a count</summary>
    <p>Let <i>k</i> be the factor count of <i>p</i> + 2. Each input F(<i>t</i>) adds <i>t</i><sup>k−1</sup> over the same prime starts. Enter the sums in order at r, r/2, r/4, … . Use decimals or fractions, separated by spaces or commas. Set δ to include any rounding. The arithmetic checks your inputs conditionally. It does not enumerate primes or verify the observations.</p>
    <label for="momentSums" id="momentRequest"></label><textarea id="momentSums" rows="2" spellcheck="false" maxlength="66000"></textarea>
    <div class="momActions"><button id="momentClear">Clear sums</button><button id="momentDemo">Try an algebra example</button><button id="momentRangeDemo">See how three sums rule out zero</button></div>
    <p id="momentDemoNote" hidden>Illustrative polynomial F(t) = 1 + 4t + 12t². Its constant coefficient is one. The other terms stand for four two-factor and twelve three-factor misses. These are algebra inputs only.</p>
    <p id="momentRangeNote" hidden>Algebra example. The two polynomials 1 + 112t + 88t³ and 2 + 98t + 56t² + 24t³ give the same three sums. With at most 204 starts the old bounds allow zero. The inputs force at least 112 partners with two or three factors. Removing those from the allowance raises the lower bound to 20/21, so the only possible counts are one and two. <a href="${file}ChenExample.lean">Sharpness proof ↗</a></p>
    <p id="momentAdaptNote" hidden>Polynomial example only. F(t) = 1 + 32,768t⁴ describes one twin and 32,768 five-factor misses. At t = ½, ¼, ⅛, 1/16 it gives the four inputs above. The example has no measured prime data.</p>
    <p id="momentCollisionNote" hidden>Both constructed tables give these same six exact values. The count below is the range left by the tests, not a claim that every integer in the range occurs.</p>
    <p id="momentOutput" role="status"></p>
  </details>
  <div class="momLab" id="momentLate">
    <div>
      <div class="kicker"><i></i> Sufficient condition · no finite cutoff</div>
      <h3>When is a negative score enough?</h3>
      <p>Use r = a/L, where L = ln ln X and M = 2C₂X/(ln X)². Suppose you could prove −H<sub>m</sub> ≤ d M/L on arbitrarily late intervals. Which values of d would be enough?</p>
      <div class="momFields">
        <label>Fixed step m<select id="momentLateOrder">${Array.from({length:(M.maxOrder+1)/2},(_,i)=>'<option>'+(2*i+1)+'</option>').join('')}</select></label>
        <label>Scale a<select id="momentLateScale">${['1/8','1/4','1/2','1','2','4'].map(t=>'<option'+(t==='1/2'?' selected':'')+'>'+t+'</option>').join('')}</select></label>
        <label>Overlapping bounds<select id="momentLateTerms">${[1,2,3,4,5,7,10,16,24,32,48,64].map(t=>'<option'+(t===10?' selected':'')+'>'+t+'</option>').join('')}</select></label>
        <label>Trial upper bound d<input id="momentDeficit" type="text" placeholder="e.g. 0.017" maxlength="200"></label>
      </div>
      <label>Optional upper bound on the drop, as a fraction of M<input id="momentLateDrop" type="text" placeholder="e.g. 0.04" maxlength="200"></label>
      <p class="momFoot" id="momentDropBasis"></p>
      <p id="momentLateResult" aria-live="polite"></p>
      <button type="button" id="momentTryBoth">Try two bounds together</button>
      <p class="momFoot">The scale changes the sums and the bound you would have to prove. The same d need not apply at two scales.</p>
      <a href="${file}PairedSelect.lean">Two scores ↗</a> · <a href="${file}PairedFrontier.lean">Two-score limit ↗</a> · <a href="${file}ProfileCutoff.lean">One-score limit ↗</a> · <a href="${file}ChenEnclosure.lean">Rounding ↗</a>
    </div>
    <div>
      <div class="kicker"><i></i> What the sieve proves</div>
      <h3>Two neighboring factor counts</h3>
      <label>Number of factors in p + 2<select id="momentPair">${Array.from({length:M.maxOrder+1},(_,i)=>'<option value="'+i+'">'+(i+1)+' or '+(i+2)+'</option>').join('')}</select></label>
      <p id="momentPairResult" aria-live="polite"></p>
      <p class="momFoot">These bounds hold for all sufficiently large X for each fixed choice. We don’t know where they start. They never change the count for a specific X above.</p>
      <a href="${file}ChenFactorial.lean">Proof for every fixed k ↗</a>
      <hr>
      <div class="kicker"><i></i> One difference · units of M/L</div>
      <h3>What if twins score zero?</h3>
      <p>Subtract F(r/2) from F(r). Each twin cancels. A product of two primes adds r/2, a product of three adds 3r²/4, and so on.</p>
      <div class="momFields">
        <label>Scale a<select id="momentCompScale">${['1/8','1/4','1/2','1','2','4'].map(t=>'<option'+(t==='1/2'?' selected':'')+'>'+t+'</option>').join('')}</select></label>
        <label>Upper bound in M/L<input id="momentCompDrop" type="text" placeholder="e.g. 0.12" maxlength="200"></label>
      </div>
      <p id="momentCompResult" role="status"></p>
      <button id="momentTryComp" type="button">Try a drop of 0.12 M/L</button>
      <p class="momFoot">This separate test uses twelve pairs of factor counts, starting with two or three factors. It asks how small the composite score would have to be on arbitrarily late intervals.</p>
      <a href="${file}CompositeRule.lean">Composite score ↗</a> · <a href="${file}CompositeFloor.lean">Minimum deduction ↗</a>
    </div>
  </div>
  <div id="momentQuartic" class="momScreen">
    <div class="kicker"><i></i> One or four factors · Section 4.28</div>
    <h3>When does a score of zero guarantee twin primes?</h3>
    <p>Start with the primes <i>p</i> in (<i>X</i>, 2<i>X</i>]. Factor <i>p</i> + 2 and count repeats. Use the first matching line for each pair. Can the total reach zero or more for arbitrarily large <i>X</i>?</p>
    <div id="quarticRule" class="qtRule"></div>
    <div class="momScreenGrid">
      <div>
        <div class="momFields">
          <label>Screen<select id="quarticMode"><option value="fixed">Fixed cutoff</option><option value="moving">Moving cutoff</option></select></label>
          <label><span id="quarticParam"></span><input id="quarticShape" type="text" maxlength="512" spellcheck="false" value="0.01"></label>
        </div>
        <label><span id="quarticAsk"></span><input id="quarticGuess" type="text" maxlength="512" value="6" spellcheck="false"></label>
        <p id="quarticExplain" class="momFoot"></p>
        <div class="momActions"><button id="quarticFour" type="button">Four percent</button><button id="quarticSix" type="button">Six hits</button><button id="quarticFive" type="button">Five hits</button><button id="quarticMove" type="button">Moving cutoff</button><button id="quarticNeed" type="button">Find target</button></div>
      </div>
      <div class="momLedger" id="quarticLedger" aria-live="polite">
        <div class="qtMain"><span id="quarticLabel"></span><strong id="quarticLimit"></strong></div>
        <p id="quarticCompare" class="momFoot"></p>
        <p id="quarticResult"></p>
        <p class="momFoot" id="quarticBudget"></p>
      </div>
    </div>
    <details><summary>What did Lean verify?</summary>
      <p>After discarding pairs in the first line, each prime or product of four primes earns one point. Every pair kept incurs the deduction. For the one-page rule, the sum is strictly below the number of twin pairs once <i>X</i> is sufficiently large. Even zero would then guarantee a twin pair. This says nothing about how often the sum reaches zero.</p>
      <p>For a fixed cutoff the old ceiling on four-factor hits was 0.11112 <i>a</i>³ <i>M</i>. Keeping the sizes of the factors multiplies that ceiling by a fraction <i>F</i>(<i>a</i>) strictly below one. Seven binomial coefficients give that fraction exactly. Here <i>M</i> = 2<i>C</i>₂<i>X</i>/ln² <i>X</i> is the Hardy–Littlewood prediction for twins.</p>
      <p>The lower bound on the number of pairs kept uses the larger of 1.62186 <i>a</i> and the first five terms of the series in Section 4.28 less 0.0000001 <i>a</i>, multiplied by <i>M</i>. The target divides the new ceiling by this lower bound. Exact equality suffices. The moving test uses a different comparison. Its coefficient must strictly exceed 0.11112/2.</p>
      <p>Every proposed rate is a hypothesis for arbitrarily large <i>X</i>. These bounds give no first valid interval. The calculator compares exact fractions and cannot certify that any particular interval has that rate.</p>
      <a href="${file}ShapeEquation.lean">Sum and examples ↗</a> · <a href="${file}ShapeSheet.lean">Fixed cutoff ↗</a> · <a href="${file}ShapeFigures.lean">Numerical bounds ↗</a> · <a href="${file}ShapeMoment.lean">Seven coefficients ↗</a> · <a href="${file}SlidePower.lean">Moving cutoff ↗</a>
    </details>
  </div>
  <div id="momentFixed" class="momScreen">
    <div class="kicker"><i></i> Fixed screen · all sufficiently large intervals</div>
    <h3 id="fixedTitle">Can two sums certify a twin pair?</h3>
    <p>Start with primes <i>p</i> in (<i>X</i>, 2<i>X</i>]. Keep <i>p</i> if every prime factor of <i>p</i> + 2 exceeds <span id="fixedRoot"></span>. Let <i>M</i> = 2<i>C</i>₂<i>X</i> / ln² <i>X</i> be the predicted number of twin pairs. The screen keeps every twin when <i>X</i> is large.</p>
    <p id="fixedPoints"></p>
    <div class="momScreenGrid">
      <div>
        <div class="momFields">
          <label>Available sums · m<input id="fixedM" type="number" min="2" max="512" step="1" value="3" inputmode="numeric"></label>
          <label>What can you bound?<select id="fixedMode"><option value="parts">Individual sums</option><option id="fixedSignalMode" value="signal">Weighted sum</option><option value="score">Full score</option></select></label>
        </div>
        <label id="fixedLab"><span id="fixedAsk"></span><input id="fixedValue" value="? -0.854 -0.854" spellcheck="false" maxlength="4096" autocomplete="off"></label>
        <p id="fixedExplain" class="momFoot"></p>
        <div class="momActions"><button type="button" id="fixedPair">Two sums</button><button type="button" id="fixedSolo">Only F₂</button><button type="button" id="fixedStart">Full score</button><button type="button" id="fixedOpen">Solve for F₃</button><button type="button" id="fixedComplete">All three</button><button type="button" id="fixedLong">Twelve sums</button></div>
      </div>
      <div id="fixedLedger" class="momLedger" aria-live="polite">
        <div class="fxMain"><div class="fxLabel" id="fixedLabel"></div><strong id="fixedLimit"></strong></div>
        <p id="fixedResult"></p>
        <p id="fixedAlt" class="momFoot"></p>
        <p id="fixedSource" class="momFoot"></p>
      </div>
    </div>
    <details>
      <summary>Where do these numbers come from?</summary>
      <p id="fixedRule"></p>
      <p id="fixedCost"></p>
      <p id="fixedProof"></p>
      <p>The condition has to hold for arbitrarily large <i>X</i>. Each example is a hypothesis. The calculator makes no claim about a particular finite interval. Changing the number of sums changes the screen and clears the hypothesis.</p>
      <a href="${file}ClumpRule.lean">Two sums ↗</a> · <a href="${file}ClumpMiddle.lean">Four or five factors ↗</a> · <a href="${file}LinearThree.lean">Three sums ↗</a> · <a href="${file}LinearCeiling.lean">Why three? ↗</a> · <a href="${file}LadderUniform.lean">Sieve bands ↗</a> · <a href="${file}LinearParts.lean">Partial bounds ↗</a>
    </details>
  </div>
  <div id="momentTurns" class="momScreen">
    <div class="kicker"><i></i> Prime neighbors · rotated cosine sums</div>
    <h3>How long can we keep from rewarding a composite?</h3>
    <p>Start each neighbor <i>p</i> + 2 with an index <i>d</i> equal to its number of prime factors minus one. Repeats count. A prime earns one point. A composite can earn a point too. Explore the tradeoff between delaying that first mistake and making the deductions smaller.</p>
    <div class="momScreenGrid">
      <div>
        <div class="momFields">
          <label>Cosine sums · m<input id="turnM" type="number" min="1" max="16383" value="6" inputmode="numeric"></label>
          <label>Stride · q<select id="turnStep"></select></label>
        </div>
        <p id="turnRule"></p>
        <div id="turnProfile" aria-label="Factor counts and their scores"></div>
        <div class="momFields turnProbe">
          <label>Try a factor count<input id="turnFactors" maxlength="512" inputmode="numeric" value="25" spellcheck="false"></label>
          <div id="turnPoint" role="status"></div>
        </div>
        <div class="momActions"><button id="turnFirst" type="button">First deduction</button><button id="turnFalse" type="button">First false point</button><button id="turnDemo" type="button">Six sums</button></div>
      </div>
      <div class="momLedger">
        <div class="turnHead">The sharp choices for <span id="turnSize"></span></div>
        <div id="turnTable"></div>
        <p class="momFoot">Each row achieves the smallest possible penalty for that delay. These are all the equality cases for averages of <i>m</i> cosine sums with nonnegative weights totaling one. The rows say which composites earn points. How often these composites occur among the neighbors is a separate question.</p>
      </div>
    </div>
    <details class="momNoise"><summary>Which angles give these scores?</summary>
      <p>For <i>L</i> = 2<i>m</i> + <i>q</i>, start with <i>L</i> equally spaced angles on a circle. Remove the <i>q</i> equally spaced angles starting at zero. Keep one angle from each reflected pair. At angle θ sum cos(<i>d</i>θ) over all surviving neighbors. Average the <i>m</i> resulting sums. The residue rule above gives exactly this average when added over all survivors.</p>
      <p id="turnAngles"></p></details>
    <div class="momCircle">
      <div>
        <div class="kicker"><i></i> Error budget · asymptotic</div>
        <h3>How many readings would suffice?</h3>
        <p>Let <i>K</i> = 8⌊4 ln ln <i>X</i>⌋ + 16. For each prime <i>p</i> in (<i>X</i>, 2<i>X</i>], remove its neighbor if any prime factor is at most (2<i>X</i> + 2)<sup>1/K</sup>. Here <i>M</i> is the Hardy–Littlewood prediction. The estimate below uses the longest delay, <i>q</i> = 2<i>m</i>.</p>
        <div class="momFields">
          <label>Example K<input id="turnK" value="1048576" maxlength="512" spellcheck="false"></label>
          <label>Error power · b<input id="turnBits" type="number" value="10" min="0" max="4096" inputmode="numeric"></label>
        </div>
        <div id="turnPlan" role="status"></div>
        <div class="momActions"><button id="turnLower" type="button">Use lower-bound plan</button><button id="turnBoth" type="button">Use two-sided plan</button></div>
      </div>
      <div>
        <label>Assumed lower bound on the average divided by M<input id="turnTrial" value="1/500" maxlength="512" spellcheck="false"></label>
        <p id="turnVerdict" role="status"></p>
        <p class="momFoot">The assumed bound must hold on arbitrarily late intervals, with <i>m</i> chosen by the lower-bound plan at each <i>K</i>. The example gives the number of readings. We have no explicit starting interval for the estimate.</p>
      </div>
    </div>
    <details class="momNoise"><summary>What error does the selected row allow?</summary>
      <p id="turnError"></p><p>All errors are in units of the Hardy–Littlewood prediction <i>M</i>. They bound the gap between the average score and the true count. The terms shown are upper bounds and can be quite loose.</p></details>
    <div class="momProofs"><a href="${file}ScreenPriceExact.lean">Penalty theorem ↗</a> · <a href="${file}ScreenExtremal.lean">Longest delay ↗</a> · <a href="${file}ScreenSpread.lean">Tail bound ↗</a> · <a href="${file}ScreenRotatedTest.lean">Threshold ↗</a></div>
  </div>
  <div id="momentScreen" class="momScreen">
    <div class="kicker"><i></i> Factor counts · signed rows</div>
    <h3>Can three nonpositive scores force a positive count?</h3>
    <p>Start with a list of neighbors <i>p</i> + 2, with <i>p</i> prime. Put each neighbor in a bin by its number of prime factors, counting repeats. <b>The first bin counts twins.</b> At each step keep every other bin, starting with the first, and score the number kept minus the number removed.</p>
    <div class="momScreenGrid">
      <div>
        <div class="momFields">
          <label>Bins · 2m + 1<select id="momentScreenM">${[2,1,3,4,5,6,7,8,10,12,14,16,18,20,24,32,40,50,64,100,256,512].sort((a,b)=>a-b).map(m=>'<option value="'+m+'"'+(m===2?' selected':'')+'>'+(2*m+1)+' bins</option>').join('')}</select></label>
          <label>Total survivors<input id="momentScreenTotal" value="14" spellcheck="false" maxlength="512"></label>
          <label>Uncertainty in total ±η<input id="momentScreenEta" value="0" spellcheck="false" maxlength="512"></label>
          <label>Uncertainty per row ±δ<input id="momentScreenError" value="0" spellcheck="false" maxlength="512"></label>
        </div>
        <label>Scores, in order<input id="momentScreenRows" value="-2 0 -1" spellcheck="false" maxlength="8192" aria-describedby="momentScreenHelp"></label>
        <p id="momentScreenHelp" class="momFoot">Use spaces. A question mark leaves a score out. A range like −2:1 replaces the ±δ allowance for that row.</p>
        <div class="momActions"><button id="momentScreenDemo" type="button">Five-bin example</button><button id="momentScreenOmit" type="button">Omit score 2</button></div>
        <p class="momFoot" id="momentScreenNote"></p>
      </div>
      <div class="momLedger">
        <div id="momentScreenCount" role="status"></div>
        <div id="momentScreenTable"></div>
        <p id="momentScreenResult"></p>
        <details id="momentScreenDetails"><summary>How the endpoints can occur</summary><div id="momentScreenBins"></div></details>
      </div>
    </div>
    <details class="momNoise"><summary>How accurate do measurements have to be?</summary>
      <p id="momentScreenPrecision"></p>
      <p>For this comparison the readings are cosine sums. In each signed row we average a group of those readings. If a total or a row is uncertain, the table keeps every possible integer count. An actual list of prime neighbors can satisfy extra constraints.</p>
    </details>
    <div class="momProofs"><a href="${file}ScreenSharp.lean">Exact ranges ↗</a> · <a href="${file}ScreenSigns.lean">Example ↗</a> · <a href="${file}ScreenThreshold.lean">Integer threshold ↗</a> · <a href="${file}ScreenMinimax.lean">Real error ↗</a></div>
    <div class="momCircle" id="momentCircle">
      <div>
        <div class="kicker"><i></i> Arbitrarily late intervals · conditional</div>
        <h3>What would prove infinitely many twins?</h3>
        <p>For primes <i>p</i> in (<i>X</i>, 2<i>X</i>], remove neighbors with a prime factor at most (2<i>X</i> + 2)<sup>1/(2m+2)</sup>. Use <i>m</i> = ⌊4 ln ln <i>X</i>⌋ + 1 here. The remaining neighbors have at most 2<i>m</i> + 1 prime factors.</p>
        <p>In bin <i>d</i> + 1 give every neighbor cos(2π<i>ad</i> / (2<i>m</i> + 1)) points. Add up the points for <i>a</i> = 1 through <i>m</i>. Double that sum and divide by (2<i>m</i> + 1)<i>M</i> to get <i>S</i>. Here <i>M</i> is the Hardy–Littlewood prediction.</p>
      </div>
      <div>
        <label>Proposed lower bound for S<input id="momentScreenBound" value="-0.56" spellcheck="false" maxlength="512"></label>
        <div class="momActions"><button type="button" id="momentScreenNear">Try −0.5614</button><button type="button" id="momentScreenFar">Try −0.56</button></div>
        <p id="momentScreenGoal" role="status"></p>
        <p class="momFoot">T/M − S tends to exp(−γ) ≈ 0.561459. Lean verifies the conservative endpoint 0.5614. The lower bound on S is a hypothesis. Editing the example above cannot establish it.</p>
        <a href="${file}ScreenLimit.lean">Limit ↗</a> · <a href="${file}ScreenRule.lean">Threshold ↗</a>
      </div>
    </div>
  </div>
  <div class="momLab" id="momentDivisor">
    <div>
      <div class="kicker"><i></i> Proper divisors · conditional</div>
      <h3>How small must the charge be?</h3>
      <p>Choose one cutoff D between 1 and X<sup>0.49</sup>. Compare a lower bound on the expected contribution from small divisors with an upper bound on the signed charge from the larger ones.</p>
      <div class="momFields">
        <label>Small divisors · lower bound<input id="momentFunds" type="text" spellcheck="false" maxlength="512" placeholder="e.g. 1"></label>
        <label>Signed charge · upper bound<input id="momentBill" type="text" spellcheck="false" maxlength="512" placeholder="e.g. 0.99"></label>
        <label>Twin count to exceed<input id="momentDTarget" type="text" spellcheck="false" maxlength="512" value="0"></label>
        <label>Power j of log X<input id="momentDPower" type="text" inputmode="numeric" maxlength="15" value="0"></label>
      </div>
      <p id="momentDivisorUnits" class="momFoot"></p>
      <div class="momActions"><button id="momentTryDivisor" type="button">Try a 1% difference</button><button id="momentClearDivisor" type="button">Clear</button></div>
    </div>
    <div>
      <h3>Subtract the signed charge</h3>
      <p id="momentDivisorResult" role="status"></p>
      <p>For each prime p in (X, 2X], put n = p + 2. Each divisor D &lt; d &lt; n contributes −μ(d) log(n/d) / log n to the charge. A twin contributes zero. A squared prime factor of d makes μ(d) zero.</p>
      <details class="momWhy"><summary>How to compute the two sums</summary>
        <p>For a squarefree d, μ(d) is +1 for an even number of factors and −1 for an odd number. Start with μ(1) = 1.</p>
        <p>For the first sum use every odd d ≤ D. For every prime start p add μ(d) log(n/d) / [φ(d) log n], whether or not d divides n. Here φ counts the residue classes coprime to d. For the charge use only actual divisors above D.</p>
        <p>At D = 7, the divisors 15, 21 and 35 of 105 give a total charge of −1. For 133 only 19 counts. The charge is log 7 / log 133. <a href="${file}MirrorExample.lean">Checked examples ↗</a></p>
      </details>
      <p class="momFoot">The two bounds would need proof on the same arbitrarily late intervals. This test gives no verdict at a specified finite X.</p>
      <a href="${file}MirrorCharges.lean">Divisor rule ↗</a> · <a href="${file}MirrorUniform.lean">Error bound ↗</a> · <a href="${file}MirrorWorksheet.lean">Threshold ↗</a>
    </div>
  </div>
  <div class="momLab" id="momentSift">
    <div>
      <div class="kicker"><i></i> Smaller factor · units of M</div>
      <h3>Which two-factor misses matter?</h3>
      <p>Write p + 2 = qs for primes q ≤ s. Set Y = 2X + 2. Enter upper bounds for the same intervals, divided by M. Leave unknowns blank.</p>
      <div class="momFields">
        <label>Full · q &gt; Y<sup>1/3</sup><input id="momentSiftFull" type="text" placeholder="e.g. 0.20" maxlength="200"></label>
        <label>Half · Y<sup>1/10</sup> &lt; q ≤ Y<sup>1/3</sup><input id="momentSiftHalf" type="text" placeholder="optional" maxlength="200"></label>
      </div>
      <label class="momSiftTotal">Total in these two groups<input id="momentSiftTotal" type="text" placeholder="e.g. 0.44" maxlength="200"></label>
      <label class="momSiftTotal">Minimum discount in M · optional<input id="momentSiftGain" type="text" placeholder="excluded + half of the half group" maxlength="200"></label>
      <label>Scale a and drop bound in M/L · one per line<textarea id="momentSiftDrops" rows="2" placeholder="e.g. 1/2 0.20" maxlength="36000"></textarea></label>
      <div class="momActions"><button id="momentTrySift" type="button">Try two group bounds</button>
      <button id="momentTryMixed" type="button">Combine a group and a drop</button></div>
      <div class="momActions"><button id="momentCopySift" type="button">Copy drop rows from below</button></div>
    </div>
    <div>
      <div class="kicker"><i></i> Weighted sieve</div>
      <h3>Can these bounds force a pair?</h3>
      <p>Count one point per twin and per full miss, half a point per half miss. Exclude two-factor misses with q ≤ Y<sup>1/10</sup>. All other composites earn zero too. For sufficiently large X, the total is at least <b>0.343248 M</b>.</p>
      <p class="momFoot">A drop bounds the total number of two-factor misses. The discount counts all excluded misses and half of the half group. Enter a lower bound on it only when using a drop.</p>
      <p id="momentSiftResult" role="status"></p>
      <p class="momFoot">These are trial bounds. To prove infinitely many twins, prove the inputs together on arbitrarily large intervals and force a strictly positive count.</p>
      <a href="${file}SiftMinimum.lean">Factor rule ↗</a> · <a href="${file}SiftHull.lean">Optimal use of caps ↗</a> · <a href="${file}SiftFeed.lean">Joint test ↗</a>
    </div>
  </div>
  <div class="momLab" id="momentCross">
    <div>
      <div class="kicker"><i></i> Joint test · scores with optional drops</div>
      <h3>Can two bounds work together?</h3>
      <p>Give one proposed bound per line. Order <i>m</i> and scale <i>a</i> set the score. The deficit limits how far it can fall below zero, in units of M/L. The optional drop bound uses M. All lines must apply to the same intervals.</p>
      <label>Odd order · scale · deficit · optional drop<textarea rows="3" maxlength="68000" id="momentScoreBounds" placeholder="1 1/2 0.03 0.10&#10;1 1/4 0.01 0.02"></textarea></label>
      <div class="momActions"><button id="momentTryScales" type="button">Try two scales</button><button id="momentTryOrders" type="button">Try two orders</button></div>
    </div>
    <div>
      <div class="kicker"><i></i> Conditional count · in units of M/L</div>
      <label>Require more than this many units<input id="momentScoreTarget" type="text" maxlength="200" value="0"></label>
      <p id="momentScoreResult" role="status"></p>
      <p class="momFoot">The model keeps the prime starts and lets the factor counts vary subject to the sieve bounds. Every finite list has a best pair, possibly a single line. You still have to prove the proposed bounds for actual primes.</p>
      <a href="${file}CrossSelect.lean">Why two lines suffice ↗</a> · <a href="${file}CrossDigits.lean">Both examples ↗</a>
    </div>
  </div>
  <div class="momLab" id="momentJoint">
    <div>
      <div class="kicker"><i></i> Joint test · trial upper bounds</div>
      <h3>What if we only have the drops?</h3>
      <p>Each line gives a scale a and an upper bound on the drop in units of M/L. All lines must apply to the same arbitrarily late intervals.</p>
      <label>Scale and upper bound, separated by a space<textarea rows="4" maxlength="35072" id="momentMulti" placeholder="1/4 0.05&#10;1/2 0.12&#10;1 0.50"></textarea></label>
      <button id="momentTryMulti" type="button">Compare three trial bounds</button>
    </div>
    <div>
      <div class="kicker"><i></i> What the combined bounds guarantee</div>
      <p id="momentMultiResult" role="status"></p>
      <p class="momFoot">The model keeps the prime starts and enforces lower bounds on adjacent factor counts. It permits changes to the factor counts. Passing this consistency check does not establish that the trial bounds hold for actual primes.</p>
      <a href="${file}MultiExact.lean">Best single scale ↗</a> · <a href="${file}MultiFeasible.lean">Consistency ↗</a>
    </div>
  </div>
  <div class="momLab"><div><div class="kicker"><i></i> For arbitrarily late intervals · conditional</div>
    <h3>What would the two sieves have to supply?</h3>
    <p id="momentBridge" aria-live="polite"></p>
    <a href="#research">Change the sieve assumptions ↑</a></div>
    <div><p id="momentScale"></p><p id="momentFloor"></p><p class="momFoot">M is the Hardy–Littlewood prediction. Proving even a smaller positive share on arbitrarily late intervals would already establish infinitely many twins. Changing a trial value here proves no distribution estimate.</p></div>
  </div>
  <details class="momMore"><summary>How the bounds work · Lean proofs</summary>
    <p>For odd m, a miss with at most m + 1 factors contributes zero. The largest possible deduction is <i>b</i> = r<sup>m+1</sup> / 2<sup>m(m+1)/2</sup>. For the paper rate, we use the proved ceilings r ≤ ½ for X ≥ 16 and r ≤ 3/10 for X ≥ 256. The rate interval is tightened using powers of 2. For k = ⌊log₂ X⌋, all the starting primes divide the central binomial coefficient, giving kP₀ ≤ 2X for the actual count P₀. Compare this with the count of odd integers and take the smaller ceiling.</p>
    <p>If h is computed from approximate sums, the uncertainty is at most u = δ ∏<sub>j=1,…,m</sub> (2<sup>j</sup>+1)/(2<sup>j</sup>−1). The interval for the integer count T is h − u ≤ T ≤ (h + u + bP)/(1 + b), using a prime count ceiling P. Here P = min(⌊X/2⌋, ⌊2X/k⌋). For even steps we use (h − u − bP)/(1 − b) ≤ T ≤ h + u. We intersect these intervals over every consecutive group of inputs, rescaling r for the first term of each group.</p>
    <p>We also use the sums to bound the number of partners in overlapping ranges of factor counts. At a given step, cancelled partners cannot contribute to the error. Among the remaining partners we compute the smallest deduction consistent with the range bounds and restore it to the odd score. At even steps this amount reduces the upper bound. We use all factor counts through m + 2 for the extra constraints and bound the remaining tail without dropping it. <a href="${file}ChenInterval.lean">Proof ↗</a></p>
    <p>With A = F(t) and B = F(t/2), any feasible count satisfies (A − T)² ≤ 2t(P − T)(B − T). We check this inequality on adjacent inputs using the stated errors.</p>
    <p>For rounded inputs we decrease x and z and increase y by their propagated error before choosing the cancellation. If this leaves no positive increase we retain the direct lower bounds. We never divide by a zero increase.</p>
    <p>At the automatic order and the paper rate, rounding the corrected score to the nearest integer recovers the exact count when the error setting covers every input error and is at most 0.05. This guarantee applies to every integer X ≥ 16.</p>
    <p>On the prediction scale M, set h = m + 1. For odd m from 3 through 127 the asymptotic deduction coefficient is bounded above by 4.04 (1 + 1/h) / (h! · 2<sup>h(h+1)/2</sup>). At m = 1 the separate estimate 0.326 is better. This comparison uses the paper rate only.</p>
    <p>All comparisons use rational arithmetic. Scientific notation and decimal summaries are rounded for display. Point to a number for its fraction. The asymptotic inequalities have no specified starting X.</p>
    <p><a href="${file}LiftCount.lean">Exact recovery ↗</a> &nbsp; <a href="${file}LiftTables.lean">Every partial estimate ↗</a> &nbsp; <a href="${file}LiftSharp.lean">Largest deduction ↗</a> &nbsp; <a href="${file}LiftStable.lean">Error propagation ↗</a> &nbsp; <a href="${file}LiftWorksheet.lean">Sieve comparison ↗</a> &nbsp; <a href="${file}ChenFloor.lean">Fixed-step obstruction ↗</a> &nbsp; <a href="${file}LiftVariance.lean">Consistency ↗</a> &nbsp; <a href="${file}LiftOptimal.lean">Best choice ↗</a> &nbsp; <a href="${file}LiftNoisy.lean">Rounded inputs ↗</a></p>
  </details>`;
function showBridge(z){
  const left=$('momentBridge'),right=$('momentScale');
  if(!z||!z.forecastApplicable) {
    left.textContent=z?.order===0?'This comparison requires at least one step.':z?'The link to the sieve estimates uses the paper rate. Choose 1 / (2 ln ln X) to compare them.':'Correct the inputs above.';
    right.textContent='';$('momentFloor').textContent='';return;
  }
  const j=z.comparisonOrder,s=M.bridge(scenario,j),cost=z.coefficient;
  right.innerHTML=(j===z.order?'For the selected odd order':'For the last available odd order')+' (m = '+j+'), deductions total at most <b>'+form(cost,'up')+' M</b> for all sufficiently large X. The bound holds simultaneously for every order shown. No starting X is known here.';
  $('momentFloor').innerHTML=($('momentOrder').value==='auto')?
    'If we kept the number of steps bounded, the deduction would eventually exceed √X. Automatic mode increases the order as X grows.':
    'Keeping '+j+(j===1?' step':' steps')+' fixed also forces a deduction of at least <b>'+form(z.floorCost,'down')+' M / ln ln X</b> for all sufficiently large X. This eventually exceeds √X.';
  if(s.state==='invalid'){left.textContent='Resolve the worksheet conflict before combining its estimates.';return;}
  const result=s.state==='sufficient'?'The trial lower bound clears this threshold. It still requires proof.':
    s.state==='zero'?'The trial estimates still allow zero pairs.':'The trial is positive but does not clear this threshold.';
  left.innerHTML='Trial minimum ≈ <b>'+form(s.input)+' M</b>. A lower bound above <b>'+form(cost,'up')+' M</b> would suffice for a positive score. '+result;
}
let curr=null,example=false;
function output(){
  const s=text($('momentSums')),out=$('momentOutput');
  out.textContent='';
  if(!curr||!s)return;
  try{
    const z=M.solve({...curr.args,sums:s.split(/[\s,]+/)}),p=z.observations;
    if(p.conflict){out.textContent='No integer count is compatible with those bounds. Check the sums and their error.';return;}
    const a=int(p.minPairs.n),b=int(p.maxPairs.n);
    const extra=p.adaptive?'<br>After '+p.adaptive.order+(p.adaptive.order===1?' step':' steps')+
      ', cancel the '+p.adaptive.cancels.join('- and ')+'-factor misses. This gives <b>T ≥ '+form(p.adaptive.bound,'down')+
      '</b> before integer rounding. '+(p.adaptive.bound.cmp(p.ordinaryLower)>0?'It improves the ordinary lower bound of '+form(p.ordinaryLower,'down')+'.':''):'';

    const c=p.constraints;
    const note=!c.required.n?'':'<br>The sums require at least <b>'+int(c.required.n)+
      '</b> composite '+(c.required.n===1n?'partner':'partners')+' with at most '+c.throughFactors+' factors.'+
      (c.lowerGain.n?' The lower bound rose by '+form(c.lowerGain,'down')+'.':'')+
      (c.upperGain.n?' The upper bound fell by '+form(c.upperGain,'down')+'.':'');
    out.innerHTML=(example?'Polynomial example. ':'If these inputs are accurate, ')+
      '<b>'+(a===b?(a+' '+(a==='1'?'pair':'pairs')):a+' to '+b+' pairs')+'</b>. H<sub>'+z.order+'</sub> ≈ '+form(p.estimate)+
      ' and Z ≈ '+form(p.centred)+'. The range uses all '+p.checks+' estimates and the stated error.'+extra+note;
  }catch(e){out.textContent=e.message;}
}
function refresh() {
  const args={X:text($('momentX')),order:$('momentOrder').value==='auto'?'auto':Number($('momentOrder').value),rate:$('momentRate').value,error:text($('momentError'))};
  let z;
  try{
    z=M.solve(args);curr={z,args};$('momentProblem').hidden=true;
  }catch(e){
    curr=null;$('momentProblem').textContent=e.message;$('momentProblem').hidden=false;
    for(const id of ['momentList','momentWidth','momentMetrics','momentReason','momentOutput','momentRequest'])$(id).textContent='';
    $('momentVerdict').textContent='Check the inputs';showBridge(null);return;
  }
  const m=z.order, plan=z.plan,plural=n=>n===1?'sum':'sums';
  $('momentRequest').textContent=m?'Enter '+z.sums+' values, from F(r) through F(r/2^'+m+').':'Enter F(r).';
  $('momentVerdict').textContent=plan.minimum!==null?'Minimum of '+plan.minimum+' '+plural(plan.minimum):
    plan.sufficient===null?'No guaranteed count at this precision':
    plan.necessary===1?plan.sufficient+' '+plural(plan.sufficient)+(plan.sufficient===1?' suffices':' suffice'):
      plan.necessary+' to '+plan.sufficient+' sums needed';
  $('momentMetrics').innerHTML=[['Sums selected',z.sums],['Steps',m],['Correction ≈',form(z.centreShift)],['Max. error after correction',form(z.radius,'up')]].map(([a,b])=>'<div><span>'+a+'</span><strong>'+b+'</strong></div>').join('');
  const explanation=plan.ambiguous?
    'Two tables with equal totals can fit the same first '+plan.ambiguous+' '+plural(plan.ambiguous)+(plan.witness==='exact'?' exactly.':' within the stated error.')+' One has no twin. The other has one. ':
    'Zero and one twin are both possible without readings. ';
  $('momentReason').innerHTML=explanation+'The comparison covers all factor counts under the population ceiling. The example tables need not be realized by primes.'+
    '<b>'+(z.centredRecovery?'Add the correction and round to the nearest integer.':z.uniqueIfConsistent?'The integer interval below gives the count.':plan.sufficient!=null?'Choose at least '+plan.sufficient+' sums for the guarantee.':'Reduce the error or enter sums to check the remaining range.')+'</b>';
  const picks=[...new Set([1,Math.max(0,z.automatic-2),Math.max(0,z.automatic-1),z.automatic,m,z.signOrder])].sort((a,b)=>a-b);
  $('momentList').innerHTML='<div class="momCol"><span>Steps</span><span>Canceled factor counts</span><span>Max. error</span></div>'+picks.map(i=>{
    const bound=M.amplification(i).mul(z.error).add(z.primeCap.mul(z.rateCap.pow(i+1)).div(q(2).pow(i*(i+1)/2+1)));
    return '<button class="momCol" data-morder="'+i+'" aria-pressed="'+(i===m)+'"><span>'+i+'</span><span>'+(i===0?'None':i===1?'2':'2 – '+(i+1))+'</span><span>'+form(bound,'up')+'</span></button>';
  }).join('');
  const pop=z.primeCap.cmp('1e21')<0?int(z.primeCap.n):form(z.primeCap,'up');
  $('momentWidth').innerHTML='At most '+pop+' prime starts. '+(z.forecastApplicable||z.rate==='paper'?'Use '+z.rateFloor+' ≤ r ≤ '+z.rateCap+'. ':'')+'Error bounds round up. Below 0.5 guarantees the count.';
  showBridge(z);output();
}
function clearSums(){
  example=false;$('momentSums').value='';$('momentDemoNote').hidden=true;$('momentAdaptNote').hidden=true;$('momentCollisionNote').hidden=true;$('momentRangeNote').hidden=true;
}
function order(k){clearSums();$('momentOrder').value=k;refresh();}
$('momentFirst').onclick=()=>order('1');
$('momentAuto').onclick=()=>order('auto');
$('momentReset').onclick=()=>{divisorExample();siftExample();scoreExample('');$('momentMulti').value='';compareScales();$('momentCompScale').value='1/2';$('momentCompDrop').value='';compareComposites();$('momentLateOrder').value='1';$('momentLateScale').value='1/2';$('momentLateTerms').value='10';$('momentLateDrop').value='';$('momentDeficit').value='';$('momentPair').value='0';comparePair();compareDeficit();$('momentX').value='1e12';$('momentRate').value='paper';$('momentError').value='0.05';order('auto');};
$('momentClear').onclick=()=>{clearSums();output();};
const both=M.collision(6,8);
$('momentExamples').innerHTML='<table><thead><tr><th>Factors</th><th>One twin</th><th>No twins</th></tr></thead><tbody>'+
  both.oneTwin.map((v,i)=>'<tr><td>'+(i+1)+'</td><td>'+int(v.n)+'</td><td>'+int(both.zeroTwins[i].n)+'</td></tr>').join('')+'</tbody></table>';
$('momentCollisionDemo').onclick=()=>{
  $('momentX').value='1e12';$('momentRate').value='1/8';$('momentError').value='0';order('5');
  $('momentSums').value=both.sums.map(String).join(' ');example=true;$('momentCollisionNote').hidden=false;
  const panel=$('momentSums').closest('details');panel.open=true;output();
  panel.scrollIntoView({block:'nearest'});
};
$('momentAdaptDemo').onclick=()=>{
  $('momentX').value='524288';$('momentRate').value='1/2';$('momentError').value='0';order('3');
  $('momentSums').value='2049 129 9 1.5';example=true;$('momentAdaptNote').hidden=false;
  const panel=$('momentSums').closest('details');panel.open=true;output();
  panel.scrollIntoView({block:'nearest'});
};
$('momentRangeDemo').onclick=()=>{
  $('momentX').value='1024';$('momentRate').value='1/2';$('momentError').value='0';order('2');
  $('momentSums').value='68 243/8 971/64';example=true;$('momentRangeNote').hidden=false;output();
};
$('momentDemo').onclick=()=>{
  $('momentX').value='1024';$('momentRate').value='1/2';$('momentError').value='0';order('3');
  $('momentSums').value='6 2.75 1.6875 1.296875';example=true;$('momentDemoNote').hidden=false;output();
};
$('momentList').onclick=e=>{const b=e.target.closest('[data-morder]');if(b)order(b.dataset.morder);};
for(const id of ['momentOrder','momentRate','momentX'])$(id).addEventListener('input',()=>{clearSums();refresh();});
$('momentError').addEventListener('input',refresh);
$('momentSums').addEventListener('input',()=>{example=false;$('momentDemoNote').hidden=true;$('momentAdaptNote').hidden=true;$('momentCollisionNote').hidden=true;$('momentRangeNote').hidden=true;output();});
function compareScores(){
  const out=$('momentScoreResult'),raw=text($('momentScoreBounds'));
  if(!raw){
    out.textContent='Set the target to zero to test whether the bounds would force a twin pair on sufficiently late intervals. Try either example. Each line alone allows zero, but together the lines force a positive count.';
    return;
  }
  try{
    const r=M.scoreSweep(raw.split(/\r?\n/),text($('momentScoreTarget'))||'0');
    const row=r.rows[r.best-1],num=(v,d)=>'<span class="momVal" title="'+v.toString()+'">'+fmt(v,12,d)+'</span>';
    const name='Line '+r.best+(r.partner?' with line '+r.partner:' alone');
    const how=!r.partner?'':row.method==='transfer'?'The drop bound on line '+r.partner+' also limits the misses on line '+r.best+'. ':
      'The lower order on line '+r.partner+' controls the first factor count omitted on line '+r.best+'. ';
    const positive=r.clears?'If proved, these bounds would force <b>more than '+num(r.lower,'down')+' M/L</b> twin pairs. ':
      r.status==='outside'?(r.target.n===0n?'A single table with zero twins can satisfy every line. ':'One table meeting every line stays at or below the target. '):
      'The current precision cannot resolve this target. ';
    const pair=r.needsPair?(r.target.n===0n?'Each line alone allows zero twins. ':'No single line clears the target. '):'';
    const choice=r.winner?' gives the strongest guarantee. ':' gives the best verified lower bound. The ranking is unresolved. ';
    out.innerHTML=pair+positive+(r.clears?name+choice+how:'')+
      (r.upper&&r.clears?'<span class="momFoot">No combination can force more than '+num(r.upper,'up')+' M/L in the model.</span>':'');
  }catch(e){out.textContent=e.message;}
}
for(const id of ['momentScoreBounds','momentScoreTarget'])$(id).addEventListener('input',compareScores);
function scoreExample(lines){
  $('momentScoreBounds').value=lines;
  $('momentScoreTarget').value='0';
  compareScores();
}
$('momentTryScales').onclick=()=>scoreExample('1 1/2 0.03 0.10\n1 1/4 0.01 0.02');
$('momentTryOrders').onclick=()=>scoreExample('1 1/2 0.03\n3 1/2 0.00003');
compareScores();
function compareScales(){
  const out=$('momentMultiResult'),raw=text($('momentMulti'));
  if(!raw){
    out.textContent='The strongest individual bound gives the full guarantee in this model. The result covers even a continuous range of scales bounded away from zero. Enter the proposed bounds to check consistency and find the strongest.';
    return;
  }
  try{
    const sweep=M.compositeSweep(raw.split(/\r?\n/));
    if(sweep.status==='impossible'){
      out.textContent='Impossible on arbitrarily late intervals. Below the proved floor on '+(sweep.lines.length===1?'line ':'lines ')+sweep.lines.join(', ')+'. No twin count inferred.';
      return;
    }
    if(sweep.status==='refine-floor'){
      out.textContent='More precision is needed to check whether all bounds are possible. No twin count inferred.';
      return;
    }
    if(sweep.status==='outside'){
      out.textContent='One table with zero twins can satisfy every line simultaneously. A stronger upper bound or a different constraint is needed.';
      return;
    }
    if(!sweep.clears){out.textContent='More precision is needed to decide the sign.';return;}
    const winner=sweep.rows[sweep.best-1];
    const certified='Line '+sweep.best+' (a = '+String(winner.scale)+') ';
    out.innerHTML=certified+(sweep.winner?'is strongest. ':'gives the highest verified lower bound. The exact ranking is unresolved. ')+
      'If proved, the bounds would imply <b>more than '+form(sweep.lower,'down')+' M</b> twin pairs. '+
      (sweep.upper?'No combination of these bounds can force more than '+form(sweep.upper,'up')+' M in the model. ':'')+
      'The trial bounds still need proof.';
  }catch(e){out.textContent=e.message;}
}
$('momentMulti').addEventListener('input',compareScales);
$('momentTryMulti').onclick=()=>{$('momentMulti').value='1/4 0.05\n1/2 0.12\n1 0.50';compareScales();};
compareScales();
// ShapeEquation.net. Render the input rate exactly, even near the strict boundary.
function quarticRule(s){
  const moving=s.mode==='moving', deduction=moving?s.coefficient:s.ppm?.div(1000000);
  const host=$('quarticRule');
  if(deduction==null){host.hidden=true;host.textContent='';return;}
  host.hidden=false;
  const literal=x=>x.cmp(x.round(12))===0?x.str(12).replace(/\.?0+$/,''):'('+x+')';
  const log='ln <i>X</i>';
  const cutoff=moving?'1/(4 + 1/'+(s.r.cmp('1/4')===0?'∜('+log+')':'('+log+')<sup>'+s.r+'</sup>')+')':String(s.cutoff);
  const denom=moving?(s.ratePower.cmp('1/2')===0?'√('+log+')':'('+log+')<sup>'+s.ratePower+'</sup>'):'';
  const cost=moving?'<span class="qtFraction"><span>'+literal(deduction)+'</span><span>'+denom+'</span></span>':literal(deduction);
  host.innerHTML='<div class="qtSum"><span aria-label="Sum">∑</span><small><i>X</i> &lt; <i>p</i> ≤ 2<i>X</i><br><i>p</i> prime</small></div>'+
    '<div class="qtCases"><span>0</span><span>if <i>p</i> + 2 has a prime factor at most (2<i>X</i> + 2)<sup>'+cutoff+'</sup></span>'+
    '<span>1 − '+cost+'</span><span>otherwise, for <b>one or four</b> prime factors of <i>p</i> + 2</span>'+
    '<span>−'+cost+'</span><span>otherwise, for two or three prime factors of <i>p</i> + 2</span></div>'+
    '<span class="qtAsk" aria-label="Is the sum at least zero?">≥ 0 ?</span>';
}
function quarticShow(){
  const compare=$('quarticCompare'),rule=$('quarticRule');
  compare.hidden=true;compare.textContent='';rule.hidden=true;rule.textContent='';
  const moving=$('quarticMode').value==='moving';
  const shape=text($('quarticShape')),guess=text($('quarticGuess'));
  const label=$('quarticLabel'),threshold=$('quarticLimit'),out=$('quarticResult'),budget=$('quarticBudget');
  $('quarticParam').textContent=moving?'Exponent r · 0 < r < 1/3':'Parameter a · 0 < a ≤ 1';
  $('quarticAsk').textContent=moving?'Proposed c in hit rate ≥ c / (ln X)²ʳ':'Proposed minimum hits per million survivors';
  $('quarticExplain').textContent=(moving?'Here a = (ln X)⁻ʳ. ':'')+
    'A hit earns one point before deductions. The proposed rate has to hold for arbitrarily large X. It is unproved.';
  const val=(x,d='down',k=10)=>'<span class="momVal" title="'+x+'">'+fmt(x,k,d)+'</span>';
  const power=x=>'<sup>'+x+'</sup>';
  let s;
  try{
    s=M.quarticTest(moving?{quarticR:shape,quarticC:guess}:{quarticA:shape,quarticPpm:guess});
  } catch(e){
    label.textContent='Check the input';threshold.textContent='';budget.textContent='';out.textContent=e.message;return;
  }
  quarticRule(s);
  if(moving){
    label.textContent='Sufficient coefficient c';
    threshold.textContent='> 0.05556';
    const rate='(ln <i>X</i>)'+power(s.ratePower);
    out.innerHTML=s.status==='target'?'Prove a hit rate of at least <i>c</i> / '+rate+' with any fixed <i>c</i> strictly above the threshold.':
      s.status==='sufficient'?'If proved, this rate would give <b>more than <i>b M</i> / (ln <i>X</i>)'+power(s.payPower)+'</b> twin pairs for any fixed <i>b</i> below '+val(s.limit)+'.':
      'This coefficient leaves zero twins possible under the moving bound. Equality at 0.05556 does not suffice.';
    budget.innerHTML='Proposed rate ≥ '+(s.coefficient===null?'<i>c</i>':val(s.coefficient))+' / '+rate+
      '. Here <i>M</i> is the predicted twin count. The population changes with <i>X</i>.';
  }else{
    const percent=s.targetPpm.cmp(10000)>=0;
    label.textContent=percent?'Sufficient share of pairs kept':'Sufficient hits per million survivors';
    threshold.innerHTML='≥ '+(percent?val(s.targetPpm.div(10000),'up',5)+'%':val(s.targetPpm,'up',8));
    const unit=percent?'%':' per million';
    const rate=(x,k)=>percent?val(x.div(10000),'up',k):val(x,'up',k);
    compare.hidden=false;
    compare.innerHTML='For the same cutoff, the sufficient rate fell from '+rate(s.previousPpm,percent?3:5)+unit+
      ' to '+rate(s.targetPpm,5)+unit+'. That lowers the target by '+val(s.reduction.mul(100),'down',5)+'% (rounded down).';
    out.innerHTML=s.status==='target'?'This is an upper bound on how many hits per million could come from products of four primes.':
      s.status==='sufficient'?s.margin.n===0n?'The exact threshold suffices. The proved upper bound for four-factor hits is strict.':'If proved, this rate would give <b>more than '+val(s.margin,'down',7)+' <i>M</i></b> twin pairs on the same sufficiently large intervals.':
      'This proposed rate leaves zero twins possible. Four-factor hits could account for all the required points.';
    budget.innerHTML=(percent?'Target ≥ '+val(s.targetPpm,'up',8)+' per million. ':'')+'Survivors &gt; '+val(s.floor)+' <i>M</i>. Four-factor hits &lt; '+val(s.four,'up')+' <i>M</i>. <i>M</i> is the predicted twin count. Both displayed rates round up. Equality at the exact target suffices.';
  }
}
function quarticUse(moving,value,screen='0.01'){
  $('quarticMode').value=moving?'moving':'fixed';
  $('quarticShape').value=moving?'1/4':screen;
  $('quarticGuess').value=value;
  quarticShow();
}
$('quarticMode').onchange=()=>quarticUse($('quarticMode').value==='moving','');
$('quarticShape').oninput=()=>{$('quarticGuess').value='';quarticShow();};
$('quarticGuess').oninput=quarticShow;
$('quarticFour').onclick=()=>quarticUse(false,'40000','1');
$('quarticSix').onclick=()=>quarticUse(false,'6');
$('quarticFive').onclick=()=>quarticUse(false,'5');
const handoutExample=()=>quarticUse(true,'0.0556');
$('quarticMove').onclick=handoutExample;
$('quarticNeed').onclick=()=>{$('quarticGuess').value='';quarticShow();};
if(new URLSearchParams(location.search).get('score')==='moving')handoutExample();
else quarticShow();
const fixed=$('momentFixed');
function fixedShow(){
  const m=Number(text($('fixedM'))),value=text($('fixedValue')),mode=$('fixedMode');
  $('fixedSignalMode').disabled=m!==3;
  if(m!==3&&mode.value==='signal')mode.value='parts';
  const parts=mode.value==='parts',signal=mode.value==='signal';
  const lab=$('fixedLabel'),num=$('fixedLimit'),verdict=$('fixedResult'),alt=$('fixedAlt');
  const f=(x,dir)=>'<span class="momVal" title="'+x+'">'+fmt(x,10,dir)+'</span>';
  $('fixedTitle').textContent=m===3?'Can two sums certify a twin pair?':'What would '+(Number.isInteger(m)&&m>1&&m<=512?m+' ':'')+'cosine sums have to show?';
  $('fixedAsk').textContent=parts?(m===3?'Lower bounds for F₁/M, F₂/M, F₃/M':'Lower bounds for F₁/M, F₂/M, …'):signal?'Lower bound on (F₂ + 0.445 F₃) / M':'Assumed lower bound on S';
  $('fixedExplain').textContent=parts?'Separate bounds with spaces. Use ? where you have no estimate. All inputs must hold on the same intervals.':'Use a signed decimal or fraction. This is a proposed bound, still to be proved.';
  let r;
  alt.textContent='';
  try{
    r=M.fixedTest({fixedM:m,...(parts?{fixedParts:value}:signal?{fixedSignal:value}:{fixedTrial:value})});
  }catch(e){
    for(const id of ['fixedLimit','fixedSource','fixedRoot','fixedRule','fixedCost','fixedPoints','fixedProof'])$(id).textContent='';
    $('fixedRoot').textContent='the selected cutoff';
    lab.textContent='Check the input';verdict.textContent=e.message;return;
  }
  $('fixedRoot').innerHTML='(2<i>X</i> + 2)<sup>1/'+r.k+'</sup>';
  const pair=r.pair,short=pair&&(parts||signal);
  $('fixedPoints').innerHTML=short?
    '<b>Skip F₁.</b> Count the prime factors of each survivor <i>p</i> + 2, repeats included. Subtract one to get <i>d</i>. Sum cos(4π<i>d</i>/7) to get F₂ and cos(6π<i>d</i>/7) to get F₃. The two-sum test uses (F₂ + 0.445 F₃) / <i>M</i>.':
    '<b>Score the survivors.</b> Add '+(r.h-1)+' points for each prime neighbor and subtract one for each composite. Divide by '+r.h+'<i>M</i> to get <i>S</i>. The same score can be written as a sum of cosines.';
  const extra=r.method==='linear'?'Linear sieve':'Sieve bands';
  $('fixedSource').innerHTML=short?'Proved for large <i>X</i> · More than 4.39444915 <i>M</i> neighbors survive. Fewer than 1.3113 <i>M</i> have four or five prime factors.':extra+' · More than '+f(r.floor,'down')+' <i>M</i> neighbors survive. This count includes composites.';
  if(parts&&r.next){
    const n=r.next;
    lab.textContent=n.term?'A sufficient bound on F'+(n.term===2?'₂':'₃')+' / M':r.missing===1?'Missing sum divided by M':'Sum of the '+r.missing+' missing bounds';
    num.innerHTML='≥ '+f(n.bound,'up');
    verdict.innerHTML=n.route==='single'?'A bound on F₂ alone would suffice.':n.route==='paired'?'The two-sum test can leave F₁ open.':'This is a sufficient total for the missing bounds in the full score.';
    if(n.route!=='full'&&r.missing===1)alt.innerHTML='Using all three sums instead would require ≥ '+f(r.needed,'up')+' for the missing term.';
    else if(n.route==='full'&&r.missing>1)alt.innerHTML='A common lower bound of '+f(r.perMissing,'up')+' for each missing term would suffice.';
    else if(short&&n.term===2&&n.route==='single')alt.innerHTML='Alternatively, F₂ / M and F₃ / M could each reach '+f(pair.common,'up')+'.';
    verdict.innerHTML+=' The required estimate remains open.';
  }else{
    const path=r.route??(signal?'paired':'full');
    const threshold=path==='paired'?pair.target:path==='single'?pair.alone:r.threshold;
    lab.textContent=path==='paired'?'Sufficient (F₂ + 0.445 F₃) / M':path==='single'?'Sufficient F₂ / M':'Sufficient full score S';
    num.innerHTML='≥ '+f(threshold,'up');
    if(!r.margin)verdict.textContent='Enter a proposed lower bound.';
    else if(r.margin.n<0n)verdict.textContent='This test still allows zero twin pairs.';
    else if(!r.margin.n)verdict.textContent='Equality would suffice. The sieve inequality is strict. The input remains unproved.';
    else verdict.innerHTML='The proposed bounds would imply <b>more than '+f(r.margin,'down')+' <i>M</i> twin pairs</b> on those intervals for large <i>X</i>. The inputs remain unproved.';
    if(short&&r.margin){
      if(path==='paired')alt.innerHTML='The input gives a weighted sum of at least '+f(pair.signal,'down')+'. No estimate for F₁ is needed.';
      if(path==='single')alt.textContent='The bound on F₂ works by itself.';
      if(path!=='full'&&r.fullMargin)alt.innerHTML+=' The full score alone '+(r.fullMargin.n>0n?'gives more than '+f(r.fullMargin,'down')+' <i>M</i>.':r.fullMargin.n<0n?'allows zero.':'guarantees a positive count.');
    }
  }
  $('fixedProof').innerHTML=pair?'For <i>y</i> = F₂ / <i>M</i> and <i>z</i> = F₃ / <i>M</i>, the twin count divided by <i>M</i> exceeds both (<i>y</i> − 0.131521) / 1.22252 and (<i>y</i> + 0.445<i>z</i> + 1.23445) / 2.06845. Also, the larger of F₁ / <i>M</i> and F₃ / <i>M</i> exceeds −0.6191. Neither estimate establishes that the count is positive on its own.':'';
  $('fixedRule').innerHTML='Count the prime factors of each surviving neighbor, including repeats, and subtract one to get <i>d</i>. For each <i>j</i> from 1 to '+m+', sum cos(2π<i>jd</i> / '+r.h+') over those neighbors to get <i>F</i>ⱼ. Then <i>S</i> = 2 Σ<i>F</i>ⱼ / ('+r.h+'<i>M</i>). This identity alone cannot prove a positive count.';
  $('fixedCost').innerHTML='The linear sieve guarantees more than '+f(r.anchor,'down')+' <i>M</i> survivors. '+
    (r.band?'The band calculation gives more than '+f(r.band,'down')+' <i>M</i> using order '+r.r+'. The larger lower bound wins. ':'The band calculation gives no positive alternative here. ')+
    'Among complete odd grids with this normalization, three sums give the largest limiting linear-sieve allowance, 4 ln(3) / 7. Displayed requirements round upward. Hover for the exact fractions.';
}
fixed.addEventListener('input',e=>{
  if(e.target.id==='fixedM'||e.target.id==='fixedMode')$('fixedValue').value='';
  fixedShow();
});
function fixedDemo(m,mode,value){
  $('fixedM').value=m;$('fixedMode').value=mode;$('fixedValue').value=value;fixedShow();
}
$('fixedPair').onclick=()=>fixedDemo(3,'parts','? -0.854 -0.854');
$('fixedSolo').onclick=()=>fixedDemo(3,'parts','? 0.131521 ?');
$('fixedStart').onclick=()=>fixedDemo(3,'score','-0.62');
$('fixedOpen').onclick=()=>fixedDemo(3,'parts','-0.73 -0.73 ?');
$('fixedComplete').onclick=()=>fixedDemo(3,'parts','-0.73 -0.73 -0.73');
$('fixedLong').onclick=()=>fixedDemo(12,'score','-0.58');
fixedShow();
const turn=$('momentTurns');
let turnState=null;
function setTurn(m){
  $('turnM').value=m;
  showTurn(true);
}
function showTurn(reset=false){
  const m=Number(text($('turnM'))),select=$('turnStep'),trial=text($('turnTrial'));
  const plan=$('turnPlan'),detail=$('turnRule'),result=$('turnVerdict');
  const bits=text($('turnBits')),factors=text($('turnFactors'));
  let r;
  try{
    if(!bits)throw Error('Enter the accuracy in bits.');
    r=M.turnTest({turnM:m,turnStep:reset||select.dataset.m!==String(m)?undefined:Number(select.value),
      turnK:text($('turnK')),turnFactors:factors,turnBits:Number(bits),turnTrial:trial});
  }catch(e){
    for(const id of ['turnPoint','turnTable','turnSize','turnProfile','turnPlan','turnVerdict','turnError','turnAngles'])$(id).textContent='';
    detail.textContent=e.message;
    $('turnLower').disabled=$('turnBoth').disabled=$('turnFirst').disabled=$('turnFalse').disabled=true;
    turnState=null;return;
  }
  turnState=r;
  $('turnLower').disabled=$('turnBoth').disabled=$('turnFirst').disabled=$('turnFalse').disabled=false;
  if(reset||select.dataset.m!==String(m)){
    select.innerHTML=r.all.map(t=>'<option value="'+t.step+'">'+t.step+'</option>').join('');
    select.dataset.m=String(m);select.value=String(r.step);
  }
  const a=r.row;
  const point=v=>v.n>0n?'+1':v.n<0n?'−'+a.penalty:'0';
  detail.innerHTML='<b>Give +1</b> for indices divisible by '+a.period+', including zero. For other multiples of '+a.step+' deduct <b>'+a.penalty+'</b>. Give zero for other indices.';
  $('turnSize').textContent=m===1?'one sum':int(m)+' sums';
  $('turnTable').innerHTML='<table><thead><tr><th>Stride</th><th>Deduct</th><th>First composite earning +1</th></tr></thead><tbody>'+
    r.all.map(x=>'<tr'+(x.step===a.step?' aria-current="true"':'')+'><td><button type="button" data-step="'+x.step+
      '" aria-label="Select stride '+x.step+'">'+x.step+'</button></td><td>'+x.penalty+'</td><td>'+int(x.firstReward)+' factors</td></tr>').join('')+'</tbody></table>';
  const cells=a.firstReward<=28?Array.from({length:a.firstReward},(_,i)=>i+1):
    [...new Set([1,2,3,4,5,a.firstPenalty,a.firstReward-1,a.firstReward])].sort((u,v)=>u-v);
  $('turnProfile').innerHTML=cells.map((f,i)=>{
    const v=M.turnPoint(m,a.step,f);
    return (i&&cells[i-1]+1!==f?'<span class="skip">…</span>':'')+
      '<button type="button" data-factor="'+f+'" class="'+(v.n>0n?f===1?'good':'false':v.n<0n?'cost':'neutral')+
      '" title="'+f+' factors, score '+point(v)+'" aria-label="'+f+' factors, score '+point(v)+'">'+f+'</button>';
  }).join('')+'<div>Factor count · <b>prime</b> / <b>deduction</b> / <b>false point</b></div>';
  $('turnPoint').innerHTML='<strong>'+point(r.point)+'</strong> '+(r.factors==='1'?'prime':r.point.n>0n?'false point':r.point.n<0n?'deducted':'ignored');
  const nums=[];
  for(let j=1;2*j<a.period&&nums.length<12;j++)if(j%(a.period/a.step)!==0)nums.push(j);
  $('turnAngles').innerHTML='Use 2π times '+nums.join(', ')+(m>12?', …':'')+' divided by '+a.period+'.';
  plan.innerHTML='<div><b>'+int(r.certify)+'</b> lower bound</div><div><b>'+int(r.measure)+'</b> two-sided</div>'+
    '<p class="momFoot">Error at most 2<sup>−'+r.b+'</sup> + 1 / ln <i>X</i>, in units of <i>M</i>, for sufficiently large <i>X</i>. These are the fewest readings that meet the power term in this bound.</p>';
  result.innerHTML=r.status==='missing'?'Enter a proposed score.':
    r.status==='inconclusive'?'This test needs a lower bound strictly above '+form(r.tolerance,'up')+'.':
    'A proof of this input would force <b>at least one twin pair</b> on arbitrarily late intervals. The margin is at least '+
      form(r.margin,'down')+' minus 1 / ln <i>X</i>. The input is unproved.';
  const err=(t,c)=>t?'0':form(c,'up')+' + 1 / ln <i>X</i>';
  $('turnError').innerHTML='With <i>m</i> = '+int(m)+' and <i>q</i> = '+a.step+
    ', the score can overcount by at most <b>'+err(a.overAbsent,a.over)+'</b> and undercount by at most <b>'+
    (a.underAbsent?'0':form(a.under,'up')+' + ('+a.penalty+') / ln <i>X</i>')+'</b> for sufficiently late intervals.';
}
turn.addEventListener('input',e=>showTurn(e.target.id==='turnM'));
turn.addEventListener('click',e=>{
  const hit=e.target.closest('button');
  if(!hit)return;
  if(hit.id==='turnDemo'){
    $('turnFactors').value='25';$('turnK').value='1048576';$('turnBits').value='10';
    $('turnTrial').value='1/500';setTurn(6);return;
  }
  if(!turnState)return;
  if(hit.id==='turnLower'||hit.id==='turnBoth'){
    const n=hit.id==='turnLower'?turnState.certify:turnState.measure;
    $('turnFactors').value=4*n+1;setTurn(n);return;
  }
  if(hit.dataset.step)$('turnStep').value=hit.dataset.step;
  else if(hit.dataset.factor)$('turnFactors').value=hit.dataset.factor;
  else if(hit.id==='turnFirst')$('turnFactors').value=turnState.row.firstPenalty;
  else if(hit.id==='turnFalse')$('turnFactors').value=turnState.row.firstReward;
  else return;
  showTurn();
  if(hit.dataset.step)turn.querySelector('button[data-step="'+hit.dataset.step+'"]').focus({preventScroll:true});
  if(hit.dataset.factor)turn.querySelector('button[data-factor="'+hit.dataset.factor+'"]').focus({preventScroll:true});
});
showTurn(true);
const screenFields=['M','Total','Eta','Error','Rows'].map(n=>$('momentScreen'+n));
function showScreen(){
  const result=$('momentScreenCount'),table=$('momentScreenTable'),detail=$('momentScreenDetails');
  const note=$('momentScreenNote'),precision=$('momentScreenPrecision'),explain=$('momentScreenResult');
  const nx=x=>String(x).replace('-','−');
  const span=b=>!b?'∅':b.lo.cmp(b.hi)>0?'∅':b.lo.cmp(b.hi)===0?nx(b.lo):nx(b.lo)+' to '+nx(b.hi);
  const [m,total,eta,delta,rows]=screenFields.map(text);
  table.textContent='';explain.textContent='';note.textContent='';precision.textContent='';detail.hidden=true;
  try{
    const r=M.screenTest({screenM:Number(m),screenTotal:total,screenEta:eta,screenError:delta,screenRows:rows});
    if(r.status==='missing'){result.textContent='Enter the total number of survivors.';return;}
    note.textContent=(m==='2'&&total==='14'&&eta==='0'&&delta==='0'&&rows==='-2 0 -1')?
      'Constructed example. The first row keeps bins 1, 3 and 5. The second keeps 1 and 5. The last keeps only 1.':
      'Trial histogram. These inputs describe possible groups of neighbors, without assuming they occur in a prime interval.';
    const tr=(l,b,t)=>'<tr><td>'+l+'</td><td>'+b+'</td><td>'+t+'</td></tr>';
    table.innerHTML='<table><thead><tr><th>Step</th><th>Signed score</th><th>Left in play</th></tr></thead><tbody>'+
      tr('Start','—',span(r.initial))+r.rows.map(s=>tr(s.row,s.missing?'Any':span(s.band),span(s.range))).join('')+'</tbody></table>';
    result.innerHTML=r.range?'<small>Possible first-bin count</small><strong>'+span(r.range)+'</strong>':'<strong>Inconsistent</strong>';
    if(!r.range){
      explain.textContent=r.conflict?'No integer count fits through step '+r.conflict+'.':'There is no integer in the range for the total.';
    }else{
      explain.textContent=r.status==='zero'?'Every compatible histogram has zero in the first bin.':
        r.status==='undetermined'?'Both zero and a positive first bin are possible.':
        r.essential.length?(r.essential.length===1?'Row '+r.essential[0]+' rules out zero with the other inputs.':r.essential.length===r.stages?'Removing any one score makes zero possible.':'Zero becomes possible if you remove any one of these rows — '+r.essential.join(', ')+'.'):
        'Every compatible histogram has a positive first bin.';
      const bins=(label,v)=>'<p><b>'+label+'</b> · '+v.bins.map(b=>nx(b.count)+' in bin '+b.factors).join(', ')+'.</p>';
      detail.hidden=false;
      $('momentScreenBins').innerHTML=(r.range.lo.cmp(r.range.hi)?bins('Minimum',r.least)+bins('Maximum',r.most):bins('One way',r.least))+
        '<p>All unlisted bins are empty. These examples certify the endpoints in the histogram model.</p>';
    }
    precision.innerHTML=(r.minimaxReal?'For nonnegative <b>real</b> bin sizes, '+r.m+' cosine sums and the total give the smallest possible worst-case error of <b>'+nx(r.minimaxReal)+'</b> in the first bin. ':
      'The sharp real-valued error formula applies when η ≤ δ. ')+
      (r.integerUniform===null?'For <b>integer</b> bins with a known positive total, error below one per cosine sum guarantees exact recovery.':
      r.integerUniform?'For <b>integer</b> bins the exact total and errors this small guarantee exact recovery with all '+r.stages+' signed rows.':
      'At this error a single count can be ambiguous even with every cosine sum. Particular inputs may still force it.');
  }catch(e){result.textContent=e.message}
}
function setScreen(rows){
  ['2','14','0','0',rows].forEach((v,i)=>screenFields[i].value=v);showScreen();
}
function showCircle(){
  const out=$('momentScreenGoal');
  try{
    const r=M.circleTest(text($('momentScreenBound')));
    out.innerHTML=r.status==='missing'?'Enter a lower bound on the normalized cosine sum.':
      r.status==='inconclusive'?'This falls below the certified cutoff. The test is inconclusive.':
      'If this holds on arbitrarily late intervals, then sufficiently late ones meeting it contain '+
        (r.margin.n?'<b>more than '+form(r.margin,'down')+' M twin pairs.</b>':'<b>at least one twin pair.</b>')+
        ' That would prove the conjecture.';
  }catch(e){out.textContent=e.message}
}
screenFields.forEach(el=>el.addEventListener('input',showScreen));
$('momentScreenBound').addEventListener('input',showCircle);
$('momentScreenDemo').onclick=()=>setScreen('-2 0 -1');
$('momentScreenOmit').onclick=()=>setScreen('-2 ? -1');
$('momentScreenNear').onclick=()=>{$('momentScreenBound').value='-0.5614';showCircle()};
$('momentScreenFar').onclick=()=>{$('momentScreenBound').value='-0.56';showCircle()};
showScreen();showCircle();
const divisorInputs=['momentFunds','momentBill','momentDTarget','momentDPower'].map($);
function compareDivisors(){
  const out=$('momentDivisorResult'),units=$('momentDivisorUnits');
  try{
    const [f,c,t,p]=divisorInputs.map(text);
    if(!/^\d+$/.test(p))throw Error('Use a nonnegative integer for the power of log X.');
    const r=M.divisorTest(f,c,t||'0',Number(p));
    const unit=r.logPower?'M / (log X)<sup>'+r.logPower+'</sup>':'M';
    units.innerHTML='All three quantities are in units of '+unit+'. You may subtract the same baseline from the two divisor sums.';
    const exact=x=>{
      const a=x.round(10);
      return '<strong class="momExact">'+(a.cmp(x)===0?x.str(10).replace(/\.?0+$/,''):String(x).replace('-','−'))+'</strong>';
    };
    const rule=r.threshold!=null?'The charge ceiling must be strictly below '+exact(r.threshold)+'. ':
      r.requiredFunds!=null?'The lower bound must be strictly above '+exact(r.requiredFunds)+'. ':
      'Enter either divisor bound to see the requirement for the other. ';
    let details='';
    if(r.status!=='missing'){
      details='The difference is '+exact(r.margin)+'. ';
      if(r.clears)details+='This would give more than '+exact(r.target)+' × '+unit+' twin pairs on sufficiently late intervals meeting these bounds.';
      else if(r.status==='boundary')details+='Equality leaves room for the error. The strict target does not follow.';
      else details+='The difference falls short of the requested count by '+exact(r.slack.mul(-1))+' units.';
      if(!r.clears&&r.positive)details+=' A smaller positive target below the difference would work.';
    }
    out.innerHTML=rule+details;
  }catch(e){units.textContent='';out.textContent=e.message}
}
function divisorExample(f='',c='',t='0',j='0'){
  [f,c,t,j].forEach((v,i)=>divisorInputs[i].value=v);compareDivisors();
}
divisorInputs.forEach(el=>el.addEventListener('input',compareDivisors));
$('momentTryDivisor').onclick=()=>divisorExample('1','0.99','0.0099');
$('momentClearDivisor').onclick=()=>divisorExample();
compareDivisors();
const siftInputs=['momentSiftFull','momentSiftHalf','momentSiftTotal','momentSiftGain','momentSiftDrops'].map($);
function compareSift(){
  const out=$('momentSiftResult');
  try {
    const [b,u,n,g,lines]=siftInputs.map(el=>text(el)||null);
    if(g!=null&&!lines){out.textContent='A lower bound on the discount needs an upper bound on the drop. Add a drop row or leave the discount blank.';return;}
    const r=M.siftTest(b,u,n,lines?.split(/\r?\n/).filter(l=>l.trim()),g);
    if(r.status==='incomplete'){
      out.textContent='Enter a total, both group bounds or a drop. A single group bound can help when combined with the drop.';return;
    }
    if(r.status==='impossible'){
      out.textContent=r.reason==='discount'?'Impossible. The discount would be at least as large as the strict upper bound on all two-factor misses.':'Impossible. At least one drop lies below the proved floor for large intervals.';return;
    }
    if(r.status==='refine-floor'){
      out.textContent='The comparison with the minimum possible drop needs tighter numerical bounds.';return;
    }
    const label={total:'the total alone',groups:'the two groups separately',overlap:'the total and full bounds',drop:'the drop alone',discount:'the drop and discount',mixed:'the drop and full bound'};
    const show=(x,dir)=>'<b title="'+x.toString()+'">'+fmt(x,13,dir)+' M</b>';
    const charge='The possible charge is '+(r.strict?'below ':'at most ')+show(r.cap,'up')+' using '+label[r.active[0]]+'. ';
    const detail=r.clears?'This would force '+(r.strict?'more than ':'at least ')+show(r.lower,'down')+' twin pairs.':
      r.margin.n===0n?'Equality still allows <b>zero twins</b> in the count model.':
      'These caps still allow <b>zero twins</b> in the reduced count model.';
    const why=r.budget?'Drop row '+r.line+' limits all two-factor misses to less than '+show(r.budget,'up')+'.<br>':'';
    const sample=r.witness?'<br>One compatible table, in units of M, rounded to six places<br>Full '+form(r.witness.full)+' · Half '+form(r.witness.half)+' · Excluded '+form(r.witness.excluded)+'.':'';
    out.innerHTML=why+charge+detail+sample;
  }catch(e){out.textContent=e.message;}
}
function siftExample(b='',u='',n='',g='',d=''){
  [b,u,n,g,d].forEach((v,i)=>siftInputs[i].value=v);compareSift();
}
siftInputs.forEach(el=>el.addEventListener('input',compareSift));
$('momentTrySift').onclick=()=>siftExample('0.20','','0.44');
$('momentTryMixed').onclick=()=>siftExample('0.20','','','','1/2 0.20');
$('momentCopySift').onclick=()=>{
  const rows=text($('momentMulti'));
  if(!rows){$('momentSiftResult').textContent='First enter one or more drop bounds in the comparison below.';return;}
  $('momentSiftDrops').value=rows;compareSift();
};
compareSift();

function compareComposites(){
  const out=$('momentCompResult');
  try{
    const y=M.compositeTest(text($('momentCompDrop'))||null,$('momentCompScale').value);
    const num=v=>'<span class="momVal" title="'+v.toString()+'">'+fmt(v,12,'down')+'</span>';
    const intro='The drop eventually exceeds <b>'+num(y.floor)+' M/L</b>. An upper bound of <b>'+
      num(y.threshold)+' M/L</b> on arbitrarily late intervals would suffice for infinitely many twins. ';
    const why=!y.status?'':y.status==='impossible'?'This upper bound is impossible on arbitrarily late intervals.':
      y.clears?'If proved, this would give <b>more than '+num(y.margin)+' M</b> twin pairs. The upper bound is a trial.':
      y.status==='outside'?'This upper bound is too large for this test.':
      'The two rational approximations do not settle this comparison. Use more terms in the local calculator.';
    out.innerHTML=intro+why;
  }catch(e){out.textContent=e.message;}
}
for(const id of ['momentCompScale','momentCompDrop'])$(id).addEventListener('input',compareComposites);
$('momentTryComp').onclick=()=>{
  $('momentCompScale').value='1/2';$('momentCompDrop').value='0.12';compareComposites();
};
compareComposites();
function compareDeficit(){
  const m=Number($('momentLateOrder').value),out=$('momentLateResult');
  try{
    const v=M.lateTest(m,text($('momentDeficit'))||null,Number($('momentLateTerms').value),$('momentLateScale').value,text($('momentLateDrop'))||null);
    const price=(q,d)=>'<span class="momVal" title="'+q.toString()+'">'+fmt(q,12,d)+'</span>';
    const lo=price(v.threshold,'down'),hi=v.ceiling&&price(v.ceiling,'up');
    const definition=m===1?'F(r) − F(r/2)':'[H<sub>'+(m-1)+'</sub>(r) − H<sub>'+(m-1)+'</sub>(r/2)] / (2<sup>'+m+'</sup> − 1)';
    $('momentDropBasis').innerHTML='Drop = '+definition+'. A bound below '+price(v.switchAt,'down')+' M can help. Both bounds must hold on the same arbitrarily late intervals.';
    const why=v.method==='paired'?'The second score adds '+price(v.saving,'down')+' M/L to the first bound. ':
      v.drop?'The first score is at least as good at this drop bound. ':'Using the first score alone. ';
    const intro=why+'Add back <b>'+lo+' M/L</b> to H<sub>'+m+'</sub>. ';
    const precision=hi?'The full coefficient lies above '+lo+' and at or below '+hi+'.':
      'Include more bounds to get an upper limit on this coefficient.';
    const result=!v.margin?'A nonnegative corrected score on arbitrarily late intervals would prove infinitely many twins.':
      v.clears?(v.margin.n?'This trial would give <b>more than '+form(v.margin,'down')+' M/L pairs</b>.':
        'Equality with a partial sum suffices. The omitted terms are positive.')+' The trial bound still needs proof.':
      v.status==='outside'?'The test is inconclusive. A comparison table with zero twins can satisfy '+(v.drop?'both trial bounds':'this trial bound')+' and every fixed adjacent-count bound. Real factorizations may impose more conditions.':
      v.terms<64?'The current precision leaves this trial open. Include more bounds.':
      'The trial is still inside the error interval after 64 bounds.';
    out.innerHTML=intro+result+' <span class="momFoot">'+precision+'</span>';
  }catch(e){$('momentDropBasis').textContent='';out.textContent=e.message;}
}
$('momentTryBoth').onclick=()=>{
  $('momentLateOrder').value='1';$('momentLateScale').value='1/2';$('momentLateTerms').value='10';
  $('momentDeficit').value='0.03';$('momentLateDrop').value='0.04';compareDeficit();
};
function comparePair(){
  const {k,factors,coefficient}=M.adjacent(Number($('momentPair').value));
  const scale=k===0?' M':k===1?' M L':' M L<sup>'+k+'</sup>';
  $('momentPairResult').innerHTML='At least <b>'+form(coefficient,'down')+scale+
    '</b> prime starts have a partner with '+factors.join(' or ')+' factors, counting repeats. '+
    (k===0?'Every one of these partners could still be a product of two primes.':
      'The combined count limits the error left after cancelling the lower factor counts.');
}
for(const id of ['momentLateOrder','momentDeficit','momentLateScale','momentLateTerms','momentLateDrop'])$(id).addEventListener('input',compareDeficit);
$('momentPair').addEventListener('input',comparePair);
compareDeficit();comparePair();
globalThis.TwinMomentUI={update(z){scenario=z;showBridge(curr?.z);}};
refresh();
})();

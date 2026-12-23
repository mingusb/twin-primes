#!/usr/bin/env bash
# Independent upstream pin for the analytic estimates. See README.md.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
rev=9d4c3a4010d42aedd9e7231bf94386019cfffccc
dir="${GOLDBACH_DIR:-${XDG_CACHE_HOME:-$HOME/.cache}/twin-primes/goldbach-$rev}"
if [[ ! -d "$dir" ]]; then
  git clone --no-checkout --filter=blob:none https://github.com/subfish-zhou/goldbach-lean.git "$dir"
  git -C "$dir" checkout --detach "$rev"
fi
cd "$dir"
[[ $(git rev-parse HEAD) == "$rev" ]] || { echo 'Wrong upstream revision' >&2; exit 1; }
git diff --quiet HEAD -- lakefile.toml lean-toolchain lake-manifest.json MathlibNt AnalyticNumberTheory PrimeNumberTheoremAnd || {
  echo 'Modified upstream sources' >&2; exit 1;
}
unset LEAN_PATH LEAN_SRC_PATH
lean --version | grep -F 'version 4.33.0-rc1,'
compiler="$(lean --print-prefix)/bin/lean"
lake build +MathlibNt.Wu2004MeanValue.PrimeCenteredDistribution:olean \
  +MathlibNt.SieveTheory.Selberg.Liu.LiuSelbergDenominatorAsymptotic:olean \
  +MathlibNt.SieveTheory.Arithmetic.MertensTheorem:olean \
  +MathlibNt.AnalyticNumberTheory.BombieriVinogradov.Bombieri1965Richert418Unconditional:olean \
  +MathlibNt.SieveTheory.LiLiuGoldbachOrdinaryLowerDensity:olean
if [[ ${WITH_MOMENTS:-0} == 1 ]]; then
  lake build +MathlibNt.SieveTheory.JurkatRichert1965Section13HatSource:olean \
    +MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiUpperRosserDensityEndpointDirect:olean
fi
lp="$(lake env python3 -c 'import os;print(os.pathsep.join(os.path.abspath(p) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p))')"
work="$(mktemp -d)"
trap 'rm -rf -- "$work"' EXIT
mkdir "$work/Strip"
cd "$here"
export LEAN_PATH="$work:$lp"
for name in Spec Region Mass Scale Ranges Primes Residue Square Theorem \
  Packet PacketSieve TripleSpec TripleRegion TripleIntegral TripleUniform TripleMass TripleTheorem TripleSub TripleSeries \
  SurvivorSpec SurvivorAP SurvivorRosser SurvivorSupport SurvivorWeights SurvivorBound \
  JointSpec JointCount Joint \
  SurvivorBarrier SurvivorFirstLoss SurvivorMertens SurvivorCeiling SurvivorObstruction \
  SurvivorModel SurvivorScale SurvivorPrimes SurvivorFactor SurvivorMain SurvivorDepth \
  SurvivorClaim SurvivorComparison SurvivorWindow LevelOpt LevelPrices LevelSweep LevelSpec LevelClaim; do
  echo "Checking Strip.$name"
  "$compiler" -DwarningAsError=true -j2 -o "$work/Strip/$name.olean" "Strip/$name.lean"
done
paper="$here/../../paper"
"$compiler" -DwarningAsError=true -j2 -R "$paper" "$paper/PaperCitations433.lean" >"$work/citations.log" || {
  cat "$work/citations.log" >&2
  exit 1
}
grep '^cited|Strip\.' "$paper/citations.txt" >"$work/expected.txt"
grep '^cited|' "$work/citations.log" >"$work/emitted.txt"
cmp "$work/expected.txt" "$work/emitted.txt"
echo "Checked $(wc -l < "$work/emitted.txt") Lean 4.33 paper citations."
if [[ ${WITH_MOMENTS:-0} == 1 ]]; then
  python3 -B "$here/../../research/gap-two/replay.py" --compiler "$compiler" --work "$work/moments"
fi

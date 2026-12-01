module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Challenge Statement — Erdős Problem #542 (`1 + o(1)` Conjecture & Effective Rate)

For `n : ℕ`, a subset `A ⊆ {1, …, n}` is LCM-free (`Erdos542.IsLcmFree n A`) if `n < Nat.lcm a b`
for all distinct `a, b ∈ A` (matching `FormalConjectures/ErdosProblems/542.lean:44–45`). In 1973,
Erdős (`erdos_542.variants.one_add_little_o`) asked whether `∑ a ∈ A, (1 : ℝ) / a ≤ 1 + o(1)` as
`n → ∞`.

Below are the two pure-kernel Layer-1 headline theorems (proved in `Erdos542/Closure.lean` using
strictly `[propext, Classical.choice, Quot.sound]`, zero `native_decide`, zero external analytic
bounds): conditioned on the self-contained, table-free, total structurally-recursive exact
`Nat`/`Int` boolean checker `Erdos542.Cert.allCertsValid = true`, every LCM-free `A ⊆ {1, …, n}`
satisfies `∑ a ∈ A, (1 : ℝ) / a ≤ 1 + o(1)` and explicitly `1 + (3/2) / (log (log n)) ^ (13/10)`
for all `n ≥ 16` (and `1 + (1/100) / (log (log n)) ^ (13/10)` for all `n ≥ ⌈exp 1_015_000_000⌉₊`).
The finite computation `Erdos542.Cert.allCertsValid = true` is discharged via a single isolated
`native_decide` in `Erdos542.lean` (yielding unconditional `Erdos542.erdos_542.variants.one_add_little_o`
and `Erdos542.erdos_542_effective`) and independently verified in `scripts/verify_cert_exact.cpp`.
-/

namespace Erdos542.Cert

/-! ### Shared exact integer primitives -/

/-- In-place linear addition `arr[idx] += v` (no closure allocation; identity if out of bounds). -/
@[inline] def addAtNat (arr : Array Nat) (idx v : Nat) : Array Nat :=
  if h : idx < arr.size then arr.set idx (arr[idx] + v) else arr

/-- In-place linear addition `arr[idx] += v` on `Array Int` (no closure allocation). -/
@[inline] def addAtInt (arr : Array Int) (idx : Nat) (v : Int) : Array Int :=
  if h : idx < arr.size then arr.set idx (arr[idx] + v) else arr

/-- Exact ceiling division `⌈a / b⌉` on natural numbers (for `b > 0`). -/
def ceilDiv (a b : Nat) : Nat :=
  (a + b - 1) / b

/-- Exact floor division of an integer by a positive natural number (as `Int.fdiv`). -/
def intFloorDiv (a : Int) (b : Nat) : Int :=
  a.fdiv (Int.ofNat b)

/-- Exact ceiling division of an integer by a positive natural number. -/
def intCeilDiv (a : Int) (b : Nat) : Int :=
  -((-a).fdiv (Int.ofNat b))

/-- Adaptive truncation order for `log ((q + 1) / q)` Taylor enclosures. -/
def tmaxOf (q : Nat) : Nat :=
  if 50000 < q then 1
  else if 500 < q then 2
  else if 30 < q then 4
  else 8

/-- Tail-recursive accumulator for `logStepLo`: sums `⌊num / ((2t + 1) * z^(2t + 1))⌋` for
`t = idx, …, idx + rem`. -/
def logStepLoLoop (num z2 : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, idx, zp, acc => acc + num / ((2 * idx + 1) * zp)
  | rem + 1, idx, zp, acc =>
    let term := num / ((2 * idx + 1) * zp)
    logStepLoLoop num z2 rem (idx + 1) (zp * z2) (acc + term)

/-- Certified integer lower bound `logStepLo q S ≤ S * log ((q + 1) / q)` for `q ≥ 1`. -/
def logStepLo (q S : Nat) : Nat :=
  let z := 2 * q + 1
  logStepLoLoop (2 * S) (z * z) (tmaxOf q) 0 z 0

/-- Tail-recursive accumulator for `logStepHi`: sums `⌈num / ((2t + 1) * z^(2t + 1))⌉` for
`t = idx, …, idx + rem`, plus tail `⌈num / ((2*tm + 3) * z^(2*tm + 1) * (z^2 - 1))⌉`. -/
def logStepHiLoop (num z2 : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, idx, zp, acc =>
    let acc' := acc + ceilDiv num ((2 * idx + 1) * zp)
    acc' + ceilDiv num ((2 * idx + 3) * zp * (z2 - 1))
  | rem + 1, idx, zp, acc =>
    let term := ceilDiv num ((2 * idx + 1) * zp)
    logStepHiLoop num z2 rem (idx + 1) (zp * z2) (acc + term)

/-- Certified integer upper bound `S * log ((q + 1) / q) ≤ logStepHi q S` for `q ≥ 1`. -/
def logStepHi (q S : Nat) : Nat :=
  let z := 2 * q + 1
  logStepHiLoop (2 * S) (z * z) (tmaxOf q) 0 z 0

/-- Tail-recursive accumulator for `exp7Lo`: truncated degree-7 Taylor sum of `S * exp(r/S)`. -/
def exp7LoLoop (r S : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, sum => sum
  | rem + 1, k, term, sum =>
    let term' := (term * r) / (S * k)
    exp7LoLoop r S rem (k + 1) term' (sum + term')

/-- Certified integer lower bound `exp7Lo r S ≤ S * exp (r / S)` for `S ≥ 1`. -/
def exp7Lo (r S : Nat) : Nat :=
  exp7LoLoop r S 7 1 S S

/-- Tail-recursive accumulator for `exp7Hi`: degree-7 ceiling Taylor sum plus `2 * t_8`. -/
def exp7HiLoop (r S : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, term, sum => sum + 2 * ceilDiv (term * r) (S * 8)
  | rem + 1, k, term, sum =>
    let term' := ceilDiv (term * r) (S * k)
    exp7HiLoop r S rem (k + 1) term' (sum + term')

/-- Certified integer upper bound `S * exp (r / S) ≤ exp7Hi r S` for `S ≥ 1` and `4 * r ≤ 3 * S`. -/
def exp7Hi (r S : Nat) : Nat :=
  exp7HiLoop r S 7 1 S S

/-! ### Part 1: `checkDiamondErdos` (one-shot running-max Diamond–Erdős Chebyshev checker) -/

/-- Flip `mu[k]` and clear `isp[k]` along multiples `k = cur, cur + step, … ≤ M`. -/
def sieveMuFlip (step : Nat) : Nat → Nat → Array Int → Array Bool → Array Int × Array Bool
  | 0, _, mu, isp => (mu, isp)
  | rem + 1, cur, mu, isp =>
    let mu' := mu.modify cur (fun x => -x)
    let isp' := isp.setIfInBounds cur false
    sieveMuFlip step rem (cur + step) mu' isp'

/-- Zero `mu[k]` along square multiples `k = cur, cur + p2, … ≤ M`. -/
def sieveMuZero (p2 : Nat) : Nat → Nat → Array Int → Array Int
  | 0, _, mu => mu
  | rem + 1, cur, mu =>
    sieveMuZero p2 rem (cur + p2) (mu.setIfInBounds cur 0)

/-- Outer loop computing the Möbius array `mu[0..M]` (with values in `{-1, 0, 1}`). -/
def buildMuLoop (M : Nat) : Nat → Nat → Array Int → Array Bool → Array Int
  | 0, _, mu, _ => mu
  | rem + 1, p, mu, isp =>
    if isp.getD p false then
      let cnt1 := (M - p) / p + 1
      let (mu1, isp1) := sieveMuFlip p cnt1 p mu isp
      let p2 := p * p
      let mu2 := if p2 ≤ M then sieveMuZero p2 ((M - p2) / p2 + 1) p2 mu1 else mu1
      buildMuLoop M rem (p + 1) mu2 isp1
    else
      buildMuLoop M rem (p + 1) mu isp

/-- Build `mu[0..M]` (values in `{-1, 0, 1}`). -/
def buildMu (M : Nat) : Array Int :=
  buildMuLoop M (M - 1) 2 (Array.replicate (M + 1) 1) (Array.replicate (M + 1) true)

/-- Accumulate `(sLo, sHi, cntPos, cntNeg)` on `1..M - 1` and verify `mu[d] ∈ {-1, 0, 1}`. -/
def accumMuHarm (mu : Array Int) (s2 : Nat) :
    Nat → Nat → Int → Int → Nat → Nat → Option (Int × Int × Nat × Nat)
  | 0, _, sLo, sHi, cp, cn => some (sLo, sHi, cp, cn)
  | rem + 1, d, sLo, sHi, cp, cn =>
    let md := mu.getD d 0
    if md == 1 then
      let fl : Int := Int.ofNat (s2 / d)
      let cl : Int := Int.ofNat (ceilDiv s2 d)
      accumMuHarm mu s2 rem (d + 1) (sLo + fl) (sHi + cl) (cp + 1) cn
    else if md == -1 then
      let fl : Int := Int.ofNat (s2 / d)
      let cl : Int := Int.ofNat (ceilDiv s2 d)
      accumMuHarm mu s2 rem (d + 1) (sLo - cl) (sHi - fl) cp (cn + 1)
    else if md == 0 then
      accumMuHarm mu s2 rem (d + 1) sLo sHi cp cn
    else
      none

/-- Accumulate `(c0Lo, c0Hi, logLo, logHi)` over `d = 2, …, M - 1`, ending with `(logLo, logHi)`
enclosing `S * log M`. -/
def accumC0Loop (mu : Array Int) (S : Nat) :
    Nat → Nat → Nat → Nat → Int → Int → Int × Int × Nat × Nat
  | 0, _, llo, lhi, c0Lo, c0Hi => (c0Lo, c0Hi, llo, lhi)
  | rem + 1, d, llo, lhi, c0Lo, c0Hi =>
    let llo' := llo + logStepLo (d - 1) S
    let lhi' := lhi + logStepHi (d - 1) S
    let md := mu.getD d 0
    let (c0Lo', c0Hi') :=
      if md == 1 then
        (c0Lo - Int.ofNat (ceilDiv lhi' d), c0Hi - Int.ofNat (llo' / d))
      else if md == -1 then
        (c0Lo + Int.ofNat (llo' / d), c0Hi + Int.ofNat (ceilDiv lhi' d))
      else
        (c0Lo, c0Hi)
    accumC0Loop mu S rem (d + 1) llo' lhi' c0Lo' c0Hi'

/-- Add `md` to `delta[cur], delta[cur + d], …` for `rem` steps. -/
def scatterDivLoop (d : Nat) (md : Int) : Nat → Nat → Array Int → Array Int
  | 0, _, delta => delta
  | rem + 1, cur, delta =>
    scatterDivLoop d md rem (cur + d) (addAtInt delta cur md)

/-- Build `delta[0..mcap]` with `delta[m] = ∑_{1 ≤ d < M, d ∣ m} mu[d]` for `1 ≤ m ≤ mcap`. -/
def buildDeltaLoop (mu : Array Int) (mcap : Nat) : Nat → Nat → Array Int → Array Int
  | 0, _, delta => delta
  | rem + 1, d, delta =>
    let md := mu.getD d 0
    let delta' :=
      if md == 0 then delta
      else if d ≤ mcap then scatterDivLoop d md ((mcap - d) / d + 1) d delta
      else delta
    buildDeltaLoop mu mcap rem (d + 1) delta'

/-- Sweep `m = 1, …, mcap`, verifying `H(m) = 1` for `1 ≤ m < M` and accumulating running extrema
`(cMin, cMax)` (scaled by `S`) and ceiling-rounded weights `(wmHi, wpHi)` for `M ≤ m ≤ mcap`. -/
def sweepDELoop (delta : Array Int) (M : Nat) (S aMLo aMHi : Int) :
    Nat → Nat → Int → Int → Int → Nat → Nat → Option (Int × Int × Nat × Nat)
  | 0, _, _, cMin, cMax, wmHi, wpHi => some (cMin, cMax, wmHi, wpHi)
  | rem + 1, m, hAcc, cMin, cMax, wmHi, wpHi =>
    let hAcc' := hAcc + delta.getD m 0
    if m < M then
      if hAcc' == 1 then
        sweepDELoop delta M S aMLo aMHi rem (m + 1) hAcc' cMin cMax wmHi wpHi
      else
        none
    else
      let k : Int := Int.ofNat (m / M)
      let base : Int := (hAcc' - 1) * S
      let gLo : Int := base + k * aMLo
      let gHi : Int := base + k * aMHi
      let (cMin', wmHi') :=
        if gLo < cMin then
          (gLo, wmHi + ceilDiv (cMin - gLo).toNat m)
        else
          (cMin, wmHi)
      let (cMax', wpHi') :=
        if cMax < gHi then
          (gHi, wpHi + ceilDiv (gHi - cMax).toNat m)
        else
          (cMax, wpHi)
      sweepDELoop delta M S aMLo aMHi rem (m + 1) hAcc' cMin' cMax' wmHi' wpHi'

/-- Parameterized running-max Diamond–Erdős integer certificate checker. -/
def checkDE (M mcap aMax c0LoNum c0HiNum wmNum wpNum cInMax : Nat) : Bool :=
  if M < 2 || mcap < M then false
  else
    let sNat : Nat := 1 <<< 40
    let sInt : Int := Int.ofNat sNat
    let s2Nat : Nat := 1 <<< 52
    let mu := buildMu M
    match accumMuHarm mu s2Nat (M - 1) 1 0 0 0 0 with
    | none => false
    | some (sLo, sHi, cntPos, cntNeg) =>
      let aMLo : Int := intFloorDiv (-(Int.ofNat M) * sHi) (1 <<< 12)
      let aMHi : Int := intCeilDiv (-(Int.ofNat M) * sLo) (1 <<< 12)
      if !(0 < aMLo && aMLo ≤ aMHi && aMHi < sInt) then false
      else
        let aPosHi : Int := Int.ofNat cntPos * sInt + aMHi
        let aNegHi : Int := Int.ofNat cntNeg * sInt
        let aMaxS : Int := Int.ofNat aMax * sInt
        if !(aPosHi ≤ aMaxS && aNegHi ≤ aMaxS) then false
        else
          let (c0Lo0, c0Hi0, lloPrev, lhiPrev) := accumC0Loop mu sNat (M - 2) 2 0 0 0 0
          let lloM : Nat := lloPrev + logStepLo (M - 1) sNat
          let lhiM : Nat := lhiPrev + logStepHi (M - 1) sNat
          let c0Lo : Int := c0Lo0 - Int.ofNat (ceilDiv (aMHi.toNat * lhiM) (sNat * M))
          let c0Hi : Int := c0Hi0 - Int.ofNat ((aMLo.toNat * lloM) / (sNat * M))
          let okC0 : Bool :=
            decide (Int.ofNat c0LoNum * sInt ≤ c0Lo * 100000) &&
            decide (c0Hi * 100000 ≤ Int.ofNat c0HiNum * sInt)
          if !okC0 then false
          else
            let delta := buildDeltaLoop mu mcap (M - 1) 1 (Array.replicate (mcap + 1) 0)
            match sweepDELoop delta M sInt aMLo aMHi mcap 1 0 0 0 0 0 with
            | none => false
            | some (cMin, cMax, wmHi0, wpHi0) =>
              let cInS : Int := Int.ofNat cInMax * sInt
              let okCin : Bool := decide (-cMin ≤ cInS) && decide (cMax ≤ cInS)
              let tailLo : Int := -(aPosHi + sInt)
              let tailHi : Int := aNegHi - sInt
              let wmHi : Nat :=
                if tailLo < cMin then wmHi0 + ceilDiv (cMin - tailLo).toNat (mcap + 1) else wmHi0
              let wpHi : Nat :=
                if cMax < tailHi then wpHi0 + ceilDiv (tailHi - cMax).toNat (mcap + 1) else wpHi0
              let okWm : Bool := decide (wmHi * 100000 ≤ wmNum * sNat)
              let okWp : Bool := decide (wpHi * 100000 ≤ wpNum * sNat)
              okCin && okWm && okWp

/-- Full Diamond–Erdős Chebyshev certificate at `(1500, 180_000)` and `(7800, 3_900_000)`. -/
def checkDiamondErdos : Bool :=
  checkDE 1500 180000 459 100020 100040 1103 1408 25 &&
  checkDE 7800 3900000 2373 99989 99990 582 526 70

/-! ### Part 2: `checkSieveMertens` (exact prime-by-prime Mertens bounds for `p < 2_500_000`) -/

/-- Mark composite multiples `cur, cur + p, …` as `false` in `isp`. -/
def markComposites (p : Nat) : Nat → Nat → Array Bool → Array Bool
  | 0, _, isp => isp
  | rem + 1, cur, isp =>
    markComposites p rem (cur + p) (isp.setIfInBounds cur false)

/-- Sieve of Eratosthenes on `0..limit` (for `p = 2, …, 2 + rem - 1`). -/
def sievePrimesLoop (limit : Nat) : Nat → Nat → Array Bool → Array Bool
  | 0, _, isp => isp
  | rem + 1, p, isp =>
    let p2 := p * p
    let isp' :=
      if isp.getD p false && p2 ≤ limit then
        markComposites p ((limit - p2) / p + 1) p2 isp
      else isp
    sievePrimesLoop limit rem (p + 1) isp'

/-- Build `isPrime` table on `0..limit` (`limit = 2_500_000`, `1600^2 = 2_560_000 > limit`). -/
def sievePrimes (limit sBound : Nat) : Array Bool :=
  let isp0 := ((Array.replicate (limit + 1) true).setIfInBounds 0 false).setIfInBounds 1 false
  sievePrimesLoop limit sBound 2 isp0

/-- Sweep primes `2 ≤ p < pmax`, tracking `dLo / S ≤ D(p) ≤ dHi / S` and verifying (a)–(c). -/
def sieveMertensLoop (isp : Array Bool) (S l2Lo l2Hi : Nat) :
    Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | rem + 1, p, dLo, dHi =>
    if !(isp.getD p false) then
      sieveMertensLoop isp S l2Lo l2Hi rem (p + 1) dLo dHi
    else
      if dHi == 0 then false
      else
        let okA : Bool :=
          if 3 ≤ p then
            let xVal : Nat := (579423 * S * S) / (1000000 * dHi)
            let k : Nat := xVal / l2Hi
            let r : Nat := xVal % l2Hi
            if k < 25 then decide (p * S < exp7Lo r S * (1 <<< k)) else true
          else true
        if !okA then false
        else
          let daLo : Nat := (dLo * (p - 1)) / p
          let daHi : Nat := ceilDiv (dHi * (p - 1)) p
          if daLo == 0 then false
          else
            let okBC : Bool :=
              if 61 ≤ p then
                let yVal : Nat := ceilDiv (540408 * S * S) (1000000 * daLo)
                let k : Nat := yVal / l2Lo
                let r : Nat := yVal % l2Lo
                decide (k < 25) && decide (exp7Hi r S * (1 <<< k) < p * S)
              else if 5 ≤ p then
                let yVal : Nat := ceilDiv (471629 * S * S) (1000000 * daLo)
                let k : Nat := yVal / l2Lo
                let r : Nat := yVal % l2Lo
                decide (k < 25) && decide (exp7Hi r S * (1 <<< k) < (p + 1) * S)
              else true
            if !okBC then false
            else sieveMertensLoop isp S l2Lo l2Hi rem (p + 1) daLo daHi

/-- Certified prime-by-prime Mertens bounds over all primes `p < 2_500_000`. -/
def checkSieveMertens : Bool :=
  let pmax : Nat := 2500000
  let sBound : Nat := 1600
  let S : Nat := 1 <<< 40
  let l2Lo : Nat := 762123384785
  let l2Hi : Nat := 762123384787
  if !(sBound * sBound ≥ pmax && 4 * l2Hi ≤ 3 * S && l2Lo < l2Hi) then false
  else
    let isp := sievePrimes pmax sBound
    sieveMertensLoop isp S l2Lo l2Hi (pmax - 2) 2 S S

/-! ### Part 3: `checkBaseCert` (mod-210 base feasibility, objective/TV bounds, and tail sweep) -/

/-- Base primorial chain `Π_0..Π_4 = (1, 2, 6, 30, 210)`. -/
def basePi : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 6
  | 3 => 30
  | _ => 210

/-- Exact level index `β_4(m) = max {k ∈ {0..4} : gcd(m, Π_k) = 1}`. -/
def beta4 (m : Nat) : Nat :=
  if Nat.gcd m 210 == 1 then 4
  else if Nat.gcd m 30 == 1 then 3
  else if Nat.gcd m 6 == 1 then 2
  else if Nat.gcd m 2 == 1 then 1
  else 0

/-- Numerators `210 * α_j^base` for `j = 0..4`. -/
def alphaBaseNum : Nat → Nat
  | 0 => 105
  | 1 => 35
  | 2 => 14
  | 3 => 8
  | _ => 48

/-- Numerators `210 * α_{k, j}` for `0 ≤ j ≤ k ≤ 4`. -/
def alphaKJNum (k j : Nat) : Nat :=
  if j < k then alphaBaseNum j
  else match k with
    | 0 => 210
    | 1 => 105
    | 2 => 70
    | 3 => 56
    | _ => 48

/-- Numerators `20 * K_{k, j}` of the Lemma 7.1 mod-210 harmonic remainder constants. -/
def kRemNum (k j : Nat) : Nat :=
  match k, j with
  | 0, 0 => 11
  | 1, 0 => 11 | 1, 1 => 11
  | 2, 0 => 11 | 2, 1 => 11 | 2, 2 => 15
  | 3, 0 => 11 | 3, 1 => 11 | 3, 2 => 15 | 3, 3 => 20
  | 4, 0 => 11 | 4, 1 => 11 | 4, 2 => 14 | 4, 3 => 21 | 4, 4 => 33
  | _, _ => 0

/-- Lemma 7.1 validity thresholds `X_0..X_4 = (10, 20, 60, 300, 1050)`. -/
def xThr : Nat → Nat
  | 0 => 10
  | 1 => 20
  | 2 => 60
  | 3 => 300
  | _ => 1050

/-- Direct scan limits `lim_0..lim_4 = (300, 1300, 28_000, 860_000, 1_300_000)`. -/
def baseLim : Nat → Nat
  | 0 => 300
  | 1 => 1300
  | 2 => 28000
  | 3 => 860000
  | _ => 1300000

/-- Weight denominator `D_W = 3 * 2^20 = 3_145_728`. -/
def baseDW : Nat := 3 <<< 20

/-- Dual rounding scale `S_U = 2^28 = 268_435_456`. -/
def baseSU : Nat := 1 <<< 28

/-- Combined unit scale `ONE = D_W * S_U = 3 * 2^48 = 844_424_930_131_968` (`< 2^50 < 2^63`). -/
def baseONE : Nat := baseDW * baseSU

/-- Scaled headroom `D_W * c_k` for `k = 0..4` (`c = (1, 1/2, 1/4, 1/6, 31/2048)`). -/
def baseExtra (k b : Nat) : Nat :=
  if k == 0 && b == 2 then baseDW
  else if k == 1 && b == 2 then baseDW / 2
  else if k == 2 && b == 2 then baseDW / 4
  else if k == 3 && b == 2 then baseDW / 6
  else if k == 4 && 2 ≤ b && b ≤ 7 then 31 * (baseDW / 2048)
  else 0

/-- Increasing list of residues `r ∈ {0, …, 209}` with `min k (beta4 r) = j`. -/
def buildResList (k j : Nat) : List Nat :=
  (List.range 210).filter fun r => decide (Nat.min k (beta4 r) = j)

/-- Scatter one residue block `base + r` (`r ∈ rs`) into unsigned difference arrays `(dAdd, dSub)`
for the direct build on `[2, lim]`. All values fit in unboxed 63-bit `Nat` (`< 2^52`). -/
def scatterDirectRes (lim q num umax base : Nat) :
    List Nat → Array Nat → Array Nat → Array Nat × Array Nat
  | [], dAdd, dSub => (dAdd, dSub)
  | r :: rs, dAdd, dSub =>
    let u := base + r
    if u < 2 then
      scatterDirectRes lim q num umax base rs dAdd dSub
    else if umax < u then
      (dAdd, dSub)
    else
      let v := num / u
      let lo := q * u
      let hi1 := Nat.min lim ((q + 1) * u - 1) + 1
      let dAdd' := addAtNat dAdd lo v
      let dSub' := addAtNat dSub hi1 v
      scatterDirectRes lim q num umax base rs dAdd' dSub'

/-- Scatter all 210-blocks `base = 0, 210, … ≤ umax` for one weight `(q, mq)`. -/
def scatterDirectBlocks (lim q num umax : Nat) (rs : List Nat) :
    Nat → Nat → Array Nat → Array Nat → Array Nat × Array Nat
  | 0, _, dAdd, dSub => (dAdd, dSub)
  | rem + 1, base, dAdd, dSub =>
    let (dAdd', dSub') := scatterDirectRes lim q num umax base rs dAdd dSub
    scatterDirectBlocks lim q num umax rs rem (base + 210) dAdd' dSub'

/-- Scatter one nonzero weight `(q, mq)` into `(dAdd, dSub)` on `[2, lim]`. -/
def scatterDirectOne (lim q mq : Nat) (rs : List Nat)
    (dAdd dSub : Array Nat) : Array Nat × Array Nat :=
  let umax := lim / q
  if umax < 2 then (dAdd, dSub)
  else scatterDirectBlocks lim q (baseSU * mq) umax rs (umax / 210 + 1) 0 dAdd dSub

/-- Scatter an array of nonzero `(q, mq)` pairs from level `j < k` into `(dAdd, dSub)`. -/
def scatterPrevLevel (lim : Nat) (rs : List Nat) (nz : Array (Nat × Nat)) :
    Nat → Nat → Array Nat → Array Nat → Array Nat × Array Nat
  | 0, _, dAdd, dSub => (dAdd, dSub)
  | rem + 1, idx, dAdd, dSub =>
    let (q, mq) := nz.getD idx (0, 0)
    let (dAdd', dSub') :=
      if 2 ≤ q && 0 < mq then scatterDirectOne lim q mq rs dAdd dSub else (dAdd, dSub)
    scatterPrevLevel lim rs nz rem (idx + 1) dAdd' dSub'

/-- Scatter all previous levels `j = 0, …, k - 1` into `(dAdd, dSub)`. -/
def scatterAllPrev (k lim : Nat) (prevNz : Array (Array (Nat × Nat))) :
    Nat → Nat → Array Nat → Array Nat → Array Nat × Array Nat
  | 0, _, dAdd, dSub => (dAdd, dSub)
  | rem + 1, j, dAdd, dSub =>
    let rs := buildResList k j
    let nzj := prevNz.getD j #[]
    let (dAdd', dSub') := scatterPrevLevel lim rs nzj nzj.size 0 dAdd dSub
    scatterAllPrev k lim prevNz rem (j + 1) dAdd' dSub'

/-- Sweep `b = 2, …, lim` at level `k`, computing `m_k(b)`, verifying exact dual feasibility
`mk * S_U + run ≥ ONE + extra * S_U`, and scattering nonzero `m_k(b)` online. Returns
`some (lb, nz)` on success. -/
def buildLevelSweep (k lim : Nat) (rsK : List Nat) :
    Nat → Nat → Nat → Nat → Array (Nat × Nat) → Array Nat → Array Nat →
      Option (Nat × Array (Nat × Nat))
  | 0, _, _, lb, nz, _, _ => some (lb, nz)
  | rem + 1, b, run, lb, nz, dAdd, dSub =>
    let runAdd := run + dAdd.getD b 0
    let subB := dSub.getD b 0
    if runAdd < subB then none
    else
      let run' := runAdd - subB
      let need := if run' < baseONE then ceilDiv (baseONE - run') baseSU else 0
      let extra := baseExtra k b
      let mk := need + extra
      if mk * baseSU + run' < baseONE + extra * baseSU then none
      else if 0 < mk then
        let (dAdd', dSub') := scatterDirectOne lim b mk rsK dAdd dSub
        buildLevelSweep k lim rsK rem (b + 1) run' b (nz.push (b, mk)) dAdd' dSub'
      else
        buildLevelSweep k lim rsK rem (b + 1) run' lb nz dAdd dSub

/-- Populate dense weight array `m[0..lb]` from sparse list `nz`. -/
def fillDenseLoop (nz : Array (Nat × Nat)) : Nat → Nat → Array Nat → Array Nat
  | 0, _, arr => arr
  | rem + 1, idx, arr =>
    let (q, mq) := nz.getD idx (0, 0)
    fillDenseLoop nz rem (idx + 1) (arr.setIfInBounds q mq)

/-- Sequentially build all 5 base levels `k = 0..4`. -/
def buildAllLevels :
    Nat → Nat → Array Nat → Array (Array (Nat × Nat)) → Array (Array Nat) →
      Option (Array Nat × Array (Array (Nat × Nat)) × Array (Array Nat))
  | 0, _, lbs, nzs, ms => some (lbs, nzs, ms)
  | rem + 1, k, lbs, nzs, ms =>
    let lim := baseLim k
    let dAdd0 := Array.replicate (lim + 2) 0
    let dSub0 := Array.replicate (lim + 2) 0
    let (dAdd1, dSub1) := scatterAllPrev k lim nzs k 0 dAdd0 dSub0
    let rsK := buildResList k k
    match buildLevelSweep k lim rsK (lim - 1) 2 0 0 #[] dAdd1 dSub1 with
    | none => none
    | some (lb, nz) =>
      let dense := fillDenseLoop nz nz.size 0 (Array.replicate (lb + 1) 0)
      buildAllLevels rem (k + 1) (lbs.push lb) (nzs.push nz) (ms.push dense)

/-- Absolute difference `|a - b|` on `Nat`. -/
def natAbsDiff (a b : Nat) : Nat :=
  if b ≤ a then a - b else b - a

/-- Accumulate `(lamLo, ctv20DW)` for pair `(k, j)` over `q = 2, …, lb_j + 1`. -/
def accumSubcritPair (sLam aKJ kKJ lbj : Nat) (mj : Array Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, _, lam, ctv => (lam, ctv)
  | rem + 1, q, prv, lam, ctv =>
    let cur := if q ≤ lbj then mj.getD q 0 else 0
    let lam' :=
      if 0 < cur then
        let term := (logStepLo q sLam * cur) / baseDW
        lam + (term * aKJ) / 210
      else lam
    let ctv' := ctv + kKJ * q * natAbsDiff cur prv
    accumSubcritPair sLam aKJ kKJ lbj mj rem (q + 1) cur lam' ctv'

/-- Check analytic tail `b > baseLim k` for subcritical level `k ∈ {0, 1, 2, 3}`. -/
def checkSubcritLevel (sLam k : Nat) (lbs : Array Nat) (ms : Array (Array Nat)) : Bool :=
  let (lamLo, ctv20DW) :=
    (List.range (k + 1)).foldl
      (fun (acc : Nat × Nat) j =>
        let lbj := lbs.getD j 0
        let mj := ms.getD j #[]
        accumSubcritPair sLam (alphaKJNum k j) (kRemNum k j) lbj mj lbj 2 0 acc.1 acc.2)
      (0, 0)
  if lamLo ≤ sLam then false
  else
    let exc := lamLo - sLam
    let limk := baseLim k
    let okThr : Bool :=
      (List.range (k + 1)).all fun j => decide (xThr k * (lbs.getD j 0 + 1) ≤ limk)
    okThr &&
    decide (ctv20DW * sLam < 20 * baseDW * limk * exc)

/-- Accumulate `(lam4Lo, lam4Hi, ctv4_20DW, cw_210DW)` for level `j` over `q = 2, …, lb_j + 1`. -/
def accumLevel4Stats (sLam aJ k4J lbj : Nat) (mj : Array Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat × Nat
  | 0, _, _, llo, lhi, ctv, cw => (llo, lhi, ctv, cw)
  | rem + 1, q, prv, llo, lhi, ctv, cw =>
    let cur := if q ≤ lbj then mj.getD q 0 else 0
    let (llo', lhi', cw') :=
      if 0 < cur then
        let den := 210 * baseDW
        let ac := aJ * cur
        (llo + (logStepLo q sLam * ac) / den,
         lhi + ceilDiv (logStepHi q sLam * ac) den,
         cw + aJ * (q + 1) * cur)
      else (llo, lhi, cw)
    let ctv' := ctv + k4J * q * natAbsDiff cur prv
    accumLevel4Stats sLam aJ k4J lbj mj rem (q + 1) cur llo' lhi' ctv' cw'

/-- Accumulate `(i0Hi, cw0DW)` for level `k = 0` over `q = 2, …, lb_0`. -/
def accumLevel0Rate (sLam : Nat) (m0 : Array Nat) :
    Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, i0, cw0 => (i0, cw0)
  | rem + 1, q, i0, cw0 =>
    let cur := m0.getD q 0
    let (i0', cw0') :=
      if 0 < cur then
        (i0 + ceilDiv (logStepHi q sLam * cur) baseDW, cw0 + (q + 1) * cur)
      else (i0, cw0)
    accumLevel0Rate sLam m0 rem (q + 1) i0' cw0'

/-- Build truncated arrays `(lamH, ctvH)`, start-index table `qStart[q]` (index in `wQ0` where
entries for `q` begin), and nonzero triples `wQ0 = #[(q, j, mq)]` for `2 ≤ q ≤ q0`. -/
def buildTruncLoop (lbs : Array Nat) (ms : Array (Array Nat)) :
    Nat → Nat → Nat → Nat → Array Nat → Array Nat → Array Nat → Array (Nat × Nat × Nat) →
      Array Nat × Array Nat × Array Nat × Array (Nat × Nat × Nat)
  | 0, _, _, _, lamH, ctvH, qStart, wQ0 => (lamH, ctvH, qStart, wQ0)
  | rem + 1, q, rl, rc, lamH, ctvH, qStart, wQ0 =>
    let qStart' := qStart.setIfInBounds q wQ0.size
    let (rl', rc', bnd, wQ0') :=
      (List.range 5).foldl
        (fun (st : Nat × Nat × Nat × Array (Nat × Nat × Nat)) j =>
          let (rl0, rc0, bnd0, w0) := st
          let lbj := lbs.getD j 0
          let mj := ms.getD j #[]
          let cur := if q ≤ lbj then mj.getD q 0 else 0
          let prv := if 3 ≤ q && q - 1 ≤ lbj then mj.getD (q - 1) 0 else 0
          let (rl1, w1) :=
            if 0 < cur then
              let addL := logStepLo q (alphaBaseNum j * cur * baseSU) / 210
              (rl0 + addL, w0.push (q, j, cur))
            else (rl0, w0)
          let k4j := kRemNum 4 j
          let rc1 := rc0 + k4j * q * natAbsDiff cur prv
          let bnd1 := bnd0 + k4j * (q + 1) * cur
          (rl1, rc1, bnd1, w1))
        (rl, rc, 0, wQ0)
    buildTruncLoop lbs ms rem (q + 1) rl' rc'
      (lamH.setIfInBounds q rl') (ctvH.setIfInBounds q (rc' + bnd)) qStart' wQ0'

/-- Pick the largest `q ∈ {15, …, q}` with `⌈ctvH[q] * S_U / (20 * ba)⌉ ≤ cap`, or `0` if none. -/
def findQ1 (ctvH : Array Nat) (ba cap : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | rem + 1, q =>
    let pen := ceilDiv (ctvH.getD q 0 * baseSU) (20 * ba)
    if pen ≤ cap then q else findQ1 ctvH ba cap rem (q - 1)

/-- Scatter one residue block for segment `[ba, ba + len - 1]` into `(dAdd, dSub)`. -/
def scatterSegRes (ba len q num ulo uhi base : Nat) :
    List Nat → Array Nat → Array Nat → Array Nat × Array Nat
  | [], dAdd, dSub => (dAdd, dSub)
  | r :: rs, dAdd, dSub =>
    let u := base + r
    if u < ulo then
      scatterSegRes ba len q num ulo uhi base rs dAdd dSub
    else if uhi < u then
      (dAdd, dSub)
    else
      let v := num / u
      let qu := q * u
      let lo := if ba ≤ qu then qu - ba else 0
      let q1u := (q + 1) * u - 1
      let hi := Nat.min (len - 1) (q1u - ba)
      let dAdd' := addAtNat dAdd lo v
      let dSub' := addAtNat dSub (hi + 1) v
      scatterSegRes ba len q num ulo uhi base rs dAdd' dSub'

/-- Scatter all 210-blocks overlapping `[ulo, uhi]` for one triple `(q, j, mq)` on `[ba, bb]`. -/
def scatterSegBlocks (ba len q num ulo uhi : Nat) (rs : List Nat) :
    Nat → Nat → Array Nat → Array Nat → Array Nat × Array Nat
  | 0, _, dAdd, dSub => (dAdd, dSub)
  | rem + 1, base, dAdd, dSub =>
    let (dAdd', dSub') := scatterSegRes ba len q num ulo uhi base rs dAdd dSub
    scatterSegBlocks ba len q num ulo uhi rs rem (base + 210) dAdd' dSub'

/-- Scatter `(q, j, mq) ∈ wQ0[idx..]` with `q > q1` on `[ba, bb]` (`len = bb - ba + 1`). -/
def scatterSegWeights (ba bb len q1 : Nat) (res4 : Array (List Nat))
    (wQ0 : Array (Nat × Nat × Nat)) :
    Nat → Nat → Array Nat → Array Nat → Array Nat × Array Nat
  | 0, _, dAdd, dSub => (dAdd, dSub)
  | rem + 1, idx, dAdd, dSub =>
    let (q, j, mq) := wQ0.getD idx (0, 0, 0)
    if q ≤ q1 then
      scatterSegWeights ba bb len q1 res4 wQ0 rem (idx + 1) dAdd dSub
    else
      let ulo := Nat.max 2 (ceilDiv (ba + 1) (q + 1))
      let uhi := bb / q
      if uhi < ulo then
        scatterSegWeights ba bb len q1 res4 wQ0 rem (idx + 1) dAdd dSub
      else
        let base0 := (ulo / 210) * 210
        let nBlocks := (uhi - base0) / 210 + 1
        let rs := res4.getD j []
        let (dAdd', dSub') :=
          scatterSegBlocks ba len q (baseSU * mq) ulo uhi rs nBlocks base0 dAdd dSub
        scatterSegWeights ba bb len q1 res4 wQ0 rem (idx + 1) dAdd' dSub'

/-- Verify prefix sums `headVal + ∑_{t ≤ i} (dAdd[t] - dSub[t]) ≥ ONE` for all `0 ≤ i < len`. -/
def checkSegPrefix : Nat → Nat → Nat → Array Nat → Array Nat → Bool
  | 0, _, _, _, _ => true
  | rem + 1, i, run, dAdd, dSub =>
    let runAdd := run + dAdd.getD i 0
    let subI := dSub.getD i 0
    if runAdd < subI then false
    else
      let run' := runAdd - subI
      if run' < baseONE then false
      else checkSegPrefix rem (i + 1) run' dAdd dSub

/-- Verify a single segment `[ba, bb]` (`len = bb - ba + 1`) with head cutoff `q1`. -/
def checkOneSegment (ba bb len q0 q1 : Nat) (lamH ctvH qStart : Array Nat)
    (res4 : Array (List Nat)) (wQ0 : Array (Nat × Nat × Nat)) : Bool :=
  let headOpt : Option Nat :=
    if 15 ≤ q1 then
      if !(q1 ≤ q0 && 1050 * (q1 + 1) < ba) then none
      else
        let pen := ceilDiv (ctvH.getD q1 0 * baseSU) (20 * ba)
        let lq := lamH.getD q1 0
        if lq < pen then none else some (lq - pen)
    else some 0
  match headOpt with
  | none => false
  | some headVal =>
    if baseONE ≤ headVal then true
    else
      let startIdx := if q1 < q0 then qStart.getD (q1 + 1) 0 else wQ0.size
      let dAdd0 := Array.replicate (len + 2) 0
      let dSub0 := Array.replicate (len + 2) 0
      let (dAdd1, dSub1) :=
        scatterSegWeights ba bb len q1 res4 wQ0 (wQ0.size - startIdx) startIdx dAdd0 dSub0
      checkSegPrefix len 0 headVal dAdd1 dSub1

/-- Try adaptive caps `96%, 75%, 38%` of `excQ0` on segment `[ba, bb]` (short-circuits on first
valid `q1`, minimizing scattered `(q, u)` pairs while remaining 100% sound for any passing `q1`). -/
def sweepSegmentsLoop (bc seg q0 excQ0 : Nat) (lamH ctvH qStart : Array Nat)
    (res4 : Array (List Nat)) (wQ0 : Array (Nat × Nat × Nat)) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, ba =>
    if bc < ba then true
    else
      let bb := Nat.min bc (ba + seg - 1)
      let len := bb - ba + 1
      let qmax := Nat.min q0 ((ba - 1) / 1050 - 1)
      let pick (pct : Nat) : Nat :=
        if 15 ≤ qmax then findQ1 ctvH ba ((pct * excQ0) / 100) (qmax - 14) qmax else 0
      let okSeg : Bool :=
        checkOneSegment ba bb len q0 (pick 96) lamH ctvH qStart res4 wQ0 ||
        checkOneSegment ba bb len q0 (pick 75) lamH ctvH qStart res4 wQ0 ||
        checkOneSegment ba bb len q0 (pick 38) lamH ctvH qStart res4 wQ0
      if !okSeg then false
      else sweepSegmentsLoop bc seg q0 excQ0 lamH ctvH qStart res4 wQ0 rem (ba + seg)

/-- Verify subcritical tails (`k = 0..3`), level-4 objective/TV/`k = 0` bounds, and hybrid tail
sweep on the output of `buildAllLevels`. -/
def checkBaseCertFrom (sLam q0 seg : Nat) (res4 : Array (List Nat)) :
    Option (Array Nat × Array (Array (Nat × Nat)) × Array (Array Nat)) → Bool
  | none => false
  | some (lbs, _nzs, ms) =>
    let okSub : Bool :=
      checkSubcritLevel sLam 0 lbs ms &&
      checkSubcritLevel sLam 1 lbs ms &&
      checkSubcritLevel sLam 2 lbs ms &&
      checkSubcritLevel sLam 3 lbs ms
    if !okSub then false
    else
      let p4 :=
        (List.range 5).foldl
          (fun (st : Nat × Nat × Nat × Nat) j =>
            let lbj := lbs.getD j 0
            let mj := ms.getD j #[]
            accumLevel4Stats sLam (alphaBaseNum j) (kRemNum 4 j) lbj mj
              lbj 2 0 st.1 st.2.1 st.2.2.1 st.2.2.2)
          (0, 0, 0, 0)
      let lam4Lo := p4.1
      let lam4Hi := p4.2.1
      let ctv4_20DW := p4.2.2.1
      let cw_210DW := p4.2.2.2
      if !(sLam < lam4Lo && lam4Lo ≤ lam4Hi) then false
      else
        let eps0Lo := lam4Lo - sLam
        let eps0Hi := lam4Hi - sLam
        let lb4 := lbs.getD 4 0
        let okEps : Bool :=
          decide (10889 * sLam < eps0Lo * 100000000) &&
          decide (eps0Hi * 100000000 < 10890 * sLam)
        let okSup : Bool :=
          decide ((List.range 5).all fun j => decide (1050 * (lbs.getD j 0 + 1) < 1000000000)) &&
          decide (1050 * (lb4 + 1) < 1000000000)
        let okCtvCw : Bool :=
          decide (ceilDiv ctv4_20DW (20 * baseDW) ≤ 52862) &&
          decide (ceilDiv cw_210DW (210 * baseDW) ≤ 247328)
        let lb0 := lbs.getD 0 0
        let m0 := ms.getD 0 #[]
        let p0 := accumLevel0Rate sLam m0 (if 2 ≤ lb0 then lb0 - 1 else 0) 2 0 0
        let okK0 : Bool :=
          decide (p0.1 * 100 < 112 * sLam) && decide (p0.2 < 13 * baseDW)
        if !(okEps && okSup && okCtvCw && okK0) then false
        else
          let pt :=
            buildTruncLoop lbs ms (q0 - 1) 2 0 0
              (Array.replicate (q0 + 1) 0) (Array.replicate (q0 + 1) 0)
              (Array.replicate (q0 + 1) 0) #[]
          let lamH := pt.1
          let ctvH := pt.2.1
          let qStart := pt.2.2.1
          let wQ0 := pt.2.2.2
          let lamQ0 := lamH.getD q0 0
          let ctvQ0 := ctvH.getD q0 0
          if lamQ0 ≤ baseONE then false
          else
            let excQ0 := lamQ0 - baseONE
            let bc := Nat.max (1050 * (q0 + 1)) ((ctvQ0 * baseSU) / (20 * excQ0) + 1)
            let okTail : Bool :=
              decide (1050 * (q0 + 1) < bc + 1) &&
              decide (ctvQ0 * baseSU < 20 * (bc + 1) * excQ0)
            if !okTail then false
            else
              let ba0 : Nat := baseLim 4 + 1
              let nSegs : Nat := if ba0 ≤ bc then (bc - ba0) / seg + 1 else 0
              sweepSegmentsLoop bc seg q0 excQ0 lamH ctvH qStart res4 wQ0 nSegs ba0

/-- Full mod-210 base certificate checker (`k = 0..4`, all `b ≥ 2`, `ε₀`, `C_TV(4)`, `C_W`). -/
def checkBaseCert : Bool :=
  checkBaseCertFrom (1 <<< 64) 38000 (1 <<< 17)
    #[buildResList 4 0, buildResList 4 1, buildResList 4 2, buildResList 4 3, buildResList 4 4]
    (buildAllLevels 5 0 #[] #[] #[])

/-- Combined Layer-2 integer certificate for Erdős Problem #542. -/
def allCertsValid : Bool :=
  checkDiamondErdos && checkSieveMertens && checkBaseCert

end Erdos542.Cert

open Filter
open scoped Topology

namespace Erdos542

/-- A subset `A ⊆ {1, …, n}` is LCM-free if `n < Nat.lcm a b` for all distinct `a, b ∈ A`
(byte-for-byte identical to `FormalConjectures/ErdosProblems/542.lean:44–45`). -/
def IsLcmFree (n : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Icc 1 n ∧ (A : Set ℕ).Pairwise fun a b ↦ n < Nat.lcm a b

/-- Pure-kernel resolution of `Erdos542.erdos_542.variants.one_add_little_o` from the finite
integer certificate `Cert.allCertsValid = true`. -/
theorem erdos_542_one_add_little_o_of_cert (hcert : Cert.allCertsValid = true) :
    ∃ o : ℕ → ℝ, Tendsto o atTop (nhds 0) ∧
      ∀ (n : ℕ) (A : Finset ℕ), IsLcmFree n A → ∑ a ∈ A, (1 : ℝ) / a ≤ 1 + o n := by
  sorry

/-- Pure-kernel effective `(log (log n)) ^ (-13 / 10)` bound for all LCM-free `A ⊆ {1, …, n}`
from the finite integer certificate `Cert.allCertsValid = true`. -/
theorem erdos_542_effective_of_cert (hcert : Cert.allCertsValid = true) :
    (∀ (n : ℕ), 16 ≤ n → ∀ (A : Finset ℕ), IsLcmFree n A →
      ∑ a ∈ A, (1 : ℝ) / a ≤
        1 + (3 / 2 : ℝ) / (Real.log (Real.log (n : ℝ))) ^ (13 / 10 : ℝ)) ∧
    (∀ (n : ℕ), ⌈Real.exp 1015000000⌉₊ ≤ n → ∀ (A : Finset ℕ), IsLcmFree n A →
      ∑ a ∈ A, (1 : ℝ) / a ≤
        1 + (1 / 100 : ℝ) / (Real.log (Real.log (n : ℝ))) ^ (13 / 10 : ℝ)) := by
  sorry

end Erdos542

end

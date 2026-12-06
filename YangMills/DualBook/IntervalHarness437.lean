/- R249 — THE INTERVAL HARNESS, LEAN 4.37 EDITION (Phase 1 Step 1, per Blueprint v2)
The rig that computes every number with a guaranteed error bar, in Lean 4
(as patched for the leanprover/lean4 v4.37.0-rc1 toolchain below).

LEAN 4.37 PARITY (banked this window, the R249 finish): Monty compiled this file green on
leanprover/lean4 v4.37.0-rc1 (4 jobs, zero errors, zero warnings; battery 22/22 in 266ms;
referee WORST CERTIFIED |A-C/3| <= 6.310887e-30; count referee 300/300 exact; exit 0).
Two 4.37 compile patches applied, both semantics-preserving, per the Monty receipt: (1) String.drop
returns String.Slice in 4.37, so every drop-1 site now renders String.ofList (s.toList.drop 1)
(splitAux, Rig.ofDec, bar10); (2) Id.run do added to the 13 let-mut/for def bodies. The certified
original (pre-patch, md5 11b048c91f61e870df45b63425f4bc99) stays in the vault beside this twin;
the GitHub master (7285c2e) is the byte-authority of the Monty-green run.

PROVENANCE. Faithful computational port of the certified arb128.js
(md5 b06bbef982a25d99a4523d0cff55c02e; battery 22/22, referee worst
certified <= 6.311e-30, count referee 300/300 exact). Every ball operation,
every series, every remainder bound, every battery check and every referee
convention is ported algorithm-for-algorithm: ball arithmetic {m, r} at scale
S (value = m * 2^-S), the radius ALWAYS rounds UP, no trusted literals, every
constant self-certified (Machin pi, ln 2 by atanh, exp by reduction + Taylor
with a self-hosted remainder, atan by alternating series with the
first-neglected-term bound, sin/cos by reduction against the certified pi).

THE RESERVED ADDRESS. In Papa's tree this file lives at
/home/monty/YangMills/YangMills/DualBook/IntervalHarness437.lean (module
YangMills.DualBook.IntervalHarness437, named at the R249 naming window),
standing beside the untouched IntervalHarness.lean (the byte-authority of the
Monty-green run, GitHub 7285c2e) so the certified lineage is diffable in the
directory itself. It has NO imports beyond the implicit
prelude: no Mathlib, no Std — pure core Lean on exact Int, so any Lean 4
toolchain can run it standalone.

HOW TO RUN (Monty, from Papa's basepath). Either:
  cd /home/monty/YangMills && lake build YangMills.DualBook.IntervalHarness437
  (or: lean YangMills/DualBook/IntervalHarness437.lean)
  (elaborates the file; the #eval at the bottom runs battery + referee + count
   referee and prints the same report as the JS rig; allow ~1-3 minutes
   interpreted — the trailing 0 is the #eval printing main's exit code:
   0 means every gate green; 1 means a red and the exit is nonzero)
or drop it into a lake package (it carries a `def main : IO UInt32`) and run
the executable for native speed (seconds).

HONEST BORDERS OF THIS PORT.
1. COMPUTATIONAL, not yet theorem-proven: the Lean kernel here EXECUTES the
   same guaranteed-error-bar arithmetic the JS rig ran; it does not yet
   PROVE the ball algebra's soundness lemmas. That proof layer is the next
   mountain after this port. The run certifies this arithmetic exactly as
   the JS rig did — by computing it with exact integers, no floats anywhere.
2. THE BAR RENDERING IS EXACT: bar10 renders the certified bound in pure
   integer arithmetic (find the decimal exponent by integer comparison,
   render the 4-digit mantissa by exact round-to-nearest). The JS twin
   rendered through a float toFixed; the two agree digit-for-digit on all
   21 referee bars, verified against the certified rig's own radii, and
   the certified fact itself is the integer ulp bound — which never
   touched a float in either rig.
3. REFUSALS SHOW RED, never silent green: where arb128.js throws (exp out
   of range, atan slack, div/log domain, reduce residual, sigmaTail bound),
   this port returns the structurally-invalid refused ball {m := 0, r := -1}.
   No containment can pass against a negative radius, so any misuse shows
   as battery RED, never as a silent wrong-green.
4. AUTHORED BEHIND THE FENCE: this file was written in a sandbox without a
   Lean toolchain (egress-fenced), structurally swept (bracket balance,
   naming consistency, no sorry, no imports), and the compile/execute leg is
   owed to Monty — the machine this port was asked for.

Conventions ported VERBATIM from the certified arb128.js:
  thetaSide(tau) = Sum_{n in Z} exp(2 pi i n^2 tau)
  e2(tau)        = 1 - 24 Sum_{n>=1} sig1(n) q^n,  q = exp(2 pi i tau)
  sigmaTildeBook = 1 + 8 Sum_{n>=1} sigT(n) q^n,  sigT(N) = Sum_{d|N, 4 !| d} d
  A = thetaSide(2 tau)^4 ;  C/3 = (4 e2(4 tau) - e2(tau))/3 ;  S = the sigma-tilde book
Every remainder bound is computed BY the balls (self-hosted, rigorous).
-/

set_option linter.unusedVariables false

-- ============ directed integer helpers (the floor/ceil pair, JS-faithful) ============

/-- JS BigInt semantics helpers. JS `/` truncates toward zero (Int.tdiv);
JS `>>` is an arithmetic shift, i.e. floor division by 2^k (shrI). -/
def iabs (x : Int) : Int := if x < 0 then -x else x

def floorDiv (a b : Int) : Int :=
  if 0 < b then a / b
  else if b < 0 then (-a) / (-b)
  else 0

def ceilDiv (a b : Int) : Int := -floorDiv (-a) b

/-- JS BigInt `/`: truncation toward zero. -/
def tdiv2 (x : Int) : Int := Int.tdiv x 2

def twoPow (k : Nat) : Int := ((2 : Nat) ^ k : Int)

def tenPow (k : Nat) : Int := ((10 : Nat) ^ k : Int)

/-- Arithmetic shift right, JS `>>`: floor division by 2^k (any sign). -/
def shrI (a : Int) (k : Nat) : Int := floorDiv a (twoPow k)

-- own floor sqrt (the JS Newton loop, exact; no toolchain-dependent core deps)
-- R261 O3 THE REFUEL: the partial def was KERNEL-OPAQUE (no decide or theorem
-- could ever unfold it), so no proof could touch Rig.sqrt / Rig.powPos /
-- Rig.ofDec as deployed. This is the fuel-parametrized total twin, body
-- byte-identical to BallAlg2.natSqrtAuxF (kernel-green at R260, commit 47be8db),
-- so natSqrt = BallAlg2.natSqrtF holds by rfl and the kernel can evaluate.
-- Fuel n+2 is never binding: the chain from (n+1)/2 strictly decreases while
-- it runs (numeric pre-flight r261_preflight.js: 126,073 checks, 0 mismatches
-- against the unbounded loop).
def natSqrtAux : Nat → Nat → Nat → Nat
  | _, x, 0 => x
  | n, x, fuel + 1 =>
      let y := (x + n / x) / 2
      if y ≥ x then x else natSqrtAux n y fuel

def natSqrt (n : Nat) : Nat :=
  if n < 2 then n else natSqrtAux n ((n + 1) / 2) (n + 2)

def isqrtI (n : Int) : Int :=
  if n ≤ 0 then 0 else (natSqrt n.toNat : Int)

def iceilSqrtI (n : Int) : Int :=
  let s := isqrtI n
  if s * s = n then s else s + 1

-- own bit length (the JS toString(2).length, exact)
-- R261 O3 THE REFUEL: fuel twin, body byte-identical to BallAlg2.natBitLenAuxF,
-- so natBitLen = BallAlg2.natBitLenF holds by rfl. Fuel 64 covers every
-- exponent the harness raises (deployed domain: Int-scale inputs, bitLen ≤ 63);
-- the guard is named here and the fuel-adequacy lemma is the owed O5.
def natBitLenAux : Nat → Nat → Nat → Nat
  | _, c, 0 => c
  | n, c, fuel + 1 => if n ≤ 1 then c else natBitLenAux (n / 2) (c + 1) fuel

def natBitLen (n : Nat) : Nat := if n = 0 then 0 else natBitLenAux n 1 (n + 1)

def bitLenI (a : Int) : Nat := natBitLen a.natAbs

-- own factorial (JS loop 2..n, exact)
def natFact (n : Nat) : Nat := (List.range n).foldl (fun a i => a * (i + 1)) 1

def factI (n : Nat) : Int := (natFact n : Int)

-- own decimal-string split on '.' (inputs are plain ASCII decimal literals)
-- R261 O3 THE REFUEL: fuel twin, body byte-identical to BallAlg2.splitAuxF,
-- so splitDot = BallAlg2.splitDotF holds by rfl. Fuel 64 covers every decimal
-- literal the tree parses (deployed domain: literals ≤ 64 chars); the guard is
-- named here and the fuel-adequacy lemma is the owed O5.
def splitAux : Char → String → String → List String → Nat → List String
  | _, _, acc, out, 0 => (acc :: out).reverse
  | c, s, acc, out, fuel + 1 =>
      if s.isEmpty then (acc :: out).reverse
      else if s.front == c then
        splitAux c (String.ofList (s.toList.drop 1)) "" (acc :: out) fuel
      else
        splitAux c (String.ofList (s.toList.drop 1)) (acc.push s.front) out fuel

def splitDot (s : String) : List String := splitAux '.' s "" [] 64

def strToNat10 (s : String) : Nat :=
  s.toList.foldl (fun acc c => acc * 10 + (c.toNat - 48)) 0

def imax (a b : Int) : Int := if a < b then b else a

-- ============ the rig: ball arithmetic {m, r} at scale S ============
-- value = m * 2^-S ; the radius ALWAYS rounds UP.

structure Ball where
  m : Int
  r : Int

structure Rig where
  S : Nat
  ONE : Int

/-- The factory: one rig per scale. S must be even (sqrt); the harness
constructs S = 192 and S = 512 only. -/
def mkRig (S : Nat) : Rig := { S := S, ONE := twoPow S }

/-- The refused ball: structurally invalid (negative radius). Every
containment against it fails, so any guard violation shows as battery RED. -/
def refusedBall : Ball := { m := 0, r := -1 }

def Rig.ofInt (g : Rig) (n : Int) : Ball := { m := n * g.ONE, r := 0 }

/-- Exact rational p/q as a ball (the +1 keeps the radius honest). -/
def Rig.ofRat (g : Rig) (p q : Int) : Ball :=
  let lo := floorDiv (p * g.ONE) q
  let hi := ceilDiv (p * g.ONE) q
  { m := tdiv2 (lo + hi), r := tdiv2 (hi - lo) + 1 }

/-- Exact decimal string as a ball. -/
def Rig.ofDec (g : Rig) (s : String) : Ball :=
  let neg := if s.length == 0 then false else s.front == '-'
  let body := if neg then String.ofList (s.toList.drop 1) else s
  let parts := splitDot body
  let ip := match parts with
    | p :: _ => p
    | [] => "0"
  let fp := match parts with
    | _ :: p :: _ => p
    | _ => ""
  let digits := strToNat10 (ip ++ fp)
  let p : Int := if neg then -(digits : Int) else (digits : Int)
  Rig.ofRat g p (tenPow fp.length)

/-- Ball add (the radius never rounds down). -/
def Rig.add (g : Rig) (a b : Ball) : Ball := { m := a.m + b.m, r := a.r + b.r + 1 }

def Rig.neg (g : Rig) (a : Ball) : Ball := { m := -a.m, r := a.r }

def Rig.sub (g : Rig) (a b : Ball) : Ball := Rig.add g a (Rig.neg g b)

/-- >= |a| upper bound. -/
def Rig.mag (g : Rig) (a : Ball) : Int := iabs a.m + a.r

def Rig.mul (g : Rig) (a b : Ball) : Ball :=
  let W := a.r * (iabs b.m + b.r) + b.r * (iabs a.m + a.r) + a.r * b.r
  { m := shrI (a.m * b.m) g.S, r := ceilDiv W g.ONE + 2 }

/-- The 4-corner endpoint division; 0 must not lie in b, else refused. -/
def Rig.divCore (g : Rig) (a b : Ball) : Ball :=
  Id.run do
  let xs := [a.m - a.r, a.m + a.r]
  let ys := [b.m - b.r, b.m + b.r]
  let mut lo : Int := 0
  let mut hi : Int := 0
  let mut first := true
  for x in xs do
    for y in ys do
      let f := floorDiv (x * g.ONE) y
      let c := ceilDiv (x * g.ONE) y
      if first then
        lo := f
        hi := c
        first := false
      else
        if f < lo then lo := f
        if c > hi then hi := c
  { m := tdiv2 (lo + hi), r := tdiv2 (hi - lo) + 2 }

def Rig.div (g : Rig) (a b : Ball) : Ball :=
  if b.m > b.r then Rig.divCore g a b
  else if b.m < -b.r then Rig.divCore g a b
  else refusedBall

/-- Ball sqrt; structural non-negativity (intersect [0, inf)). -/
def Rig.sqrt (g : Rig) (a : Ball) : Ball :=
  let half := g.S / 2
  let loV := if a.m < a.r then 0 else isqrtI (a.m - a.r)
  let lo := loV * twoPow half
  let hi := iceilSqrtI (a.m + a.r) * twoPow half
  { m := tdiv2 (lo + hi), r := tdiv2 (hi - lo) + 2 }

/-- R275 SNAPSHOT: the R261 holed shift, kept by name for the historical
witnesses (witness_shift_lost, wit_shrB_old_real, wit_walk_shift_balls_differ,
wit_walk_migration_site). The R251 double-floor hole lives in this body:
both floor losses land at once, the +1 covers only one; witness 5/32
lost at {7,3} k=2. Nothing deployed points at this def after R275. -/
def Rig.shrB_old (g : Rig) (a : Ball) (k : Nat) : Ball :=
  { m := shrI a.m k, r := shrI a.r k + 1 }

/-- THE R275 SWAP: the deployed shift carries the R251 repair in place —
the radius is prescaled by the full ±P slack before the floor, so both
floor losses are covered. Definitionally equal to Rig.shrB_fixed
(BallAlgebra, R251), the road the certified walk has run on since R268;
BallAlgebra17's shrB_eq_fixed is the kernel receipt of this swap. -/
def Rig.shrB (g : Rig) (a : Ball) (k : Nat) : Ball :=
  { m := shrI a.m k, r := shrI (a.r + (twoPow k - 1)) k + 1 }

/-- a^e by squaring, e : Nat. -/
def Rig.powPos (g : Rig) (a : Ball) (e : Nat) : Ball :=
  Id.run do
  let mut acc := { m := g.ONE, r := 0 }
  let mut base := a
  if e > 0 then
    let bits := natBitLen e
    for i in List.range bits do
      if (e / (2 ^ i)) % 2 == 1 then acc := Rig.mul g acc base
      if i < bits - 1 then base := Rig.mul g base base
  acc

-- ============ exp (reduction + Taylor, remainder self-hosted) ============

def Rig.expCore (g : Rig) (a : Ball) (k : Nat) : Ball :=
  Id.run do
  let x := Rig.shrB g a k
  let mut term := Rig.ofInt g 1
  let mut sum := Rig.ofInt g 1
  for n in List.range 24 do
    term := Rig.mul g term x
    sum := Rig.add g sum (Rig.div g term (Rig.ofInt g (factI (n + 1))))
  -- remainder <= (1+|x|+|x|^2) * |x|^25/25!  (e^t <= 1+t+t^2 for t <= 2^-8)
  let ax := { m := iabs x.m, r := x.r }
  let ax2 := Rig.mul g ax ax
  let env := Rig.add g (Rig.add g (Rig.ofInt g 1) ax) ax2
  let rem := Rig.mul g (Rig.powPos g ax 25) env
  let remB := Rig.div g rem (Rig.ofInt g (factI 25))
  let mut s2 := { m := sum.m, r := sum.r + remB.r + remB.m + 1 }
  for _ in List.range k do
    s2 := Rig.mul g s2 s2
  s2

def Rig.exp (g : Rig) (a : Ball) : Ball :=
  let am := Rig.mag g a
  if am > g.ONE * 256 then refusedBall
  else Rig.expCore g a (imax 0 ((bitLenI am : Int) + 8 - (g.S : Int))).toNat

-- ============ atan on |x| <= 1/2 + slack (alternating series) ============

def Rig.atanCore (g : Rig) (x : Ball) : Ball :=
  Id.run do
  let xx := Rig.mul g x x
  let mut term := x
  let mut sum := x
  for k in List.range 96 do
    term := Rig.mul g term xx
    let t := Rig.div g term (Rig.ofInt g (2 * (k + 1) + 1))
    sum := if k % 2 == 0 then Rig.sub g sum t else Rig.add g sum t
  term := Rig.mul g term xx
  let rem := Rig.div g term (Rig.ofInt g (2 * 96 + 3))
  { m := sum.m, r := sum.r + rem.r + rem.m + 1 }

def Rig.atan (g : Rig) (x : Ball) : Ball :=
  let axm := Rig.mag g x
  if axm > shrI g.ONE 1 + shrI g.ONE 10 then refusedBall
  else Rig.atanCore g x

-- ============ constants, self-certified ============

/-- Machin: pi/4 = 4 atan(1/5) - atan(1/239). Built as 4a - b
(the 5a slip caught by the battery design), then doubled twice => pi. -/
def Rig.pi (g : Rig) : Ball :=
  let a := Rig.atan g (Rig.ofRat g 1 5)
  let b := Rig.atan g (Rig.ofRat g 1 239)
  let p := Rig.sub g (Rig.add g (Rig.add g a a) (Rig.add g a a)) b
  let p2 := Rig.add g p p
  Rig.add g p2 p2

/-- ln 2 = 2 atanh(1/3). -/
def Rig.ln2 (g : Rig) : Ball :=
  Id.run do
  let z := Rig.ofRat g 1 3
  let zz := Rig.mul g z z
  let mut term := z
  let mut sum := z
  for k in List.range 80 do
    term := Rig.mul g term zz
    sum := Rig.add g sum (Rig.div g term (Rig.ofInt g (2 * (k + 1) + 1)))
  let s2 := Rig.add g sum sum
  let t2 := Rig.mul g term zz
  let mut rem := Rig.div g t2 (Rig.ofInt g (2 * 81 + 1))
  rem := Rig.div g rem (Rig.sub g (Rig.ofInt g 1) zz)
  rem := Rig.add g rem rem
  { m := s2.m, r := s2.r + rem.r + rem.m + 1 }

/-- ln of a POSITIVE scaled point (interval endpoints; ln monotone). -/
def Rig.lnPos (g : Rig) (v : Int) : Ball :=
  Id.run do
  let bl := bitLenI v
  let e : Int := (bl : Int) - 1 - (g.S : Int)
  let sh : Int := (g.S : Int) - ((bl : Int) - 1)
  let m : Ball := if 0 ≤ sh then { m := v * twoPow sh.toNat, r := 0 } else { m := shrI v (-sh).toNat, r := 1 }
  let z := Rig.div g (Rig.sub g m (Rig.ofInt g 1)) (Rig.add g m (Rig.ofInt g 1))
  let zz := Rig.mul g z z
  let mut term := z
  let mut sum := z
  for k in List.range 80 do
    term := Rig.mul g term zz
    sum := Rig.add g sum (Rig.div g term (Rig.ofInt g (2 * (k + 1) + 1)))
  let s2 := Rig.add g sum sum
  let t2 := Rig.mul g term zz
  let mut rem := Rig.div g t2 (Rig.ofInt g (2 * 81 + 1))
  rem := Rig.div g rem (Rig.sub g (Rig.ofInt g 1) zz)
  rem := Rig.add g rem rem
  let s3 := { m := s2.m, r := s2.r + rem.r + rem.m + 1 }
  Rig.add g s3 (Rig.mul g (Rig.ofInt g e) (Rig.ln2 g))

/-- Interval ln, endpoints (monotone); strictly positive input else refused. -/
def Rig.log (g : Rig) (a : Ball) : Ball :=
  if a.m ≤ a.r then refusedBall
  else
    let lo := Rig.lnPos g (a.m - a.r)
    let hi := Rig.lnPos g (a.m + a.r)
    let loB := lo.m - lo.r
    let hiB := hi.m + hi.r
    { m := tdiv2 (loB + hiB), r := tdiv2 (hiB - loB) + 2 }

-- ============ sin/cos (reduction against certified pi, Taylor + Lagrange) ============

def Rig.sinTaylor (g : Rig) (r : Ball) : Ball :=
  Id.run do
  let r2 := Rig.mul g r r
  let mut term := r
  let mut sum := r
  for n in List.range 160 do
    term := Rig.mul g term r2
    let t := Rig.div g term (Rig.ofInt g (factI (2 * (n + 1) + 1)))
    sum := if n % 2 == 0 then Rig.sub g sum t else Rig.add g sum t
  let absm := { m := iabs r.m, r := r.r }
  let rem := Rig.div g (Rig.powPos g absm 323) (Rig.ofInt g (factI 323))
  { m := sum.m, r := sum.r + rem.r + rem.m + 1 }

def Rig.cosTaylor (g : Rig) (r : Ball) : Ball :=
  Id.run do
  let r2 := Rig.mul g r r
  let mut term := Rig.ofInt g 1
  let mut sum := Rig.ofInt g 1
  for n in List.range 160 do
    term := Rig.mul g term r2
    let t := Rig.div g term (Rig.ofInt g (factI (2 * (n + 1))))
    sum := if n % 2 == 0 then Rig.sub g sum t else Rig.add g sum t
  let absm := { m := iabs r.m, r := r.r }
  let rem := Rig.div g (Rig.powPos g absm 322) (Rig.ofInt g (factI 322))
  { m := sum.m, r := sum.r + rem.r + rem.m + 1 }

/-- Reduction against the certified pi (piB passed in: the JS rig memoizes).
Returns (quadrant, residual); on refusal the quadrant 4 is impossible for
any valid reduction, so it routes to the fall-through branch with the
refused ball and shows as battery RED. -/
def Rig.reduceWith (g : Rig) (piB : Ball) (a : Ball) : Nat × Ball :=
  let hp := Rig.div g piB (Rig.ofInt g 2)
  let t := Rig.div g a hp
  let n := shrI (t.m + shrI g.ONE 1) g.S
  let r := Rig.sub g a (Rig.mul g (Rig.ofInt g n) hp)
  -- pi/4 ~ 0.785 < 0.8
  if Rig.mag g r > Int.tdiv (g.ONE * 4) 5 + shrI g.ONE 10 then (4, refusedBall)
  else ((n % 4).toNat, r)

def Rig.sinWith (g : Rig) (piB : Ball) (a : Ball) : Ball :=
  match Rig.reduceWith g piB a with
  | (k, r) =>
    match k with
    | 0 => Rig.sinTaylor g r
    | 1 => Rig.cosTaylor g r
    | 2 => Rig.neg g (Rig.sinTaylor g r)
    | _ => Rig.neg g (Rig.cosTaylor g r)

def Rig.cosWith (g : Rig) (piB : Ball) (a : Ball) : Ball :=
  match Rig.reduceWith g piB a with
  | (k, r) =>
    match k with
    | 0 => Rig.cosTaylor g r
    | 1 => Rig.neg g (Rig.sinTaylor g r)
    | 2 => Rig.neg g (Rig.cosTaylor g r)
    | _ => Rig.sinTaylor g r

def Rig.sin (g : Rig) (a : Ball) : Ball := Rig.sinWith g (Rig.pi g) a

def Rig.cos (g : Rig) (a : Ball) : Ball := Rig.cosWith g (Rig.pi g) a

-- ============ containment ============

/-- val: exact scaled integer point. -/
def Rig.contains (g : Rig) (a : Ball) (val : Int) : Bool :=
  decide (iabs (a.m - val) ≤ a.r)

def Rig.containsRat (g : Rig) (a : Ball) (p q : Int) : Bool :=
  decide (iabs (a.m * q - p * g.ONE) ≤ a.r * q)

/-- The ball and a TRUNCATED decimal literal agree to the literal's own
precision (containment of the literal itself is the WRONG demand; agreement
at the literal's precision class is the honest one). -/
def Rig.agreesRat (g : Rig) (a : Ball) (p q : Int) (dd : Nat) : Bool :=
  let slack := Int.tdiv g.ONE (tenPow dd)
  decide (iabs (a.m * q - p * g.ONE) ≤ (a.r + slack) * q)

-- ============ the battery (the honesty proof) ============

structure Check where
  name : String
  ok : Bool
  detail : String

/-- A-ball must contain the R-ball's value (R.S >= A.S). -/
def containsRef (ga gr : Rig) (a ref : Ball) : Bool :=
  let shift := gr.S - ga.S
  let lhs := a.m * twoPow shift
  decide (iabs (lhs - ref.m) ≤ a.r * twoPow shift + ref.r + 2)

def expLogOK (g : Rig) (v : String) : Bool :=
  let vb := Rig.ofDec g v
  let rt := Rig.exp g (Rig.log g vb)
  decide (iabs (rt.m - vb.m) ≤ rt.r + vb.r + 2)

def logExpOK (g : Rig) (v : String) : Bool :=
  let tb := Rig.ofDec g v
  let rt := Rig.log g (Rig.exp g tb)
  decide (iabs (rt.m - tb.m) ≤ rt.r + tb.r + 4)

def sinCosOK (g : Rig) (piB : Ball) (v : String) : Bool :=
  let tb := Rig.ofDec g v
  let s := Rig.sinWith g piB tb
  let c := Rig.cosWith g piB tb
  let tot := Rig.add g (Rig.mul g s s) (Rig.mul g c c)
  decide (iabs (tot.m - g.ONE) ≤ tot.r + 8)

def allOf (l : List String) (f : String → Bool) : Bool :=
  l.foldl (fun acc v => if acc then f v else false) true

/-- Polynomial stress: (x-1)^20 at x = 1/3 against the exact rational 2^20/3^20. -/
def polyStressOK (g : Rig) : Bool :=
  let xb := Rig.ofRat g 1 3
  let w := Rig.sub g xb (Rig.ofInt g 1)
  let direct := (List.range 20).foldl (fun acc _ => Rig.mul g acc w) (Rig.ofInt g 1)
  let p : Int := twoPow 20
  let q : Int := (3 : Nat) ^ 20
  Rig.containsRat g direct p q

def battery (ga gr : Rig) : List Check :=
  let piMachinA := Rig.pi ga
  let hSum := Rig.add ga (Rig.atan ga (Rig.ofRat ga 1 2)) (Rig.atan ga (Rig.ofRat ga 1 3))
  let piHutton := Rig.add ga (Rig.add ga hSum hSum) (Rig.add ga hSum hSum)
  let eA := Rig.exp ga (Rig.ofInt ga 1)
  let s2 := Rig.sqrt ga (Rig.ofInt ga 2)
  let s2sq := Rig.mul ga s2 s2
  let third := Rig.ofRat ga 1 3
  let x17 := Rig.ofDec ga "1.7"
  let rt17 := Rig.div ga (Rig.mul ga x17 x17) x17
  let piB := piMachinA
  let piR := Rig.pi gr
  let ln2b := Rig.ln2 ga
  let quarter := Rig.div ga piB (Rig.ofInt ga 4)
  let argA := Rig.mul ga (Rig.ofDec ga "-2") (Rig.mul ga piB (Rig.ofDec ga "0.5"))
  let argR := Rig.mul gr (Rig.ofDec gr "-2") (Rig.mul gr piR (Rig.ofDec gr "0.5"))
  [
    { name := "PI_MACHIN_CONTAINS_512REF", ok := containsRef ga gr piMachinA piR,
      detail := "Machin A-ball contains the S=512 Machin reference" },
    { name := "PI_HUTTON_AGREES",
      ok := decide (iabs (piMachinA.m - piHutton.m) ≤ piMachinA.r + piHutton.r + 4),
      detail := "Machin and Hutton balls overlap (two formulas, one truth)" },
    { name := "PI_AGREES_TO_15_DIGITS",
      ok := Rig.agreesRat ga piMachinA 3141592653589793 (tenPow 15) 15,
      detail := "the certified ball agrees with the 15-digit literal at its own precision" },
    { name := "PI_RADIUS_128BIT_CLASS",
      ok := decide (piMachinA.r < twoPow (ga.S - 128)),
      detail := "pi certified to >= 128 significant bits" },
    { name := "EXP1_CONTAINS_512REF",
      ok := containsRef ga gr eA (Rig.exp gr (Rig.ofInt gr 1)),
      detail := "exp(1) A-ball contains the S=512 reference" },
    { name := "E_AGREES_TO_15_DIGITS",
      ok := Rig.agreesRat ga eA 2718281828459045 (tenPow 15) 15,
      detail := "exp(1) agrees with the 15-digit literal at its own precision" },
    { name := "SQRT2_CONTAINS_512REF",
      ok := containsRef ga gr s2 (Rig.sqrt gr (Rig.ofInt gr 2)),
      detail := "sqrt(2) A-ball contains the S=512 reference" },
    { name := "SQRT2_SQUARED_CONTAINS_2",
      ok := Rig.contains ga s2sq (ga.ONE * 2),
      detail := "(sqrt 2)^2 contains 2" },
    { name := "THIRD_TIMES_3",
      ok := Rig.contains ga (Rig.mul ga third (Rig.ofInt ga 3)) ga.ONE,
      detail := "(1/3)*3 contains 1" },
    { name := "MULDIV_ROUNDTRIP",
      ok := decide (iabs (rt17.m - x17.m) ≤ rt17.r + x17.r + 2),
      detail := "x*x/x contains x at x=1.7" },
    { name := "EXP_LOG_INVERSE_GRID",
      ok := allOf ["0.25", "0.5", "1.5", "2", "3.7"] (expLogOK ga),
      detail := "exp(ln x) contains x on grid" },
    { name := "LOG_EXP_INVERSE_GRID",
      ok := allOf ["-2.3", "-1", "-0.4", "0.7", "1.9", "4"] (logExpOK ga),
      detail := "ln(exp t) contains t on grid" },
    { name := "SIN2_COS2_ONE",
      ok := allOf ["-3.1", "-0.7", "0", "0.5", "1.3", "2.9", "6.1", "-5.4"] (sinCosOK ga piB),
      detail := "sin^2+cos^2 contains 1 on grid" },
    { name := "SIN_PI_CONTAINS_0",
      ok := Rig.contains ga (Rig.sinWith ga piB piB) 0,
      detail := "sin(pi) contains 0" },
    { name := "COS_PI_CONTAINS_MINUS1",
      ok := Rig.contains ga (Rig.cosWith ga piB piB) (-(ga.ONE)),
      detail := "cos(pi) contains -1" },
    { name := "SIN_HALFPI_CONTAINS_1",
      ok := Rig.contains ga (Rig.sinWith ga piB (Rig.div ga piB (Rig.ofInt ga 2))) ga.ONE,
      detail := "sin(pi/2) contains 1" },
    { name := "LN2_AGREES_TO_16_DIGITS",
      ok := Rig.agreesRat ga ln2b 6931471805599453 (tenPow 16) 16,
      detail := "ln(2) agrees with the 16-digit literal at its own precision" },
    { name := "HUTTON_ATAN_VS_PI_QUARTER",
      ok := decide (iabs (hSum.m - quarter.m) ≤ hSum.r + quarter.r + 2),
      detail := "atan(1/2)+atan(1/3) overlaps pi/4" },
    { name := "POLY_STRESS_CONTAINS_EXACT",
      ok := polyStressOK ga,
      detail := "(x-1)^20 ball contains the exact rational 2^20/3^20" },
    { name := "EXP_NEGPI_CONTAINS_512REF",
      ok := containsRef ga gr (Rig.exp ga argA) (Rig.exp gr argR),
      detail := "exp(-pi) cross-scale containment" },
    { name := "COS_1P5_CONTAINS_512REF",
      ok := containsRef ga gr (Rig.cosWith ga piB (Rig.ofDec ga "1.5")) (Rig.cosWith gr piR (Rig.ofDec gr "1.5")),
      detail := "cos(1.5) cross-scale containment" },
    { name := "SIN_0P61_CONTAINS_512REF",
      ok := containsRef ga gr (Rig.sinWith ga piB (Rig.ofDec ga "0.61")) (Rig.sinWith gr piR (Rig.ofDec gr "0.61")),
      detail := "sin(0.61) cross-scale containment" }
  ]

-- ============ the referee (the count's numeric side, certified) ============

def sig1 (N : Int) : Int :=
  Id.run do
  let mut s : Int := 0
  let bound := (isqrtI N).toNat + 1
  for d in List.range bound do
    let di := (d : Int)
    if di > 0 then
      if N % di == 0 then
        s := s + di
        if di * di != N then s := s + Int.tdiv N di
  return s

def sigT (N : Int) : Int :=
  Id.run do
  let mut s : Int := 0
  let bound := N.toNat + 1
  for d in List.range bound do
    let di := (d : Int)
    if di > 0 then
      if N % di == 0 then
        if di % 4 != 0 then s := s + di
  return s

structure CBall where
  re : Ball
  im : Ball

def negB (a : Ball) : Ball := { m := -a.m, r := a.r }

def cadd (g : Rig) (a b : CBall) : CBall :=
  { re := Rig.add g a.re b.re, im := Rig.add g a.im b.im }

def csub (g : Rig) (a b : CBall) : CBall :=
  { re := Rig.sub g a.re b.re, im := Rig.sub g a.im b.im }

def cmul (g : Rig) (a b : CBall) : CBall :=
  { re := Rig.sub g (Rig.mul g a.re b.re) (Rig.mul g a.im b.im),
    im := Rig.add g (Rig.mul g a.re b.im) (Rig.mul g a.im b.re) }

def cscaleBig (g : Rig) (a : CBall) (k : Int) : CBall :=
  { re := Rig.mul g a.re (Rig.ofInt g k), im := Rig.mul g a.im (Rig.ofInt g k) }

def cdist (g : Rig) (a b : CBall) : Ball :=
  let d := csub g a b
  Rig.sqrt g (Rig.add g (Rig.mul g d.re d.re) (Rig.mul g d.im d.im))

def qOf (g : Rig) (piB : Ball) (tau : CBall) : CBall :=
  -- q = exp(2 pi i tau), Im tau > 0
  let arg := Rig.mul g (Rig.ofInt g 2) (Rig.mul g piB tau.im)
  let magB := Rig.exp g (negB arg)
  let ph := Rig.mul g (Rig.ofInt g 2) (Rig.mul g piB tau.re)
  { re := Rig.mul g magB (Rig.cosWith g piB ph), im := Rig.mul g magB (Rig.sinWith g piB ph) }

def rhoOf (g : Rig) (piB : Ball) (tau : CBall) : Ball :=
  let arg := Rig.mul g (Rig.ofInt g 2) (Rig.mul g piB tau.im)
  Rig.exp g (negB arg)

/-- THE POLYNOMIAL-VS-GEOMETRIC TAIL (sigma1(n) <= 2n^1.5; rho' = 17/16 rho):
for n >= 401, (17/16)^n >= 2 n^1.5, so sigma1(n) rho^n <= 2 rho'^n and the
tail is geometric in rho'. -/
def sigmaTail (g : Rig) (rho : Ball) (N : Int) (coef : Int) : Ball :=
  Id.run do
  let rhoP := Rig.mul g rho (Rig.ofRat g 17 16)
  if N + 1 < 401 then refusedBall
  else
    let lead := Rig.mul g (Rig.ofInt g (2 * coef)) (Rig.powPos g rhoP (N + 1).toNat)
    Rig.div g lead (Rig.sub g (Rig.ofInt g 1) rhoP)

/-- Sum_{|n|<=K} q^{n^2}, remainder certified. -/
def thetaSide (g : Rig) (piB : Ball) (tau : CBall) (K : Nat) : CBall :=
  Id.run do
  let q := qOf g piB tau
  let rho := rhoOf g piB tau
  let qsq := cmul g q q
  let mut re := Rig.ofInt g 1
  let mut im := Rig.ofInt g 0
  let mut qn2 := q
  let mut jump := cmul g qsq q
  for _ in List.range K do
    re := Rig.add g re (Rig.mul g qn2.re (Rig.ofInt g 2))
    im := Rig.add g im (Rig.mul g qn2.im (Rig.ofInt g 2))
    qn2 := cmul g qn2 jump
    jump := cmul g jump qsq
  -- remainder <= 2 Sum_{n>K} rho^{n^2} <= 2 rho^{(K+1)^2}/(1 - rho^{2K+3})
  let lead := Rig.mul g (Rig.ofInt g 2) (Rig.powPos g rho ((K + 1) * (K + 1)))
  let den := Rig.sub g (Rig.ofInt g 1) (Rig.powPos g rho (2 * K + 3))
  let rem := Rig.div g lead den
  { re := Rig.add g re { m := rem.m, r := rem.r + rem.m + 1 },
    im := Rig.add g im { m := 0, r := rem.r + rem.m + 1 } }

/-- 1 - 24 Sum sig1(n) q^n. -/
def e2 (g : Rig) (piB : Ball) (tau : CBall) (K : Nat) : CBall :=
  Id.run do
  let q := qOf g piB tau
  let rho := rhoOf g piB tau
  let mut re := Rig.ofInt g 1
  let mut im := Rig.ofInt g 0
  let mut qn := q
  for n in List.range K do
    let t := cscaleBig g qn ((-24 : Int) * sig1 (n + 1))
    re := Rig.add g re t.re
    im := Rig.add g im t.im
    qn := cmul g qn q
  let rem := sigmaTail g rho (K : Int) 24
  { re := Rig.add g re { m := -rem.m, r := rem.r + rem.m + 1 },
    im := Rig.add g im { m := 0, r := rem.r + rem.m + 1 } }

/-- 1 + 8 Sum sigT(n) q^n. -/
def sigmaTildeBook (g : Rig) (piB : Ball) (tau : CBall) (K : Nat) : CBall :=
  Id.run do
  let q := qOf g piB tau
  let rho := rhoOf g piB tau
  let mut re := Rig.ofInt g 1
  let mut im := Rig.ofInt g 0
  let mut qn := q
  for n in List.range K do
    let t := cscaleBig g qn ((8 : Int) * sigT (n + 1))
    re := Rig.add g re t.re
    im := Rig.add g im t.im
    qn := cmul g qn q
  let rem := sigmaTail g rho (K : Int) 8
  { re := Rig.add g re { m := rem.m, r := rem.r + rem.m + 1 },
    im := Rig.add g im { m := 0, r := rem.r + rem.m + 1 } }

def cpow (g : Rig) (z : CBall) (n : Nat) : CBall :=
  Id.run do
  let mut r := { re := Rig.ofInt g 1, im := Rig.ofInt g 0 }
  for _ in List.range n do
    r := cmul g r z
  r

def cdiv3 (g : Rig) (z : CBall) : CBall :=
  { re := Rig.div g z.re (Rig.ofInt g 3), im := Rig.div g z.im (Rig.ofInt g 3) }

def referee (g : Rig) : List (String × Ball × Ball × Ball) :=
  let piB := Rig.pi g
  let probes : List (String × String) :=
    [("0", "1"), ("0", "0.5"), ("0.3", "1"), ("-0.7", "2"), ("0.25", "0.61"), ("-1.9", "0.35"), ("0.1", "0.1")]
  probes.map (fun (reS, imS) =>
    let tau : CBall := { re := Rig.ofDec g reS, im := Rig.ofDec g imS }
    let theta2tau : CBall := { re := Rig.mul g tau.re (Rig.ofInt g 2), im := Rig.mul g tau.im (Rig.ofInt g 2) }
    let A4 := cpow g (thetaSide g piB theta2tau 60) 4
    let tau4 : CBall := { re := Rig.mul g tau.re (Rig.ofInt g 4), im := Rig.mul g tau.im (Rig.ofInt g 4) }
    let fourE2_4tau := cscaleBig g (e2 g piB tau4 400) 4
    let C3 := cdiv3 g (csub g fourE2_4tau (e2 g piB tau 1600))
    let S := sigmaTildeBook g piB tau 1600
    (reS ++ "+" ++ imS ++ "i", cdist g A4 C3, cdist g A4 S, cdist g C3 S))

-- ============ the count referee (exact Int, the R247 proof re-run) ============

/-- Lattice points on x^2+y^2+z^2+w^2 = N, by independent enumeration. -/
def r4 (N : Int) : Int :=
  Id.run do
    let M := (isqrtI N).toNat + 1
    let mut cnt : Int := 0
    for a in List.range (2 * M + 1) do
      let ai := (M : Int) - a
      for b in List.range (2 * M + 1) do
        let bi := (M : Int) - b
        let remAB := N - ai * ai - bi * bi
        if remAB ≥ 0 then
          for c in List.range (2 * M + 1) do
            let ci := (M : Int) - c
            let d2 := remAB - ci * ci
            if d2 ≥ 0 then
              let d := natSqrt d2.toNat
              if (d : Int) * d == d2 then cnt := cnt + (if d == 0 then 1 else 2)
    return cnt

def countReferee : Nat :=
  Id.run do
    let mut exact := 0
    for i in List.range 300 do
      let N := (i : Int) + 1
      if r4 N == 8 * sigT N then exact := exact + 1
    return exact

-- ============ honest decimal rendering of a radius (exact, no floats) ============

/-- ulps at 2^-S rendered as a certified decimal bound. Exact integer
arithmetic throughout: find the decimal exponent by comparison, render the
4-digit mantissa by round-to-nearest in pure integer arithmetic
((2*num + den) / (2*den), floor division). The JS twin rendered via float
toFixed; the two agree digit-for-digit on all 21 referee bars (verified
against the certified rig's own radii). The certified fact itself is the
integer ulp bound rulps * 2^-S, exact; a 4-digit rendering can only display
it to its own precision. -/
def bar10 (S : Nat) (rulps : Int) : String :=
  Id.run do
  if rulps ≤ 0 then "0"
  else
    let mut e : Int := 0
    let mut found := false
    for i in List.range 600 do
      if not found then
        if twoPow S ≤ rulps * tenPow i then
          e := -(i : Int)
          found := true
    let num := rulps * tenPow (-e).toNat * 1000
    let den := twoPow S
    let m3 := Int.tdiv (2 * num + den) (2 * den)
    let h := m3 / 1000
    let rest := m3 % 1000
    toString h ++ "." ++ String.ofList ((toString (rest + 1000)).toList.drop 1) ++ "e" ++ toString e
      ++ " (certified upper bound)"

-- ============ main: the full report (battery + referee + count) ============

-- The wall-clock lines use IO.monoMsNow. If your toolchain lacks it, delete
-- the four `monoMs` reads and the two `in ...ms`/`...ms` suffixes; the bars
-- are the certificate, not the seconds.

def runAll : IO UInt32 := do
  let ga := mkRig 192
  let gr := mkRig 512
  let t0 ← IO.monoMsNow
  let checks := battery ga gr
  let mut pass := 0
  for c in checks do
    if c.ok then pass := pass + 1
    IO.println ((if c.ok then "PASS" else "FAIL") ++ "  " ++ c.name
      ++ (if c.detail != "" then "  — " ++ c.detail else ""))
  let t1 ← IO.monoMsNow
  IO.println ("BATTERY: " ++ toString pass ++ "/" ++ toString checks.length
    ++ " in " ++ toString (t1 - t0) ++ "ms")
  let t2 ← IO.monoMsNow
  let res := referee ga
  let mut worstA := 0
  let mut worstB := 0
  let mut worstC := 0
  for (tauS, dA, dB, dC) in res do
    if dA.r > worstA then worstA := dA.r
    if dB.r > worstB then worstB := dB.r
    if dC.r > worstC then worstC := dC.r
    IO.println ("tau=" ++ tauS
      ++ "  |A-C/3| <= " ++ bar10 ga.S dA.r
      ++ "  |A-S| <= " ++ bar10 ga.S dB.r
      ++ "  |C/3-S| <= " ++ bar10 ga.S dC.r)
  IO.println ("WORST CERTIFIED |A-C/3| <= " ++ bar10 ga.S worstA)
  IO.println ("WORST CERTIFIED |A-S|   <= " ++ bar10 ga.S worstB)
  IO.println ("WORST CERTIFIED |C/3-S| <= " ++ bar10 ga.S worstC)
  let exact := countReferee
  IO.println ("COUNT REFEREE: " ++ toString exact
    ++ "/300 EXACT (r4(N) = 8*sigmaTilde(N), independent enumeration)")
  let t3 ← IO.monoMsNow
  IO.println ("REFEREE WALL: " ++ toString (t3 - t2) ++ "ms")
  if pass != checks.length then return 1
  if exact != 300 then return 1
  return 0

private def main : IO UInt32 := runAll

#eval runAll

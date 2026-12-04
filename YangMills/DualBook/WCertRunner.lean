/- R250 — THE WINDOW-CERTIFICATE RUNNER (Phase 1 Step 2, per Blueprint v2)
The runner that converts the Phase 0 MEASURED rows to DONE-with-certificate:
W(L) > 0 certified for L = 3..8 and strip positivity per BC sector, with explicit
guaranteed margins, in Lean 4 on the R249 interval harness.

WHAT THIS FILE CERTIFIES (per L = 3..8, all six in one run).
1. TEETH (exact integer checks on the embedded books): coefficient sums
   (W sums to 2^(L^2+1), each sector book to 2^(L^2)), degrees, exact synthetic
   deflation at t = -1 and t = +1 (multiplicities), and — at L = 3 — a full
   independent recompute: the transfer-matrix DP (htSucc/ltSucc/bookDP, ported
   verbatim from the certified node rig), the twist-aware sector DP, and the
   brute-force enumerations (512 configurations), all byte-equal to the tables.
2. WINDOW CERTIFICATE: on the four boundary circles |t| = rTlo, |t| = rThi,
   |s| = rSlo, |s| = rShi (dyadic radii k/4096 from the R72a measured testimony,
   padded by W_meas/6), the sample-point winding method certifies the bracket:
   winding 0 on both inner circles (no zeros inside the hole), positive winding
   on both outer circles (the first zero shells inside the window band).
   W_cert = artanh(rTlo) + ln(rSlo)/2 is then a certified LOWER bound on W(L),
   computed by the harness rig with a guaranteed error ball; the check is
   m - r > 0, i.e. W(L) >= W_cert > 0, with the ball printed in ulps @ 2^-192.
3. STRIP POSITIVITY PER SECTOR: for each BC sector (pp/ap/aa), the K-rectangle
   [klo, khi] x [-1/16, 1/16] (mapped by s = exp(-2K)) has winding 0 — the
   sector book has no zeros in the strip — and the real-axis covering-ball
   subdivision certifies the book is strictly positive on the certified band.
4. COUNT REFEREE: winding on the big circles |t| = 4, |s| = 4 equals the
   deflated degree Deff exactly (all roots inside, per the measured data),
   cross-checking degree and zero count per chart.
5. HASH COMMIT: the same FNV-1a batch lines as the node rig's receipt
   (r250_cert_receipt.txt), so the two runs are diffable by eye.

THE SAMPLE-POINT WINDING METHOD (why it is sound). The curve p(gamma(t)) is
sampled on an OFFSET dyadic grid (t_i = (i + 1/2)/N) so no sample ever lands
on a structurally real angle (theta = 0, pi, 2pi, where the image is exactly
real and its quadrant could never resolve). Each sample's image is a certified
ball; its quadrant is determined when the ball excludes both axes, and the
certified |p| lower bound is max(|re|-r, |im|-r) in ulps. A segment is accepted
when the certified arc bound P'(|z|)·|z|·|dt| (circle) or P'(|z|max)·2|z|max·dK
(rectangle) is BELOW the |p| lower bound at BOTH endpoints: every accepted step
then turns the image by strictly less than a quarter turn AND the whole
sub-arc stays a positive distance from 0. Rejected or undetermined segments
are refined by TERNARY third-points (never dyadic midpoints — refinement can
never re-create a structurally-aligned sample), rationals gcd-reduced so
denominators triple per level, depth-capped, refusal loud. Quarter-turn
counting over accepted steps gives the winding; a skip of 2 quarters refuses.

HONEST BORDERS OF THIS RUN.
1. The books are EMBEDDED TABLES (Phase 0 cell books, hash-committed below);
   the L=3 teeth recompute them independently from the DP and brute force, but
   L=4..8 are certified as tables (their DP recompute is queued work — the
   node rig did it, this Lean run trusts the hash-commit lineage).
2. COMPUTATIONAL certificate, not yet theorem-proven: the rig computes with
   guaranteed error bars and every acceptance is an explicit integer check,
   but the soundness lemmas of the ball algebra are the next mountain (R249
   border 1 carries over verbatim).
3. The radii schedule comes from the R72a MEASURED testimony (tMin/sMin/W);
   the certificates prove the bracket AROUND those measurements — the
   measurement's role is honest and printed, the proof's role is certified.
4. Refusals show RED and stop the battery, never silent green (R249 border 3).

HOW TO RUN (Monty, from Papa's basepath — the LIVE EXECUTION LEG):
  cd /home/monty/YangMills && lake build YangMills.DualBook.WCertRunner
  (builds YangMills.DualBook.IntervalHarness437 first, green at 0cb4662;
  this runner compile-green at f511eb3 on leanprover/lean4:v4.37.0-rc1).
  The battery now runs NATIVELY through the lean_exe target: WCertMain.lean
  (module YangMills.DualBook.WCertMain) owns the entry point; add to
  lakefile.lean:  lean_exe wcert where root := `YangMills.DualBook.WCertMain
  Then:  lake exe wcert  — all six L = 3..8, live per-L output, count
  referee, FNV-1a hash commit (expect c63587d0, exit 0). Split runs receipt
  subsets live:  lake exe wcert 3 4 5 6  then  lake exe wcert 7 8  (a split
  prints SPLIT RUN and gates no hash commit; the full run owes c63587d0).
  The interpreted #eval is REMOVED (it buffered all output and stalled 15-60
  minutes — Monty removed it for the clean f511eb3 build).

RESERVED ADDRESS: /home/monty/YangMills/YangMills/DualBook/WCertRunner.lean
(module YangMills.DualBook.WCertRunner). No imports beyond the harness. The
node twin (r250_cert.js + r250_state.json + r250_cert_receipt.txt) is the
byte-authority of the numbers this file re-derives; the FNV-1a hash commit
ties the two receipts together. -/

import YangMills.DualBook.IntervalHarness437

set_option linter.unusedVariables false

namespace WCert

-- ============ 1. exact helpers (Nat bit ops, gcd, rationals) ============

/-- Population count (port of the rig's popc, Nat version). -/
def popcN (x : Nat) : Nat := Id.run do
  let mut v := x
  let mut c := 0
  while v > 0 do
    c := c + v % 2
    v := v / 2
  c

/-- gcd of two Nats (Euclid; used to keep refined rationals reduced so the
depth cap measures true ternary depth, not squared denominators). -/
def gcdN (a b : Nat) : Nat := Id.run do
  let mut x := a
  let mut y := b
  while y > 0 do
    let t := x % y
    x := y
    y := t
  x

/-- A positive rational sample point t = n/d (d > 0), exact. -/
structure Tq where
  n : Int
  d : Int

/-- 4.37 wants Inhabited for the bracket-indexing teeth (Monty receipt, f511eb3). -/
instance : Inhabited Ball := ⟨⟨0, 0⟩⟩
instance : Inhabited CBall := ⟨⟨⟨0, 0⟩, ⟨0, 0⟩⟩⟩
instance : Inhabited Tq := ⟨⟨1, 1⟩⟩

/-- Add the period (for the cyclic wrap segment). -/
def shiftTq (t : Tq) (p : Tq) : Tq := { n := t.n * p.d + p.n * t.d, d := t.d * p.d }

/-- gcd-reduce a rational. -/
def reduceTq (t : Tq) : Tq :=
  let g := gcdN (Int.natAbs t.n) (Int.natAbs t.d)
  if g ≤ 1 then t else { n := t.n / g, d := t.d / g }

/-- Ternary third-points of [a, b] (never dyadic midpoints). Common-denominator
form exactly as the node rig: q1 = (2a+b)/3, q2 = (a+2b)/3, gcd-reduced. -/
def ternaryTq (a b : Tq) : Tq × Tq :=
  let can := a.n * b.d
  let cad := a.d * b.d
  let cbn := b.n * a.d
  let q1 := reduceTq { n := 2 * can + cbn, d := 3 * cad }
  let q2 := reduceTq { n := can + 2 * cbn, d := 3 * cad }
  (q1, q2)

/-- Comma splitter (the harness's splitAux with the separator argument). -/
def splitComma (s : String) : List String := splitAux ',' s "" []

/-- Book sum, degree, trimmed equality (exact Int). -/
def sumBook (b : List Int) : Int := b.foldl (· + ·) 0

def degBook (b : List Int) : Nat := b.length - 1

def trimBookL : List Int → List Int
  | [] => []
  | b => if b.length ≤ 1 then b
    else if b.getLast! == 0 then trimBookL (b.dropLast) else b

def eqBook (a b : List Int) : Bool := a == b

/-- Exact synthetic division of `b` by (t - rootSign) while the remainder is
zero; returns multiplicity and the fully-deflated book (port of deflateAt). -/
def deflateAt (b : List Int) (rootSign : Int) : Nat × List Int := Id.run do
  let mut cur := b
  let mut m := 0
  let mut go := true
  while go do
    -- remainder = cur(rootSign), Horner from the top
    let mut rem := 0
    for c in cur.reverse do
      rem := rem * rootSign + c
    if rem != 0 then go := false
    else
      let mut carry := 0
      let mut q : List Int := []
      for i in List.range (cur.length - 1) do
        let idx := cur.length - 1 - i
        carry := carry * rootSign + cur[idx]!
        q := carry :: q
      cur := q
      m := m + 1
      if cur.length == 0 then go := false
  (m, cur)

-- ============ 2. the L=3 independent teeth (DP + brute force, exact) ============

/-- htSucc port: even-subgraph (height) successor weights. Each u lists pairs
(v, w) with w one of the two possible column heights (popc(u)+Pv, popc(u)+L-Pv). -/
def htSuccL (L : Nat) : Array (List (Nat × Nat)) := Id.run do
  let n := 2 ^ L
  let mut out := Array.replicate n []
  for u in List.range n do
    let pu := popcN u
    let mut l : List (Nat × Nat) := []
    for v in List.range n do
      if pu % 2 == popcN v % 2 then
        let w := u ^^^ v
        let mut pv := 0
        for y in List.range L do
          if popcN (w % (2 ^ (y + 1))) % 2 == 1 then pv := pv + 1
        l := (v, pu + pv) :: l
        l := (v, pu + (L - pv)) :: l
    out := out.set! u l
  out

/-- ltSucc port: config (low-temperature) successor weights. -/
def ltSuccL (L : Nat) : Array (List (Nat × Nat)) := Id.run do
  let n := 2 ^ L
  let vb := Array.replicate n 0
  let mut vb := vb
  for s in List.range n do
    let mut v := 0
    for y in List.range L do
      if (s / 2 ^ y) % 2 != (s / 2 ^ ((y + 1) % L)) % 2 then v := v + 1
    vb := vb.set! s v
  let mut out := Array.replicate n []
  for a in List.range n do
    let va := vb[a]!
    let mut l : List (Nat × Nat) := []
    for b in List.range n do
      l := (b, va + popcN (a ^^^ b)) :: l
    out := out.set! a l
  out

/-- bookDP port (dense): Tr(TM^L) as an exact coefficient book. -/
def bookDPL (L : Nat) (succ : Array (List (Nat × Nat))) : List Int := Id.run do
  let n := 2 ^ L
  let D := 2 * L * L
  let zeroPoly := (Array.replicate (D + 1) 0).toList
  let mut M := Array.replicate (n * n) zeroPoly
  for u in List.range n do
    for (v, c) in succ[u]! do
      let cell := M[u * n + v]!.toArray
      let cell := cell.set! c (cell[c]! + 1)
      M := M.set! (u * n + v) cell.toList
  let mut maxE := 2 * L
  for _st in List.range (L - 1) do
    let mut N := Array.replicate (n * n) zeroPoly
    for u in List.range n do
      for v in List.range n do
        let src := M[u * n + v]!
        for (w, c) in succ[v]! do
          let dst := N[u * n + w]!.toArray
          let mut dst := dst
          for e in List.range (maxE + 1) do
            let x := src[e]!
            if x != 0 then dst := dst.set! (e + c) (dst[e + c]! + x)
          N := N.set! (u * n + w) dst.toList
    M := N
    maxE := maxE + 2 * L
  let out := Array.replicate (D + 1) 0
  let mut out := out
  for u in List.range n do
    let a := M[u * n + u]!
    for e in List.range (D + 1) do
      out := out.set! e (out[e]! + a[e]!)
  out.toList

/-- Domain-wall counts for the twist-aware sector DP: vb = periodic y-walls,
vbTw = twisted y-walls (the y-wrap counts ALIGNED pairs as broken). -/
def vbCount (L : Nat) (s : Nat) : Nat := Id.run do
  let mut v : Nat := 0
  for y in List.range L do
    if (s / 2 ^ y) % 2 != (s / 2 ^ ((y + 1) % L)) % 2 then v := v + 1
  v

def vbTwCount (L : Nat) (s : Nat) : Nat := Id.run do
  let mut w : Nat := 0
  for y in List.range (L - 1) do
    if (s / 2 ^ y) % 2 != (s / 2 ^ (y + 1)) % 2 then w := w + 1
  if (s / 2 ^ (L - 1)) % 2 == s % 2 then w := w + 1
  w

/-- sectorBookDP port (twist-aware): (tx, ty) sector book, exact. -/
def sectorBookDPL (L : Nat) (tx ty : Bool) : List Int := Id.run do
  let n := 2 ^ L
  let D := 2 * L * L
  let V := if ty then vbTwCount L else vbCount L
  let zeroPoly := (Array.replicate (D + 1) 0).toList
  -- one uniform transition: weight V[a] + popc(a^b)
  let mut Mb := Array.replicate (n * n) zeroPoly
  for a in List.range n do
    for b in List.range n do
      let c := V a + popcN (a ^^^ b)
      let cell := Mb[a * n + b]!.toArray
      let cell := cell.set! c (cell[c]! + 1)
      Mb := Mb.set! (a * n + b) cell.toList
  let step : Array (List Int) → Bool → Array (List Int) := fun M0 twist =>
    Id.run do
      let mut N := Array.replicate (n * n) zeroPoly
      for u in List.range n do
        for v in List.range n do
          let src := M0[u * n + v]!
          for w in List.range n do
            let h := popcN (v ^^^ w)
            let c := V v + (if twist && tx then L - h else h)
            let dst := N[u * n + w]!.toArray
            let mut dst := dst
            for e in List.range (D + 1) do
              let x := src[e]!
              if x != 0 then dst := dst.set! (e + c) (dst[e + c]! + x)
            N := N.set! (u * n + w) dst.toList
      N
  let mut M := Mb
  for _st in List.range (L - 2) do
    M := step M false
  M := step M true
  let out := Array.replicate (D + 1) 0
  let mut out := out
  for u in List.range n do
    let a := M[u * n + u]!
    for e in List.range (D + 1) do
      out := out.set! e (out[e]! + a[e]!)
  out.toList

/-- bruteConfigs port: independent enumeration of ALL 2^(L^2) configurations,
histogram of broken bonds (L=3 tooth: 512 configurations). -/
def bruteConfigsL (L : Nat) : List Int := Id.run do
  let D := 2 * L * L
  let hist := Array.replicate (D + 1) 0
  let mut hist := hist
  for cfg in List.range (2 ^ (L * L)) do
    let mut broken := 0
    for x in List.range L do
      for y in List.range L do
        let s := (cfg / 2 ^ (x * L + y)) % 2
        let sx := (cfg / 2 ^ (((x + 1) % L) * L + y)) % 2
        broken := broken + (if x == L - 1 && s == sx then 0 else if s != sx then 1 else 0)
        let sy := (cfg / 2 ^ (x * L + ((y + 1) % L))) % 2
        broken := broken + (if y == L - 1 && s == sy then 0 else if s != sy then 1 else 0)
    hist := hist.set! broken (hist[broken]! + 1)
  hist.toList

/-- bruteSector port: (tx, ty) sector histogram by brute enumeration (L=3 tooth). -/
def bruteSectorL (L : Nat) (tx ty : Bool) : List Int := Id.run do
  let D := 2 * L * L
  let hist := Array.replicate (D + 1) 0
  let mut hist := hist
  for cfg in List.range (2 ^ (L * L)) do
    let mut broken := 0
    for x in List.range L do
      for y in List.range L do
        let s := (cfg / 2 ^ (x * L + y)) % 2
        let sx := (cfg / 2 ^ (((x + 1) % L) * L + y)) % 2
        broken := broken + (if x == L - 1 && tx then (if s == sx then 1 else 0) else (if s != sx then 1 else 0))
        let sy := (cfg / 2 ^ (x * L + ((y + 1) % L))) % 2
        broken := broken + (if y == L - 1 && ty then (if s == sy then 1 else 0) else (if s != sy then 1 else 0))
    hist := hist.set! broken (hist[broken]! + 1)
  hist.toList

-- ============ 3. the rig-side winding machinery (sample-point method) ============

/-- The grid: every scheduled radius is k/4096, exact dyadic. -/
def WGRID : Int := 4096

/-- Complex Horner: coeffs (index = power) evaluated at the complex ball z. -/
def chornner (g : Rig) (coeffs : List Int) (z : CBall) : CBall := Id.run do
  let mut acc : CBall := { re := Rig.ofInt g 0, im := Rig.ofInt g 0 }
  for c in coeffs.reverse do
    acc := cmul g acc z
    acc := cadd g acc { re := Rig.ofInt g c, im := Rig.ofInt g 0 }
  acc

/-- Determined quadrant of an image ball (0..3), -1 if undetermined. -/
def quadOf (img : CBall) : Int :=
  let rePos := img.re.m - img.re.r > 0
  let reNeg := img.re.m + img.re.r < 0
  let imPos := img.im.m - img.im.r > 0
  let imNeg := img.im.m + img.im.r < 0
  if rePos && imPos then 0
  else if reNeg && imPos then 1
  else if reNeg && imNeg then 2
  else if rePos && imNeg then 3
  else -1

/-- Certified |p| lower bound in ulps: |p| >= max(|re|, |im|) >= max(|re.m|-r, |im.m|-r). -/
def lowerOf (img : CBall) : Int :=
  let a := iabs img.re.m - img.re.r
  let b := iabs img.im.m - img.im.r
  if a > b then a else b

/-- One refinement pass. done = winding; refine = new samples with carried images;
refused = loud refusal. -/
inductive PassRes where
  | done : Int → Nat → PassRes
  | refine : Array Tq → Array CBall → PassRes
  | refused : PassRes

structure WindCtx where
  g : Rig
  coeffs : List Int
  period : Tq
  mkPt : Tq → CBall
  arcBall : Tq → Tq → Ball
  capD : Int

def windPass (ctx : WindCtx) (ts : Array Tq) (imgs : Array CBall) : PassRes := Id.run do
  let n := ts.size
  let quads := imgs.map quadOf
  let lows := imgs.map lowerOf
  let mut bads : Array Nat := #[]
  for i in List.range n do
    let j := (i + 1) % n
    if quads[i]! == -1 then bads := bads.push i
    else if quads[j]! != -1 then
      -- the wrap segment: t2 belongs to the next period — shift before the arc bound
      let t2 := if ts[j]!.n * ts[i]!.d <= ts[i]!.n * ts[j]!.d then shiftTq ts[j]! ctx.period else ts[j]!
      let arcB := Rig.mag ctx.g (ctx.arcBall ts[i]! t2)
      if arcB >= lows[i]! || arcB >= lows[j]! then bads := bads.push i
  if bads.size == 0 then
    let mut total := 0
    let mut integral := true
    for i in List.range n do
      let j := (i + 1) % n
      let dq := (quads[j]! - quads[i]! + 4) % 4
      if dq == 1 then total := total + 1
      else if dq == 3 then total := total - 1
      else if dq == 2 then integral := false
    if integral && total % 4 == 0 then PassRes.done (total / 4) n
    else PassRes.refused
  else
    let mut ins := Array.replicate n false
    for i in bads do
      ins := ins.set! i true
      if quads[i]! == -1 then
        ins := ins.set! ((i + n - 1) % n) true
        ins := ins.set! ((i + 1) % n) true
    let mut ts' : Array Tq := #[]
    let mut imgs' : Array CBall := #[]
    let mut refused := false
    for i in List.range n do
      ts' := ts'.push ts[i]!
      imgs' := imgs'.push imgs[i]!
      if ins[i]! then
        let a := ts[i]!
        let b := ts[(i + 1) % n]!
        let bn := if b.n * a.d <= a.n * b.d then shiftTq b ctx.period else b
        let (q1, q2) := ternaryTq a bn
        if q1.d > ctx.capD then refused := true
        else
          ts' := ts'.push q1
          imgs' := imgs'.push (chornner ctx.g ctx.coeffs (ctx.mkPt q1))
          ts' := ts'.push q2
          imgs' := imgs'.push (chornner ctx.g ctx.coeffs (ctx.mkPt q2))
    if refused then PassRes.refused
    else if ts'.size > ts.size then PassRes.refine ts' imgs'
    else PassRes.refused

/-- Fuel-driven loop: at most passCap passes (the node rig used 160). -/
def windLoop : Nat → WindCtx → Array Tq → Array CBall → Option (Int × Nat)
  | 0, _, _, _ => none
  | fuel + 1, ctx, ts, imgs =>
    match windPass ctx ts imgs with
    | PassRes.done w n => some (w, n)
    | PassRes.refine ts' imgs' => windLoop fuel ctx ts' imgs'
    | PassRes.refused => none

def DEPTHCAP : Nat := 12

def PASSCAP : Nat := 160

/-- Winding of p on the circle |z| = rK/WGRID. Samples on the offset dyadic grid
t_i = (i + 1/2)/N, theta = 2 pi t; arc bound P'(r)·r·|dtheta| (coefficients
non-negative so the ball magnitude is the true bound). -/
def circleWind (g : Rig) (coeffs : List Int) (rK : Int) (k0 : Nat) : Option (Int × Nat) :=
  let N := 2 ^ k0
  let rBall := Rig.ofRat g rK WGRID
  let piB := Rig.pi g
  let mkPt : Tq → CBall := fun t =>
    let th := Rig.mul g piB (Rig.ofRat g (2 * t.n) t.d)
    { re := Rig.mul g rBall (Rig.cosWith g piB th), im := Rig.mul g rBall (Rig.sinWith g piB th) }
  let dP := Id.run do
    let mut acc := Rig.ofInt g 0
    for e in List.range coeffs.length do
      if e ≥ 1 then
        acc := Rig.add g acc (Rig.mul g (Rig.ofInt g (coeffs[e]! * e)) (Rig.powPos g rBall (e - 1)))
    acc
  let arcBall : Tq → Tq → Ball := fun t1 t2 =>
    let dth := Rig.mul g piB (Rig.ofRat g (2 * (t2.n * t1.d - t1.n * t2.d)) (t1.d * t2.d))
    Rig.mul g dP (Rig.mul g rBall dth)
  let ts := Id.run do
    let mut arr : Array Tq := #[]
    for i in List.range N do
      arr := arr.push { n := 2 * (i : Int) + 1, d := 2 * (N : Int) }
    arr
  let ctx : WindCtx := WindCtx.mk g coeffs ⟨1, 1⟩ mkPt arcBall ((3 ^ DEPTHCAP : Int) * ts[0]!.d)
  let imgs := ts.map (fun t => chornner g coeffs (mkPt t))
  windLoop PASSCAP ctx ts imgs

/-- Winding of p on the K-rectangle [klo, khi]/WGRID x [-dG, dG]/WGRID image boundary
(s = exp(-2K) map), walked as one closed curve. -/
def rectWind (g : Rig) (coeffs : List Int) (klo khi dG : Int) : Option (Int × Nat) :=
  let corners : List (Int × Int) := [(klo, -dG), (khi, -dG), (khi, dG), (klo, dG)]
  let Kof : Tq → Int × Int := fun t =>
    let e := t.n / t.d
    let frn := t.n - e * t.d
    let c1 := corners[(e % 4).toNat]!
    let c2 := corners[((e + 1) % 4).toNat]!
    (c1.1 * t.d + (c2.1 - c1.1) * frn, c1.2 * t.d + (c2.2 - c1.2) * frn)
  let piB := Rig.pi g
  let mkPt : Tq → CBall := fun t =>
    let (krn, kin) := Kof t
    let mag := Rig.exp g (Rig.ofRat g (-2 * krn) (WGRID * t.d))
    let ph := Rig.ofRat g (2 * kin) (WGRID * t.d)
    { re := Rig.mul g mag (Rig.cosWith g piB ph), im := Rig.mul g mag (Rig.neg g (Rig.sinWith g piB ph)) }
  let magMax := Rig.exp g (Rig.ofRat g (-2 * klo) WGRID)
  let dP := Id.run do
    let mut acc := Rig.ofInt g 0
    for e in List.range coeffs.length do
      if e ≥ 1 then
        acc := Rig.add g acc (Rig.mul g (Rig.ofInt g (coeffs[e]! * e)) (Rig.powPos g magMax (e - 1)))
    acc
  let edgeK := 2 * dG * WGRID + (khi - klo) * WGRID
  let edgeKD := WGRID * WGRID
  let arcBall : Tq → Tq → Ball := fun t1 t2 =>
    let dtN := t2.n * t1.d - t1.n * t2.d
    let dtD := t1.d * t2.d
    Rig.mul g dP (Rig.mul g magMax (Rig.ofRat g (2 * edgeK * dtN) (edgeKD * dtD)))
  let N0 := 32
  let ts := Id.run do
    let mut arr : Array Tq := #[]
    for i in List.range (4 * N0) do
      arr := arr.push { n := 2 * (i : Int) + 1, d := 2 * ((4 * N0) : Int) }
    arr
  let ctx : WindCtx := WindCtx.mk g coeffs ⟨4, 1⟩ mkPt arcBall ((3 ^ DEPTHCAP : Int) * ts[0]!.d)
  let imgs := ts.map (fun t => chornner g coeffs (mkPt t))
  windLoop PASSCAP ctx ts imgs

/-- artanh of a ball by the two positive logs (both arguments positive here:
0 < rTlo < 1). -/
def artanhBall (g : Rig) (r : Ball) : Ball :=
  let one := Rig.ofInt g 1
  Rig.mul g (Rig.sub g (Rig.log g (Rig.add g one r)) (Rig.log g (Rig.sub g one r))) (Rig.ofRat g 1 2)

/-- The window lower bound: W_cert = artanh(rTlo) + ln(rSlo)/2, certified ball. -/
def wcertBall (g : Rig) (rTlo rSlo : Int) : Ball :=
  let rT := Rig.ofRat g rTlo WGRID
  let rS := Rig.ofRat g rSlo WGRID
  Rig.add g (artanhBall g rT) (Rig.mul g (Rig.log g rS) (Rig.ofRat g 1 2))

/-- Real-axis covering-ball positivity on [a, b] (ulps): certified positive on the
whole subinterval, certified negative LOUD, depth-exhausted LOUD. -/
def posInterval (g : Rig) (book : List Int) : Nat → Int → Int → Bool
  | 0, _, _ => false
  | fuel + 1, a, b =>
    let xc : Ball := { m := (a + b) / 2, r := (b - a) / 2 + 1 }
    let img := chornner g book { re := xc, im := Rig.ofInt g 0 }
    if img.re.m - img.re.r > 0 then true
    else if img.re.m + img.re.r < 0 then false
    else if b - a < 4 then false
    else posInterval g book fuel a ((a + b) / 2) && posInterval g book fuel ((a + b) / 2) b

/-- The certified band [exp(-2 khi), exp(-2 klo)] in ulps (positivity domain). -/
def posBand (g : Rig) (klo khi : Int) : Int × Int :=
  let sLo := Rig.exp g (Rig.ofRat g (-2 * khi) WGRID)
  let sHi := Rig.exp g (Rig.ofRat g (-2 * klo) WGRID)
  (sLo.m - sLo.r - 1, sHi.m + sHi.r + 1)

/-- Exact lower-bound decimal renderer (bar10's integer method, floored mantissa). -/
def low10 (S : Nat) (ulps : Int) : String :=
  Id.run do
    if ulps ≤ 0 then "0"
    else
      let mut e : Int := 0
      let mut found := false
      for i in List.range 600 do
        if not found then
          if twoPow S ≤ ulps * tenPow i then
            e := -(i : Int)
            found := true
      let num := ulps * tenPow (-e).toNat * 1000
      let den := twoPow S
      let m3 := num / den
      let h := m3 / 1000
      let rest := m3 % 1000
      toString h ++ "." ++ String.ofList ((toString (rest + 1000)).toList.drop 1) ++ "e" ++ toString e
        ++ " (certified lower bound)"

/-- 32-bit FNV-1a over a string (the C73a hash-commit pattern), Nat-exact. -/
def fnvH (s : String) : Nat := Id.run do
  let mut h := 2166136261
  for c in s.toList do
    h := (h ^^^ c.toNat) % 4294967296
    h := (h * 16777619) % 4294967296
  h

def hexDigit (v : Nat) : Char :=
  ("0123456789abcdef".toList)[v % 16]!

/-- 8 lowercase hex digits, zero-padded (matches the JS rig's toString(16) pad). -/
def hex8 (h : Nat) : String := Id.run do
  let mut out := ""
  let mut v := h
  for _ in List.range 8 do
    out := String.ofList [hexDigit v] ++ out
    v := v / 16
  out

def fnv1a (s : String) : String := hex8 (fnvH s)

/-- Join a book back to its canonical decimal string (for the hash commit). -/
def bookStr (b : List Int) : String :=
  String.intercalate "," (b.map toString)

/-- Smallest k with 2^k >= n (the JS k0 = max(6, ceil(log2(8·deg)))), min 6. -/
def ceilLog2Up (n : Nat) : Nat := Id.run do
  let mut k : Nat := 0
  let mut p : Nat := 1
  while p < n do
    p := p * 2
    k := k + 1
  k
-- ============ the tables (Phase 0 cell books, hash-committed in the receipt) ============
-- Every book is a comma-joined decimal string, parsed by splitComma/strToNat10 below.
-- These are the SAME tables the node rig certified (r250_tables.json, hash commit below);
-- the teeth below verify them independently (sums, degrees, deflations, L=3 DP recompute).
def bookW3S : String := "1,0,0,6,9,36,75,90,171,248,171,90,75,36,9,6,0,0,1"
def bookPpp3S : String := "2,0,0,0,18,0,48,0,198,0,144,0,102"
def bookPap3S : String := "0,0,0,6,0,36,0,90,0,248,0,90,0,36,0,6"
def bookPaa3S : String := "0,0,0,0,0,0,102,0,144,0,198,0,48,0,18,0,0,0,2"
def bookW4S : String := "1,0,0,0,24,0,128,0,876,0,3584,0,13160,0,28032,0,39462,0,28032,0,13160,0,3584,0,876,0,128,0,24,0,0,0,1"
def bookPpp4S : String := "2,0,0,0,32,0,64,0,424,0,1728,0,6688,0,13568,0,20524,0,13568,0,6688,0,1728,0,424,0,64,0,32,0,0,0,2"
def bookPap4S : String := "0,0,0,0,8,0,96,0,400,0,1760,0,6520,0,14528,0,18912,0,14528,0,6520,0,1760,0,400,0,96,0,8"
def bookPaa4S : String := "0,0,0,0,0,0,0,0,528,0,1920,0,6592,0,13440,0,20576,0,13440,0,6592,0,1920,0,528"
def bookW5S : String := "1,0,0,0,25,10,50,200,425,1250,2805,7200,15550,34850,78625,156840,313050,584600,1019525,1716600,2670910,3881300,5253400,6475000,7422850,7838732,7422850,6475000,5253400,3881300,2670910,1716600,1019525,584600,313050,156840,78625,34850,15550,7200,2805,1250,425,200,50,10,25,0,0,0,1"
def bookPpp5S : String := "2,0,0,0,50,0,100,0,850,0,3140,0,16300,0,74500,0,311800,0,1014900,0,2696080,0,5230300,0,7431800,0,7413900,0,5276500,0,2645740,0,1024150,0,314300,0,82750,0,14800,0,2470"
def bookPap5S : String := "0,0,0,0,0,10,0,200,0,1250,0,7200,0,34850,0,156840,0,584600,0,1716600,0,3881300,0,6475000,0,7838732,0,6475000,0,3881300,0,1716600,0,584600,0,156840,0,34850,0,7200,0,1250,0,200,0,10"
def bookPaa5S : String := "0,0,0,0,0,0,0,0,0,0,2470,0,14800,0,82750,0,314300,0,1024150,0,2645740,0,5276500,0,7413900,0,7431800,0,5230300,0,2696080,0,1014900,0,311800,0,74500,0,16300,0,3140,0,850,0,100,0,50,0,0,0,2"
def bookW6S : String := "1,0,0,0,36,0,84,0,1170,0,6192,0,45714,0,264744,0,1500039,0,7625476,0,35392356,0,144898524,0,521856501,0,1616093064,0,4238235918,0,9232521888,0,16404287985,0,23354134092,0,26325225904,0,23354134092,0,16404287985,0,9232521888,0,4238235918,0,1616093064,0,521856501,0,144898524,0,35392356,0,7625476,0,1500039,0,264744,0,45714,0,6192,0,1170,0,84,0,36,0,0,0,1"
def bookPpp6S : String := "2,0,0,0,72,0,144,0,1620,0,6048,0,35148,0,159840,0,804078,0,3846576,0,17569080,0,71789328,0,260434986,0,808871328,0,2122173684,0,4616013408,0,8196905106,0,11674988208,0,13172279424,0,11674988208,0,8196905106,0,4616013408,0,2122173684,0,808871328,0,260434986,0,71789328,0,17569080,0,3846576,0,804078,0,159840,0,35148,0,6048,0,1620,0,144,0,72,0,0,0,2"
def bookPap6S : String := "0,0,0,0,0,0,12,0,360,0,3168,0,22632,0,139464,0,751320,0,3811420,0,17602128,0,72431172,0,261210888,0,808693704,0,2117542680,0,4615251600,0,8205034680,0,11679538644,0,13155408992,0,11679538644,0,8205034680,0,4615251600,0,2117542680,0,808693704,0,261210888,0,72431172,0,17602128,0,3811420,0,751320,0,139464,0,22632,0,3168,0,360,0,12"
def bookPaa6S : String := "0,0,0,0,0,0,0,0,0,0,0,0,11016,0,90720,0,693360,0,3781536,0,18011376,0,73145376,0,260856240,0,805927392,0,2119212792,0,4618527168,0,8201601504,0,11674202688,0,13167354400,0,11674202688,0,8201601504,0,4618527168,0,2119212792,0,805927392,0,260856240,0,73145376,0,18011376,0,3781536,0,693360,0,90720,0,11016"
def bookW7S : String := "1,0,0,0,49,0,98,14,1421,588,5390,6958,37044,60172,198457,450310,1186780,2910796,6995975,17281124,39961754,95354784,217432159,495873728,1103333147,2411071460,5189300508,10891653164,22473872071,45237219244,89062436064,171184496938,320478027639,584894191840,1037618393812,1789051458894,2993834072411,4854371150020,7622714311163,11570830400766,16961953838123,23986252455760,32670756217155,42827087119194,53963069536649,65289029139684,75800257891841,84367392743326,89986199660945,91951463343784,89986199660945,84367392743326,75800257891841,65289029139684,53963069536649,42827087119194,32670756217155,23986252455760,16961953838123,11570830400766,7622714311163,4854371150020,2993834072411,1789051458894,1037618393812,584894191840,320478027639,171184496938,89062436064,45237219244,22473872071,10891653164,5189300508,2411071460,1103333147,495873728,217432159,95354784,39961754,17281124,6995975,2910796,1186780,450310,198457,60172,37044,6958,5390,588,1421,14,98,0,49,0,0,0,1"
def bookPpp7S : String := "2,0,0,0,98,0,196,0,2842,0,10780,0,74088,0,348964,0,1877288,0,9268448,0,46942784,0,232511664,0,1126381914,0,5185437936,0,22371514858,0,88799957568,0,320302823582,0,1038001595568,0,2994927629078,0,7623121157624,0,16960640326630,0,32668736294824,0,53963776603170,0,75802145233416,0,89987441727890,0,89984957594000,0,75798370550266,0,53962362470128,0,32672776139486,0,16963267349616,0,7622307464702,0,2992740515744,0,1037235192056,0,320653231696,0,89324914560,0,22576229284,0,5193163080,0,1080284380,0,202352654,0,32980724,0,4723502,0,496272,0,47950"
def bookPap7S : String := "0,0,0,0,0,0,0,14,0,588,0,6958,0,60172,0,450310,0,2910796,0,17281124,0,95354784,0,495873728,0,2411071460,0,10891653164,0,45237219244,0,171184496938,0,584894191840,0,1789051458894,0,4854371150020,0,11570830400766,0,23986252455760,0,42827087119194,0,65289029139684,0,84367392743326,0,91951463343784,0,84367392743326,0,65289029139684,0,42827087119194,0,23986252455760,0,11570830400766,0,4854371150020,0,1789051458894,0,584894191840,0,171184496938,0,45237219244,0,10891653164,0,2411071460,0,495873728,0,95354784,0,17281124,0,2910796,0,450310,0,60172,0,6958,0,588,0,14"
def bookPaa7S : String := "0,0,0,0,0,0,0,0,0,0,0,0,0,0,47950,0,496272,0,4723502,0,32980724,0,202352654,0,1080284380,0,5193163080,0,22576229284,0,89324914560,0,320653231696,0,1037235192056,0,2992740515744,0,7622307464702,0,16963267349616,0,32672776139486,0,53962362470128,0,75798370550266,0,89984957594000,0,89987441727890,0,75802145233416,0,53963776603170,0,32668736294824,0,16960640326630,0,7623121157624,0,2994927629078,0,1038001595568,0,320302823582,0,88799957568,0,22371514858,0,5185437936,0,1126381914,0,232511664,0,46942784,0,9268448,0,1877288,0,348964,0,74088,0,10780,0,2842,0,196,0,98,0,0,0,2"
def bookW8S : String := "1,0,0,0,64,0,128,0,2352,0,9856,0,86464,0,498432,0,3493592,0,21820672,0,138916160,0,839448960,0,4927283216,0,27691524992,0,149100814528,0,764677145600,0,3722086058716,0,17113858333696,0,74002004205632,0,299494791926400,0,1128962153183408,0,3943750701739136,0,12700118462348736,0,37499599855015680,0,100962278780710632,0,246464074785724672,0,542431217839152960,0,1070281811018126208,0,1883116517930933776,0,2939870750075480448,0,4054978632689409728,0,4924994373660073984,0,5255953411232165574,0,4924994373660073984,0,4054978632689409728,0,2939870750075480448,0,1883116517930933776,0,1070281811018126208,0,542431217839152960,0,246464074785724672,0,100962278780710632,0,37499599855015680,0,12700118462348736,0,3943750701739136,0,1128962153183408,0,299494791926400,0,74002004205632,0,17113858333696,0,3722086058716,0,764677145600,0,149100814528,0,27691524992,0,4927283216,0,839448960,0,138916160,0,21820672,0,3493592,0,498432,0,86464,0,9856,0,2352,0,128,0,64,0,0,0,1"
def bookPpp8S : String := "2,0,0,0,128,0,256,0,4672,0,17920,0,145408,0,712960,0,4274576,0,22128384,0,118551552,0,610683392,0,3150447680,0,16043381504,0,80748258688,0,396915938304,0,1887270677624,0,8582140066816,0,36967268348032,0,149536933509376,0,564033837424064,0,1971511029384704,0,6350698012553216,0,18752030727310592,0,50483110303426544,0,123229776338119424,0,271209458049836032,0,535138987032308224,0,941564975390477248,0,1469940812209435392,0,2027486077172296064,0,2462494093546483712,0,2627978003957146636,0,2462494093546483712,0,2027486077172296064,0,1469940812209435392,0,941564975390477248,0,535138987032308224,0,271209458049836032,0,123229776338119424,0,50483110303426544,0,18752030727310592,0,6350698012553216,0,1971511029384704,0,564033837424064,0,149536933509376,0,36967268348032,0,8582140066816,0,1887270677624,0,396915938304,0,80748258688,0,16043381504,0,3150447680,0,610683392,0,118551552,0,22128384,0,4274576,0,712960,0,145408,0,17920,0,4672,0,256,0,128,0,0,0,2"
def bookPap8S : String := "0,0,0,0,0,0,0,0,16,0,896,0,13760,0,141952,0,1253408,0,9482368,0,65322176,0,414160256,0,2464975280,0,13912250624,0,74764995200,0,382754446080,0,1860835052352,0,8554003612416,0,36993554624128,0,149746138894592,0,564514634248848,0,1971948154785408,0,6350026861492544,0,18749481019022208,0,50480868791013856,0,123232813911914880,0,271216953491020864,0,535139788947384448,0,941554730439656368,0,1469936373653243392,0,2027495346481594112,0,2462496915508048384,0,2627969292084249984,0,2462496915508048384,0,2027495346481594112,0,1469936373653243392,0,941554730439656368,0,535139788947384448,0,271216953491020864,0,123232813911914880,0,50480868791013856,0,18749481019022208,0,6350026861492544,0,1971948154785408,0,564514634248848,0,149746138894592,0,36993554624128,0,8554003612416,0,1860835052352,0,382754446080,0,74764995200,0,13912250624,0,2464975280,0,414160256,0,65322176,0,9482368,0,1253408,0,141952,0,13760,0,896,0,16"
def bookPaa8S : String := "0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,205792,0,2548224,0,28636416,0,239894016,0,1774168192,0,11515167232,0,67923379968,0,366929460736,0,1835231335104,0,8537569375744,0,37049630814976,0,149960372554240,0,564861200445056,0,1972094064522752,0,6349485189159168,0,18748206944676352,0,50479709675967008,0,123232745409500160,0,271219070646428160,0,535145057109175296,0,941558599592077568,0,1469927940635038720,0,2027480495243335168,0,2462500822757567488,0,2627990234338684544,0,2462500822757567488,0,2027480495243335168,0,1469927940635038720,0,941558599592077568,0,535145057109175296,0,271219070646428160,0,123232745409500160,0,50479709675967008,0,18748206944676352,0,6349485189159168,0,1972094064522752,0,564861200445056,0,149960372554240,0,37049630814976,0,8537569375744,0,1835231335104,0,366929460736,0,67923379968,0,11515167232,0,1774168192,0,239894016,0,28636416,0,2548224,0,205792"

def parseBook (s : String) : List Int := (splitComma s).map (fun x => (strToNat10 x : Int))
def bookW3 : List Int := parseBook bookW3S
def bookPpp3 : List Int := parseBook bookPpp3S
def bookPap3 : List Int := parseBook bookPap3S
def bookPaa3 : List Int := parseBook bookPaa3S
def bookW4 : List Int := parseBook bookW4S
def bookPpp4 : List Int := parseBook bookPpp4S
def bookPap4 : List Int := parseBook bookPap4S
def bookPaa4 : List Int := parseBook bookPaa4S
def bookW5 : List Int := parseBook bookW5S
def bookPpp5 : List Int := parseBook bookPpp5S
def bookPap5 : List Int := parseBook bookPap5S
def bookPaa5 : List Int := parseBook bookPaa5S
def bookW6 : List Int := parseBook bookW6S
def bookPpp6 : List Int := parseBook bookPpp6S
def bookPap6 : List Int := parseBook bookPap6S
def bookPaa6 : List Int := parseBook bookPaa6S
def bookW7 : List Int := parseBook bookW7S
def bookPpp7 : List Int := parseBook bookPpp7S
def bookPap7 : List Int := parseBook bookPap7S
def bookPaa7 : List Int := parseBook bookPaa7S
def bookW8 : List Int := parseBook bookW8S
def bookPpp8 : List Int := parseBook bookPpp8S
def bookPap8 : List Int := parseBook bookPap8S
def bookPaa8 : List Int := parseBook bookPaa8S

-- ============ the schedule (radii k/4096, band, expected windings, Deff) ============
-- TESTIMONY from the R72a measurements (tMin/sMin/W per L); the windings below PROVE
-- the bracket, and W_cert is recomputed from rTlo/rSlo by the certified rig.
structure Sched where
  L : Nat
  rTlo : Int  -- inner t-radius, k/4096
  rThi : Int  -- outer t-radius, k/4096
  rSlo : Int  -- inner s-radius, k/4096
  rShi : Int  -- outer s-radius, k/4096
  klo : Int   -- K-band left edge, k/4096
  khi : Int   -- K-band right edge, k/4096
  expInnerT : Int  -- expected inner-T window winding
  expOuterT : Int  -- expected outer-T window winding
  expInnerS : Int  -- expected inner-S window winding
  expOuterS : Int  -- expected outer-S window winding
  mMinusW : Nat -- multiplicity of root -1 in W
  deff : Nat    -- expected deflated degree (union count per R72a)
  wcertLo : Int -- certified W_cert lower bound, ulps @ 2^-192 (from the node run; recheck)

def GRID : Int := 4096
def sched3 : Sched := { L := 3, rTlo := 1614, rThi := 1770, rSlo := 2056, rShi := 2212, klo := 1133, khi := 2023, expInnerT := 0, expOuterT := 2, expInnerS := 0, expOuterS := 4, mMinusW := 6, deff := 12, wcertLo := 451655663228243054522273836948814008546077646292691985195 }
def sched4 : Sched := { L := 4, rTlo := 1606, rThi := 1692, rSlo := 1933, rShi := 2018, klo := 1321, khi := 1928, expInnerT := 0, expOuterT := 4, expInnerS := 0, expOuterS := 4, mMinusW := 0, deff := 32, wcertLo := 243540852729870145747292001837406068463239046266195791535 }
def sched5 : Sched := { L := 5, rTlo := 1612, rThi := 1667, rSlo := 1871, rShi := 1926, klo := 1417, khi := 1898, expInnerT := 0, expOuterT := 2, expInnerS := 0, expOuterS := 4, mMinusW := 10, deff := 40, wcertLo := 152096356649175318170377959263682219970671126893046502734 }
def sched6 : Sched := { L := 6, rTlo := 1620, rThi := 1658, rSlo := 1835, rShi := 1873, klo := 1474, khi := 1887, expInnerT := 0, expOuterT := 4, expInnerS := 0, expOuterS := 8, mMinusW := 0, deff := 72, wcertLo := 105638911287522740328838361608491742922162003740186275696 }
def sched7 : Sched := { L := 7, rTlo := 1629, rThi := 1653, rSlo := 1799, rShi := 1822, klo := 1531, khi := 1881, expInnerT := 0, expOuterT := 2, expInnerS := 0, expOuterS := 4, mMinusW := 14, deff := 84, wcertLo := 59820086308530720599679259609209930146273172268723192708 }
def sched8 : Sched := { L := 8, rTlo := 1637, rThi := 1651, rSlo := 1775, rShi := 1789, klo := 1568, khi := 1879, expInnerT := 0, expOuterT := 4, expInnerS := 0, expOuterS := 4, mMinusW := 0, deff := 128, wcertLo := 32244611282532732914768274634027588035845871136844509788 }

def scheds : List Sched := [sched3, sched4, sched5, sched6, sched7, sched8]

-- expected strip/positivity outcomes (all sectors zero-free at d = 1/16, positive on band)
def STRIPD : Int := 256  -- d = 1/16 in 1/4096 units
-- expected count-referee circle radius and initial k0
def COUNTR : Int := 4 * WGRID

-- ============ 4. the teeth and certificates per L ============

def booksFor (L : Nat) : List Int × List Int × List Int × List Int :=
  match L with
  | 3 => (bookW3, bookPpp3, bookPap3, bookPaa3)
  | 4 => (bookW4, bookPpp4, bookPap4, bookPaa4)
  | 5 => (bookW5, bookPpp5, bookPap5, bookPaa5)
  | 6 => (bookW6, bookPpp6, bookPap6, bookPaa6)
  | 7 => (bookW7, bookPpp7, bookPap7, bookPaa7)
  | 8 => (bookW8, bookPpp8, bookPap8, bookPaa8)
  | _ => ([], [], [], [])

def mkChk (name : String) (ok : Bool) (detail : String) : Check :=
  { name := name, ok := ok, detail := detail }

/-- The L=3 independent teeth: DP recompute + twist-aware sector DP + brute force,
all byte-equal against the embedded tables. -/
def teeth3 : List Check :=
  let wDpH := trimBookL (bookDPL 3 (htSuccL 3))
  let wDpL := trimBookL (bookDPL 3 (ltSuccL 3))
  let s10 := trimBookL (sectorBookDPL 3 true false)
  let s01 := trimBookL (sectorBookDPL 3 false true)
  let s11 := trimBookL (sectorBookDPL 3 true true)
  let bC := trimBookL (bruteConfigsL 3)
  let b10 := trimBookL (bruteSectorL 3 true false)
  let b01 := trimBookL (bruteSectorL 3 false true)
  let b11 := trimBookL (bruteSectorL 3 true true)
  let s00 := trimBookL (sectorBookDPL 3 false false)
  [ mkChk "L=3 tooth W bookDP(ht) byte-equal" (eqBook wDpH bookW3) ""
  , mkChk "L=3 tooth sectorDP(0,0) plain == Ppp" (eqBook s00 bookPpp3) ""
  , mkChk "L=3 tooth Ppp bookDP(lt) byte-equal" (eqBook wDpL bookPpp3) ""
  , mkChk "L=3 tooth Pap sectorDP(1,0) byte-equal" (eqBook s10 bookPap3) ""
  , mkChk "L=3 tooth P01=sectorDP(0,1) equals Pap (twist symmetry)" (eqBook s01 bookPap3) ""
  , mkChk "L=3 tooth Paa sectorDP(1,1) byte-equal" (eqBook s11 bookPaa3) ""
  , mkChk "L=3 tooth brute configs == Ppp" (eqBook bC bookPpp3) ""
  , mkChk "L=3 tooth brute sector(1,0) == Pap" (eqBook b10 bookPap3) ""
  , mkChk "L=3 tooth brute sector(0,1) == Pap (symmetry)" (eqBook b01 bookPap3) ""
  , mkChk "L=3 tooth brute sector(1,1) == Paa" (eqBook b11 bookPaa3) "" ]

/-- The full per-L run: exact teeth, window certificates, strip positivity per
sector, count referee. Returns the checks and the FNV-1a batch line. -/
def certL (g : Rig) (s : Sched) : List Check × String := Id.run do
  let (w, ppp, pap, paa) := booksFor s.L
  let tag := "L=" ++ toString s.L
  let btag := "L" ++ toString s.L
  -- --- exact teeth ---
  let sumW := sumBook w
  let sumPpp := sumBook ppp
  let sumPap := sumBook pap
  let sumPaa := sumBook paa
  let (mWm, w1) := deflateAt w (-1)
  let (mWp, wdef) := deflateAt w1 (1)
  let (mPm, _) := deflateAt ppp (-1)
  let (mPp, _) := deflateAt ppp (1)
  let t_iT := Task.spawn (fun _ => circleWind g w s.rTlo 7)
  let t_oT := Task.spawn (fun _ => circleWind g w s.rThi 7)
  let t_iS := Task.spawn (fun _ => circleWind g ppp s.rSlo 7)
  let t_oS := Task.spawn (fun _ => circleWind g ppp s.rShi 7)
  let t_rPp := Task.spawn (fun _ => rectWind g ppp s.klo s.khi STRIPD)
  let t_rAp := Task.spawn (fun _ => rectWind g pap s.klo s.khi STRIPD)
  let t_rAa := Task.spawn (fun _ => rectWind g paa s.klo s.khi STRIPD)
  let k0T := max 6 (ceilLog2Up (8 * degBook (trimBookL wdef)))
  let k0S := max 6 (ceilLog2Up (8 * degBook ppp))
  let t_cT := Task.spawn (fun _ => circleWind g (trimBookL wdef) COUNTR k0T)
  let t_cS := Task.spawn (fun _ => circleWind g ppp COUNTR k0S)
  let mut checks :=
    [ mkChk (tag ++ " sum W = 2^(L^2+1)") (sumW == twoPow (s.L * s.L + 1)) ("sum=" ++ toString sumW)
    , mkChk (tag ++ " sum Ppp = 2^(L^2)") (sumPpp == twoPow (s.L * s.L)) ("sum=" ++ toString sumPpp)
    , mkChk (tag ++ " sum Pap = 2^(L^2)") (sumPap == twoPow (s.L * s.L)) ("sum=" ++ toString sumPap)
    , mkChk (tag ++ " sum Paa = 2^(L^2)") (sumPaa == twoPow (s.L * s.L)) ("sum=" ++ toString sumPaa)
    , mkChk (tag ++ " deg W = 2 L^2") (degBook w == 2 * s.L * s.L) ("deg=" ++ toString (degBook w))
    , mkChk (tag ++ " W deflated multiplicity at -1") (mWm == s.mMinusW) ("m=" ++ toString mWm)
    , mkChk (tag ++ " W multiplicity at +1 = 0") (mWp == 0) ("m=" ++ toString mWp)
    , mkChk (tag ++ " Wdef deg = Deff") (degBook (trimBookL wdef) == s.deff) ("deg=" ++ toString (degBook (trimBookL wdef)))
    , mkChk (tag ++ " Ppp deg = Deff") (degBook ppp == s.deff) ("deg=" ++ toString (degBook ppp))
    , mkChk (tag ++ " Ppp multiplicity at +-1 = 0") (mPm == 0 && mPp == 0) ("m-=" ++ toString mPm ++ " m+=" ++ toString mPp) ]
  if s.L == 3 then checks := checks ++ teeth3
  -- --- window certificates ---
  let iT := t_iT.get
  let oT := t_oT.get
  let iS := t_iS.get
  let oS := t_oS.get
  checks := checks ++
    [ mkChk (tag ++ " win inner T = " ++ toString s.expInnerT) (iT.isSome && (iT.get!).1 == s.expInnerT)
        (match iT with | some r => "wind=" ++ toString r.1 ++ " segs=" ++ toString r.2 | none => "REFUSED")
    , mkChk (tag ++ " win outer T = " ++ toString s.expOuterT) (oT.isSome && (oT.get!).1 == s.expOuterT)
        (match oT with | some r => "wind=" ++ toString r.1 ++ " segs=" ++ toString r.2 | none => "REFUSED")
    , mkChk (tag ++ " win inner S = " ++ toString s.expInnerS) (iS.isSome && (iS.get!).1 == s.expInnerS)
        (match iS with | some r => "wind=" ++ toString r.1 ++ " segs=" ++ toString r.2 | none => "REFUSED")
    , mkChk (tag ++ " win outer S = " ++ toString s.expOuterS) (oS.isSome && (oS.get!).1 == s.expOuterS)
        (match oS with | some r => "wind=" ++ toString r.1 ++ " segs=" ++ toString r.2 | none => "REFUSED") ]
  -- --- W_cert ---
  let wc := wcertBall g s.rTlo s.rSlo
  let wcLo := wc.m - wc.r
  checks := checks ++ [ mkChk (tag ++ " W_cert > 0 (W(L) >= artanh(rTlo) + ln(rSlo)/2)")
      (wcLo > 0)
      ("ball m=" ++ toString wc.m ++ " r=" ++ toString wc.r ++ " ulps @2^-192; lower " ++ low10 g.S wcLo) ]
  -- --- strip positivity per sector ---
  let rPp := t_rPp.get
  let rAp := t_rAp.get
  let rAa := t_rAa.get
  checks := checks ++
    [ mkChk (tag ++ " strip pp zero-free d=1/16") (rPp.isSome && (rPp.get!).1 == 0)
        (match rPp with | some r => "wind=" ++ toString r.1 ++ " segs=" ++ toString r.2 | none => "REFUSED")
    , mkChk (tag ++ " strip ap zero-free d=1/16") (rAp.isSome && (rAp.get!).1 == 0)
        (match rAp with | some r => "wind=" ++ toString r.1 ++ " segs=" ++ toString r.2 | none => "REFUSED")
    , mkChk (tag ++ " strip aa zero-free d=1/16") (rAa.isSome && (rAa.get!).1 == 0)
        (match rAa with | some r => "wind=" ++ toString r.1 ++ " segs=" ++ toString r.2 | none => "REFUSED") ]
  let (ba, bb) := posBand g s.klo s.khi
  checks := checks ++
    [ mkChk (tag ++ " positivity pp on band") (posInterval g ppp 8192 ba bb) ""
    , mkChk (tag ++ " positivity ap on band") (posInterval g pap 8192 ba bb) ""
    , mkChk (tag ++ " positivity aa on band") (posInterval g paa 8192 ba bb) "" ]
  -- --- count referee ---
  let cT := t_cT.get
  let cS := t_cS.get
  checks := checks ++
    [ mkChk (tag ++ " count T EXACT") (cT.isSome && (cT.get!).1 == s.deff)
        (match cT with | some r => "wind=" ++ toString r.1 ++ " segs=" ++ toString r.2 ++ " vs Deff=" ++ toString s.deff | none => "REFUSED")
    , mkChk (tag ++ " count S EXACT") (cS.isSome && (cS.get!).1 == s.deff)
        (match cS with | some r => "wind=" ++ toString r.1 ++ " segs=" ++ toString r.2 ++ " vs Deff=" ++ toString s.deff | none => "REFUSED") ]
  -- --- the FNV-1a batch line (same shape as the node receipt) ---
  let wOf (r : Option (Int × Nat)) : String := match r with | some x => toString x.1 | none => "REF"
  let batch := btag ++ "|W" ++ fnv1a (bookStr w) ++ "|Ppp" ++ fnv1a (bookStr ppp)
    ++ "|Pap" ++ fnv1a (bookStr pap) ++ "|Paa" ++ fnv1a (bookStr paa)
    ++ "|innerT=" ++ wOf iT ++ "|outerT=" ++ wOf oT ++ "|innerS=" ++ wOf iS ++ "|outerS=" ++ wOf oS
    ++ "|Wcert=" ++ (if wcLo > 0 then "POSITIVE" else "FAIL")
    ++ "|strips=pp:" ++ (if rPp.isSome && (rPp.get!).1 == 0 then "0.0625" else "REF")
    ++ ";ap:" ++ (if rAp.isSome && (rAp.get!).1 == 0 then "0.0625" else "REF")
    ++ ";aa:" ++ (if rAa.isSome && (rAa.get!).1 == 0 then "0.0625" else "REF")
    ++ "|pos=pp:" ++ (if posInterval g ppp 8192 ba bb then "POS" else "FAIL")
    ++ ";ap:" ++ (if posInterval g pap 8192 ba bb then "POS" else "FAIL")
    ++ ";aa:" ++ (if posInterval g paa 8192 ba bb then "POS" else "FAIL")
    ++ "|countT=" ++ wOf cT ++ "/" ++ toString s.deff
    ++ "|countS=" ++ wOf cS ++ "/" ++ toString s.deff
  (checks, batch)

def expectedHash : String := "c63587d0"

-- ============ 5. the report ============

/-- The schedule for a given L (3..8), for split runs. -/
def schedFor (L : Nat) : Option Sched := scheds.find? (fun s => s.L == L)

def allLs : List Nat := [3, 4, 5, 6, 7, 8]

/-- The parameterized runner (the exe's engine): prints each L's checks as
they complete (live per-L output for the native exe) and flushes after every L,
and gates the FNV-1a hash commit on the FULL set (a split run receipts its
subset battery and honestly owes the full-run commit). -/
def runSome (Ls : List Nat) : IO UInt32 := do
  let g := mkRig 192
  let t0 ← IO.monoMsNow
  let mut checks : List Check := []
  let mut batches : List String := []
  let tasks := Ls.map (fun L => (L, (schedFor L).map (fun s => Task.spawn (fun _ => certL g s))))
  for (L, mt) in tasks do
    match mt with
    | none => IO.println ("SKIP  no schedule for L=" ++ toString L)
    | some t =>
      let (cs, batch) := t.get
      for c in cs do
        IO.println ((if c.ok then "PASS" else "FAIL") ++ "  " ++ c.name
          ++ (if c.detail != "" then "  — " ++ c.detail else ""))
      checks := checks ++ cs
      batches := batches ++ [batch]
      IO.println ("--- " ++ batch)
      (← IO.getStdout).flush
  let pass := (checks.filter (·.ok)).length
  let t1 ← IO.monoMsNow
  IO.println ("BATTERY: " ++ toString pass ++ "/" ++ toString checks.length
    ++ " in " ++ toString (t1 - t0) ++ "ms")
  if Ls != allLs then
    IO.println ("SPLIT RUN L=" ++ toString Ls ++ " — no hash commit (full run owed)")
    if pass != checks.length then return 1
    return 0
  let commit := fnv1a (String.intercalate "\n" batches)
  IO.println ("HASH COMMIT (FNV-1a over all batches): " ++ commit)
  IO.println ("EXPECTED HASH (node receipt, r250_cert_receipt.txt): " ++ expectedHash)
  if pass != checks.length then return 1
  if commit != expectedHash then return 1
  return 0

def runAll : IO UInt32 := runSome allLs

end WCert

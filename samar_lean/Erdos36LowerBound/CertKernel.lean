/-
Copyright 2026 J. P. Samar and The Erdos36LowerBound Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

/-!
# Pure-Kernel Integer Certificate Checker (`Init` Only — Zero Mathlib Overhead)

Defines the exact bounded-depth (`≤ 32`) integer data structures and `Bool` decision procedures
executed by Lean's kernel `decide` tactic across all 16 Pure-$h$ leaves (`[0, 1/2]`):

1. `LeafSpec`: chunked (`≤ 32` per list) 40-bit dyadic dual weights (`mu`, `lam`, `nu`, `T`).
2. `CutOrbit`: unified 3-constructor representation covering all 11 cut families
   (`tri`, `wb_tri`, `bnd_rlt`, `k5`, `wb_k5`, `delta_bnd`, `k7`, `wb_k7`, `k9`, `whyp6`, `whyp7`).
3. Band-filtered `WordTree` (depth 11 = `8` rows × `256` cols) assembling exact integer matrices
   `Mo_base + Cuts_odd` and `Me_base + Cuts_even` on the fly in `S = 48 n^4 2^40` integer units.
4. Kronecker-packed `Nat` Cholesky-Gershgorin verifier (`E = Q^2 M_blk - S B B^T` strictly
   diagonally dominant) using C++ GMP `Nat` primitives with zero `native_decide` and zero
   `maxHeartbeats` / `maxRecDepth` overrides.
5. Exact 40-bit dyadic scalar endpoint + `v4` Bernoulli subadditivity bound checker proving
   `12555418894499731 / 32985348806070000 ≤ LB` on every leaf.
-/

@[expose] public section

namespace Erdos36.CertKernel

/-! ### Global Fixed-Point & Kronecker Constants -/

def targetNum : Int := Int.ofNat 12555418894499731
def targetDen : Int := Int.ofNat 32985348806070000
def qWeight : Nat := 0x10000000000
def qCholBits : Nat := 38
def Q2_nat : Nat := 0x10000000000000000000
def slotBits : Nat := 92
def baseSlot : Nat := 0x100000000000000000000000
def base16 : Nat := baseSlot ^ 16
def KB_nat : Nat := 0x10000000000
def limbCap : Nat := 0x20000000000

/-! ### Chunked Bounded-Depth `LeafSpec` & `CutOrbit` -/

inductive CutOrbit : Type where
  | hyp (isSelf : Bool) (sb : Int) (bw : Int) (terms : List (Nat × Int)) (wq : Nat)
  | bnd (isSelf : Bool) (a b : Nat) (sgn : Int) (wq : Nat)
  | dbnd (isSelf : Bool) (typ i : Nat) (sa sb : Int) (wq : Nat)

structure LeafSpec where
  n : Nat
  hLoNum : Nat
  hLoDen : Nat
  hHiNum : Nat
  hHiDen : Nat
  alpNat : Nat
  betInt : Int
  g0Nat : Nat
  g2Nat : Nat
  s1Int : Int
  muChunks : List (List Int)     -- length 2*n + 1, chunked by 32 (<= 32 chunks)
  lamChunks : List (List Nat)    -- length h + 1, chunked by 16 (<= 16 chunks)
  nuChunks : List (List Int)     -- length h + 1, chunked by 16 (<= 16 chunks)
  tChunks : List (List Int)      -- length h, chunked by 16 (<= 16 chunks), verified by checkTChunks
  thetaNat : Nat
  xLags : List (Nat × Nat)

def getMu (sp : LeafSpec) (idx : Nat) : Int :=
  (sp.muChunks.getD (idx / 32) []).getD (idx % 32) 0

def getLam (sp : LeafSpec) (idx : Nat) : Nat :=
  (sp.lamChunks.getD (idx / 16) []).getD (idx % 16) 0

def getNu (sp : LeafSpec) (idx : Nat) : Int :=
  (sp.nuChunks.getD (idx / 16) []).getD (idx % 16) 0

def getT (sp : LeafSpec) (idx : Nat) : Int :=
  (sp.tChunks.getD (idx / 16) []).getD (idx % 16) 0

def smu (sp : LeafSpec) (m : Nat) : Int :=
  getMu sp (sp.n + m) + getMu sp (sp.n - m)

def dmuPos (sp : LeafSpec) (m : Nat) : Int :=
  getMu sp (sp.n + m) - getMu sp (sp.n - m)

def absDiffNat (a b : Nat) : Nat :=
  if a <= b then b - a else a - b

/-! ### Exact $O(1)$ Base Matrix Entries (`Mo_base` and `Me_base`) -/

def baseOddEntry (sp : LeafSpec) (r c : Nat) : Int :=
  let n := sp.n
  let nI : Int := Int.ofNat n
  let n2 : Int := nI * nI
  let n3 : Int := n2 * nI
  let n4 : Int := n2 * n2
  let alpI : Int := Int.ofNat sp.alpNat
  if r == 0 && c == 0 then
    48 * n4 * Int.ofNat sp.g0Nat
  else if r == 0 then
    let i := c - 1
    48 * n3 * getT sp i + 96 * n2 * sp.betInt * (2 * Int.ofNat i - nI)
  else if c == 0 then
    let i := r - 1
    48 * n3 * getT sp i + 96 * n2 * sp.betInt * (2 * Int.ofNat i - nI)
  else
    let i := r - 1
    let j := c - 1
    let core : Int :=
      768 * alpI * (2 * Int.ofNat i - nI) * (2 * Int.ofNat j - nI)
      - 96 * n3 * (smu sp (absDiffNat i j) - smu sp (n - i - j))
    if i == j then
      core + 96 * n4 * Int.ofNat (getLam sp i) + (if i == 0 then 0 else 64 * nI * alpI)
    else
      core

def baseEvenEntry (sp : LeafSpec) (r c : Nat) : Int :=
  let n := sp.n
  let h := n / 2
  let nI : Int := Int.ofNat n
  let n2 : Int := nI * nI
  let n3 : Int := n2 * nI
  let n4 : Int := n2 * n2
  let alpI : Int := Int.ofNat sp.alpNat
  if r == 0 && c == 0 then
    48 * n4 * Int.ofNat sp.g2Nat
  else if r == 0 then
    let j := c - 1
    if j == h then
      96 * n3 * dmuPos sp h + 48 * n4 * sp.s1Int
    else
      96 * n3 * (dmuPos sp (n - j) + dmuPos sp j) + 96 * n4 * sp.s1Int
  else if c == 0 then
    let i := r - 1
    if i == h then
      96 * n3 * dmuPos sp h + 48 * n4 * sp.s1Int
    else
      96 * n3 * (dmuPos sp (n - i) + dmuPos sp i) + 96 * n4 * sp.s1Int
  else
    let i := r - 1
    let j := c - 1
    if i == h && j == h then
      48 * n4 * (getNu sp h + Int.ofNat (getLam sp h)) - 48 * n3 * smu sp 0 + 32 * nI * alpI
    else if i == h then
      48 * n4 * (getNu sp j + getNu sp h) - 96 * n3 * smu sp (h - j)
    else if j == h then
      48 * n4 * (getNu sp i + getNu sp h) - 96 * n3 * smu sp (h - i)
    else
      let core : Int :=
        96 * n4 * (getNu sp i + getNu sp j)
        - 96 * n3 * (smu sp (absDiffNat i j) + smu sp (n - i - j))
      if i == j then
        core + 96 * n4 * Int.ofNat (getLam sp i) + (if i == 0 then 128 * nI * alpI else 64 * nI * alpI)
      else
        core

/-! ### Balanced Band-8 `WordTree` (Depth 11 = `8` rows × `256` cols) -/

inductive WordTree : Type where
  | zero : WordTree
  | leaf : Int → WordTree
  | node : WordTree → WordTree → WordTree

def addWordTree : Nat → Nat → Int → WordTree → WordTree
  | 0, _, d, .zero => .leaf d
  | 0, _, d, .leaf v => .leaf (v + d)
  | 0, _, _, t => t
  | k + 1, idx, d, .zero =>
    if idx % 2 == 0 then .node (addWordTree k (idx / 2) d .zero) .zero
    else .node .zero (addWordTree k (idx / 2) d .zero)
  | k + 1, idx, d, .node l r =>
    if idx % 2 == 0 then .node (addWordTree k (idx / 2) d l) r
    else .node l (addWordTree k (idx / 2) d r)
  | _, _, _, t => t

def getWordTree : Nat → Nat → WordTree → Int
  | _, _, .zero => 0
  | 0, _, .leaf v => v
  | k + 1, idx, .node l r =>
    if idx % 2 == 0 then getWordTree k (idx / 2) l
    else getWordTree k (idx / 2) r
  | _, _, _ => 0

def mergeWordTree : WordTree → WordTree → WordTree
  | .zero, t2 => t2
  | t1, .zero => t1
  | .leaf v1, .leaf v2 => .leaf (v1 + v2)
  | .node l1 r1, .node l2 r2 => .node (mergeWordTree l1 l2) (mergeWordTree r1 r2)
  | t1, _ => t1

def addBandDir (rLo rHi r c : Nat) (delta : Int) (t : WordTree) : WordTree :=
  if delta != 0 && rLo <= r && r < rHi then
    addWordTree 11 ((r - rLo) * 256 + c) delta t
  else t

def addBandSym (rLo rHi r c : Nat) (delta : Int) (t : WordTree) : WordTree :=
  let t1 := addBandDir rLo rHi r c delta t
  addBandDir rLo rHi c r delta t1

/-! ### Band-Filtered Cut Accumulation (Odd & Even) -/

def oddRowSign (n h a : Nat) : Nat × Int :=
  if a == h then (0, 0)
  else if a < h then (1 + a, 1)
  else (1 + (n - a), -1)

def evenRow (n a : Nat) : Nat :=
  1 + (if a <= n - a then a else n - a)

def subZPairBand (isEven : Bool) (n h rLo rHi a b : Nat) (delta : Int) (t : WordTree) : WordTree :=
  if isEven then
    addBandSym rLo rHi (evenRow n a) (evenRow n b) (-delta) t
  else
    let (oa, sa) := oddRowSign n h a
    let (ob, sb) := oddRowSign n h b
    if sa == 0 || sb == 0 then t
    else addBandSym rLo rHi oa ob (-(sa * sb * delta)) t

def subRow0ZBand (isEven : Bool) (n h rLo rHi a : Nat) (delta : Int) (t : WordTree) : WordTree :=
  if isEven then t
  else
    let (oa, sa) := oddRowSign n h a
    if sa == 0 then t
    else addBandSym rLo rHi 0 oa (-(sa * delta)) t

def subRow1ZBand (isEven : Bool) (n _h rLo rHi a : Nat) (delta : Int) (t : WordTree) : WordTree :=
  if !isEven then t
  else addBandSym rLo rHi 0 (evenRow n a) (-delta) t

/-- Fast outer-vertex-filtered hypermetric accumulation:
for every `(vp, cp)` in `allTerms`, ONLY iterates over `vq` if `vp` maps into `[rLo, rHi)`! -/
def rowInBand (isEven : Bool) (n h rLo rHi v : Nat) : Bool :=
  if isEven then
    let r := evenRow n v
    rLo <= r && r < rHi
  else
    let (r, s) := oddRowSign n h v
    s != 0 && rLo <= r && r < rHi

def applyHypInstanceBand (isEven : Bool) (n h rLo rHi : Nat) (sb bw hw : Int)
    (hasTerm : Bool) (terms : List (Nat × Int)) : WordTree :=
  -- Pairwise terms among `terms`: each active vertex builds its own small WordTree (depth <= 8)
  -- and merges via `mergeWordTree`, keeping WHNF recursion depth O(log N) even for K9 facets!
  let t1 :=
    if !hasTerm then .zero
    else
      let rec outer : List (Nat × Int) → WordTree
        | [] => .zero
        | (vp, cp) :: rest =>
          let tRest := outer rest
          if !rowInBand isEven n h rLo rHi vp then tRest
          else
            let (rp, sp) := if isEven then (evenRow n vp, (1 : Int)) else oddRowSign n h vp
            let rec inner : List (Nat × Int) → WordTree → WordTree
              | [], a => a
              | (vq, cq) :: qs, a =>
                if vq == vp then inner qs a
                else
                  let (rq, sq) := if isEven then (evenRow n vq, (1 : Int)) else oddRowSign n h vq
                  if sq == 0 then inner qs a
                  else inner qs (addBandDir rLo rHi rp rq (-(sp * sq * cp * cq * hw)) a)
            mergeWordTree (inner terms .zero) tRest
      outer terms
  -- Wrapped boundary links (0, v) and (n, v) combined into row 1:
  if sb == 0 || (if isEven then sb == -1 else sb == 1) then t1
  else
    let rec wbLoop : List (Nat × Int) → WordTree → WordTree
      | [], acc => acc
      | (v, c) :: rest, acc =>
        let sg := bw * c
        if isEven then
          wbLoop rest (addBandSym rLo rHi 1 (evenRow n v) (-(2 * sg * hw)) acc)
        else
          let (ov, sv) := oddRowSign n h v
          if sv == 0 then wbLoop rest acc
          else wbLoop rest (addBandSym rLo rHi 1 ov (-(2 * sv * sg * hw)) acc)
    mergeWordTree t1 (wbLoop terms .zero)

def anyTermInBand (n rLo rHi : Nat) : List (Nat × Int) → Bool
  | [] => false
  | (v, _) :: rest =>
    let r := evenRow n v
    (rLo <= r && r < rHi) || anyTermInBand n rLo rHi rest

def evalOrbitBand (isEven : Bool) (n h rLo rHi : Nat) (n4 : Int) (orb : CutOrbit) : WordTree :=
  match orb with
  | .hyp isSelf sb bw terms wq =>
    let hasTerm := anyTermInBand n rLo rHi terms
    let wbActive := sb != 0 && (if isEven then sb == 1 else sb == -1)
    if (!wbActive || rLo > 1) && !hasTerm then .zero
    else
      let hw : Int := 24 * n4 * Int.ofNat wq
      if !hasTerm && !isSelf then
        -- Symmetric twin has identical (1, col) wrapped-boundary contribution: double hw once!
        applyHypInstanceBand isEven n h rLo rHi sb bw (2 * hw) false terms
      else
        let t1 := applyHypInstanceBand isEven n h rLo rHi sb bw hw hasTerm terms
        if isSelf then t1
        else
          let termsR := terms.reverse.map (fun (v, c) => (n - v, c))
          let bwR := if sb != 0 then sb * bw else 0
          mergeWordTree t1 (applyHypInstanceBand isEven n h rLo rHi sb bwR hw hasTerm termsR)
  | .bnd isSelf a b sgn wq =>
    if rLo > 1 && !(rLo <= evenRow n b && evenRow n b < rHi) then .zero
    else
      let hw : Int := 24 * n4 * Int.ofNat wq
      if a == 0 && b == n && isSelf then
        subZPairBand isEven n h rLo rHi 0 n (sgn * hw) .zero
      else
        let t1 := subZPairBand isEven n h rLo rHi 0 b (sgn * hw) .zero
        subZPairBand isEven n h rLo rHi (n - b) n (sgn * hw) t1
  | .dbnd isSelf typ i sa sb wq =>
    if rLo > 1 && !(typ == 1 && rLo <= evenRow n i && evenRow n i < rHi) then .zero
    else
      let hw : Int := 24 * n4 * Int.ofNat wq
      let qw : Int := 12 * n4 * Int.ofNat wq
      if typ == 1 then
        let t0 := subRow0ZBand isEven n h rLo rHi 0 (sa * hw) .zero
        let t1 := subRow0ZBand isEven n h rLo rHi i (sb * qw) t0
        let t2 := subRow1ZBand isEven n h rLo rHi i (-(sb * hw)) t1
        let t3 := subZPairBand isEven n h rLo rHi 0 i (sa * sb * hw) t2
        let sa2 := -sa; let sb2 := -sb; let i2 := n - i
        let t4 := subRow0ZBand isEven n h rLo rHi n (sa2 * hw) t3
        let t5 := subRow0ZBand isEven n h rLo rHi i2 (sb2 * qw) t4
        let t6 := subRow1ZBand isEven n h rLo rHi i2 (sb2 * hw) t5
        subZPairBand isEven n h rLo rHi n i2 (sa2 * sb2 * hw) t6
      else if typ == 3 && isSelf then
        let t0 := subRow0ZBand isEven n h rLo rHi 0 (sa * qw) .zero
        let t1 := subRow0ZBand isEven n h rLo rHi n (sb * qw) t0
        let t2 := subRow1ZBand isEven n h rLo rHi 0 (sa * hw) t1
        let t3 := subRow1ZBand isEven n h rLo rHi n (-(sb * hw)) t2
        subZPairBand isEven n h rLo rHi 0 n (sa * sb * hw) t3
      else
        let t1 := subZPairBand isEven n h rLo rHi 0 n hw .zero
        subZPairBand isEven n h rLo rHi 0 n hw t1

def pairMergeTree : List WordTree → List WordTree
  | t1 :: t2 :: rest => mergeWordTree t1 t2 :: pairMergeTree rest
  | xs => xs

def reduceTree16 (xs : List WordTree) : WordTree :=
  match pairMergeTree (pairMergeTree (pairMergeTree (pairMergeTree xs))) with
  | t :: _ => t
  | [] => .zero

def reduceTree32 (xs : List WordTree) : WordTree :=
  match pairMergeTree (pairMergeTree (pairMergeTree (pairMergeTree (pairMergeTree xs)))) with
  | t :: _ => t
  | [] => .zero

/-- Accumulate `orbitBatches : List (List (List CutOrbit))` (`<= 32` × `<= 16` × `<= 16`) for band `[rLo, rHi)`. -/
def evalAllOrbitsBand (isEven : Bool) (n rLo rHi : Nat)
    (batches : List (List (List CutOrbit))) : WordTree :=
  let h := n / 2
  let n4 : Int := Int.ofNat (n ^ 4)
  reduceTree32 (batches.map fun grp =>
    reduceTree16 (grp.map fun sub =>
      reduceTree16 (sub.map (evalOrbitBand isEven n h rLo rHi n4))))

/-! ### Orbit Validation & Cost Computation (Bounded Depth) -/

def isPmOne (s : Int) : Bool := s == 1 || s == -1

def checkStrictlyInc (prev : Nat) (n : Nat) : List (Nat × Int) → Bool
  | [] => true
  | (v, c) :: rest => prev < v && v < n && c != 0 && checkStrictlyInc v n rest

def sumTermsC : List (Nat × Int) → Int
  | [] => 0
  | (_, c) :: rest => c + sumTermsC rest

def sumTermsCSq : List (Nat × Int) → Int
  | [] => 0
  | (_, c) :: rest => c * c + sumTermsCSq rest

def checkSingleOrbit (n : Nat) (orb : CutOrbit) : Bool × Nat :=
  match orb with
  | .hyp isSelf sb bw terms wq =>
    if wq == 0 || terms.isEmpty then (false, 0)
    else if !(sb == 0 || isPmOne sb) then (false, 0)
    else if sb == 0 && bw != 0 then (false, 0)
    else if sb != 0 && !isPmOne bw then (false, 0)
    else if !checkStrictlyInc 0 n terms then (false, 0)
    else
      let totC := (if sb != 0 then bw else 0) + sumTermsC terms
      if totC % 2 == 0 then (false, 0)
      else
        let sqSum := (if sb != 0 then bw * bw else 0) + sumTermsCSq terms
        let mult : Nat := if isSelf then 1 else 2
        (true, mult * 3 * (sqSum - 1).toNat * wq)
  | .bnd isSelf a b sgn wq =>
    if wq == 0 || !isPmOne sgn then (false, 0)
    else if a == 0 && b == n && isSelf then (true, wq)
    else if a == 0 && 1 <= b && b < n && !isSelf then (true, 6 * wq)
    else (false, 0)
  | .dbnd isSelf typ i sa sb wq =>
    if wq == 0 || !isPmOne sa || !isPmOne sb then (false, 0)
    else if typ == 1 && 1 <= i && i < n && !isSelf then (true, 6 * wq)
    else if typ == 3 && i == 0 && isSelf && sb == -sa then (true, wq)
    else if typ == 3 && i == 0 && !isSelf && sa == 1 && sb == 1 then (true, 2 * wq)
    else (false, 0)

def pairCombineCost : List (Bool × Nat) → List (Bool × Nat)
  | (o1, c1) :: (o2, c2) :: rest => (o1 && o2, c1 + c2) :: pairCombineCost rest
  | xs => xs

def reduceCost16 (xs : List (Bool × Nat)) : Bool × Nat :=
  match pairCombineCost (pairCombineCost (pairCombineCost (pairCombineCost xs))) with
  | r :: _ => r
  | [] => (true, 0)

def reduceCost32 (xs : List (Bool × Nat)) : Bool × Nat :=
  match pairCombineCost (pairCombineCost (pairCombineCost (pairCombineCost (pairCombineCost xs)))) with
  | r :: _ => r
  | [] => (true, 0)

def checkOrbitBatch (n : Nat) (grp : List (List CutOrbit)) : Bool × Nat :=
  reduceCost16 (grp.map fun sub => reduceCost16 (sub.map (checkSingleOrbit n)))

def checkAllOrbits (n : Nat) (batches : List (List (List CutOrbit))) : Bool × Nat :=
  reduceCost32 (batches.map (checkOrbitBatch n))

/-! ### Kronecker Cholesky-Gershgorin Primitives -/

def revSubWord : Nat → Nat → Nat → Nat → Bool × Nat × Nat
  | 0, w, rAcc, sAcc => (w == 0, rAcc, sAcc)
  | k + 1, w, rAcc, sAcc =>
    let limb := w % baseSlot
    if !(limb < limbCap) then (false, 0, 0)
    else revSubWord k (w / baseSlot) (rAcc * baseSlot + limb) (sAcc + limb)

def verifyRowFromSubs (dim : Nat) (subs : List Nat) (pF pR uS : Nat) : Bool :=
  let rec go : Nat → List Nat → Nat → Nat → Nat → Nat → Bool
    | _, [], fAcc, _, rAcc, sAcc => fAcc == pF && rAcc == pR && sAcc == uS
    | rem, sw :: sws, fAcc, fPow, rAcc, sAcc =>
      let len := if rem <= 16 then rem else 16
      let (ok, rSw, sSw) := revSubWord len sw 0 0
      if !ok then false
      else
        let rShift := if len == 16 then base16 else (baseSlot ^ len)
        go (rem - len) sws (fAcc + sw * fPow) (fPow * base16) (rAcc * rShift + rSw) (sAcc + sSw)
  go dim subs 0 1 0 0

def verifyGroupMeta (dim : Nat) : List (List Nat) → List Nat → List Nat → List Nat → Bool
  | [], [], [], [] => true
  | sb :: sbs, pf :: pfs, pr :: prs, us :: uss =>
    verifyRowFromSubs dim sb pf pr us && verifyGroupMeta dim sbs pfs prs uss
  | _, _, _, _ => false

def pairSumNat : List Nat → List Nat
  | a :: b :: rest => (a + b) :: pairSumNat rest
  | xs => xs

def treeSum16 (xs : List Nat) : Nat :=
  match pairSumNat (pairSumNat (pairSumNat (pairSumNat xs))) with
  | s :: _ => s
  | [] => 0

def treeSum32 (xs : List Nat) : Nat :=
  match pairSumNat (pairSumNat (pairSumNat (pairSumNat (pairSumNat xs)))) with
  | s :: _ => s
  | [] => 0

def pairSumInt : List Int → List Int
  | a :: b :: rest => (a + b) :: pairSumInt rest
  | xs => xs

def treeSumInt16 (xs : List Int) : Int :=
  match pairSumInt (pairSumInt (pairSumInt (pairSumInt xs))) with
  | s :: _ => s
  | [] => 0

def treeSumInt32 (xs : List Int) : Int :=
  match pairSumInt (pairSumInt (pairSumInt (pairSumInt (pairSumInt xs)))) with
  | s :: _ => s
  | [] => 0

/-- Check one 16-column block of row `i` using on-the-fly `baseEntry + cutTree`. -/
def gershBlock16OnTheFly (isEven : Bool) (sp : LeafSpec) (cutTree : WordTree)
    (S_nat dKB2 shiftMid rLo i jBase pFi uSi : Nat) :
    Nat → List Nat → List Nat → List Nat → Bool × Nat × List Nat
  | _, [], [], offs => (true, 0, offs)
  | k, pRj :: pRs, uSj :: uSs, offs =>
    let j := jBase + k
    let baseVal := if isEven then baseEvenEntry sp i j else baseOddEntry sp i j
    let cutVal := getWordTree 11 ((i - rLo) * 256 + j) cutTree
    let mij := baseVal + cutVal
    let dotU := ((pFi * pRj) / shiftMid) % baseSlot
    let eij : Int :=
      Int.ofNat Q2_nat * mij + Int.ofNat (S_nat * KB_nat * (uSi + uSj)) -
      Int.ofNat (S_nat * (dotU + dKB2))
    if j == i then
      if !(0 < eij) then (false, 0, [])
      else
        let (ok, _, offsRest) :=
          gershBlock16OnTheFly isEven sp cutTree S_nat dKB2 shiftMid rLo i jBase pFi uSi (k + 1) pRs uSs offs
        (ok, eij.natAbs, offsRest)
    else
      let (ok, diag, offsRest) :=
        gershBlock16OnTheFly isEven sp cutTree S_nat dKB2 shiftMid rLo i jBase pFi uSi (k + 1) pRs uSs (eij.natAbs :: offs)
      (ok, diag, offsRest)
  | _, _, _, _ => (false, 0, [])

def gershRowAllBlocksOnTheFly (isEven : Bool) (sp : LeafSpec) (cutTree : WordTree)
    (S_nat dKB2 shiftMid rLo i pFi uSi : Nat) :
    Nat → List (List Nat) → List (List Nat) → Nat → List Nat → Bool
  | _, [], [], diagVal, blockSums => treeSum16 blockSums < diagVal
  | jBase, rGrp :: rGs, uGrp :: uGs, diagVal, blockSums =>
    let (ok, dBlk, offsBlk) :=
      gershBlock16OnTheFly isEven sp cutTree S_nat dKB2 shiftMid rLo i jBase pFi uSi 0 rGrp uGrp []
    if !ok then false
    else
      let dNext := if dBlk == 0 then diagVal else dBlk
      gershRowAllBlocksOnTheFly isEven sp cutTree S_nat dKB2 shiftMid rLo i pFi uSi
        (jBase + 16) rGs uGs dNext (treeSum16 offsBlk :: blockSums)
  | _, _, _, _, _ => false

def checkRowBand8 (isEven : Bool) (sp : LeafSpec) (batches : List (List (List CutOrbit)))
    (S_nat dKB2 shiftMid rLo : Nat) (bRevGroups uSumGroups : List (List Nat))
    (pF_band uS_band : List Nat) : Bool :=
  let rHi := rLo + pF_band.length
  let cutTree := evalAllOrbitsBand isEven sp.n rLo rHi batches
  let rec go : Nat → List Nat → List Nat → Bool
    | _, [], [] => true
    | i, pf :: pfs, us :: uss =>
      gershRowAllBlocksOnTheFly isEven sp cutTree S_nat dKB2 shiftMid rLo i pf us 0 bRevGroups uSumGroups 0 [] &&
        go (i + 1) pfs uss
    | _, _, _ => false
  go rLo pF_band uS_band

/-! ### Bounded-Depth Quarter-Split Row-1 Verification (for dense wrapped-boundary row 1) -/

def evalRow1Block (t : WordTree) (cBase : Nat) : Nat → List Int
  | 0 => []
  | k + 1 => getWordTree 11 cBase t :: evalRow1Block t (cBase + 1) k

def evalRow1Chunk (isEven : Bool) (n : Nat) (chunk : List (List (List CutOrbit))) (dim : Nat) : List (List Int) :=
  let t := evalAllOrbitsBand isEven n 1 2 chunk
  let nBlk := (dim + 15) / 16
  let rec go : Nat → Nat → List (List Int)
    | 0, _ => []
    | b + 1, cBase =>
      let len := if dim - cBase <= 16 then dim - cBase else 16
      evalRow1Block t cBase len :: go b (cBase + 16)
  go nBlk 0

def addIntList : List Int → List Int → List Int
  | a :: as, b :: bs => (a + b) :: addIntList as bs
  | [], bs => bs
  | as, [] => as

def addRowChunks : List (List Int) → List (List Int) → List (List Int)
  | a :: as, b :: bs => addIntList a b :: addRowChunks as bs
  | [], bs => bs
  | as, [] => as

def blockToRowTree (cBase : Nat) : List Int → WordTree → WordTree
  | [], t => t
  | v :: vs, t =>
    let t' := if v == 0 then t else addWordTree 11 cBase v t
    blockToRowTree (cBase + 1) vs t'

def chunksToRowTree (cBase : Nat) : List (List Int) → WordTree → WordTree
  | [], t => t
  | blk :: blks, t => chunksToRowTree (cBase + 16) blks (blockToRowTree cBase blk t)

def checkRow1FromChunks (isEven : Bool) (sp : LeafSpec)
    (S_nat dKB2 shiftMid : Nat) (bRevGroups uSumGroups : List (List Nat))
    (pF1 uS1 : Nat) (rowChunks : List (List Int)) : Bool :=
  let cutTree := chunksToRowTree 0 rowChunks .zero
  gershRowAllBlocksOnTheFly isEven sp cutTree S_nat dKB2 shiftMid 1 1 pF1 uS1 0 bRevGroups uSumGroups 0 []

/-! ### Bounded-Depth Exact Scalar & `T(i)` Verification -/

def checkChunkLengths {α : Type} (chunkSize totalLen : Nat) (chunks : List (List α)) : Bool :=
  let rec go : Nat → List (List α) → Bool
    | rem, [] => rem == 0
    | rem, c :: cs =>
      let exp := if rem <= chunkSize then rem else chunkSize
      c.length == exp && go (rem - exp) cs
  go totalLen chunks

def sumRange32 (f : Nat → Int) (start len : Nat) : Int :=
  let rec go : Nat → Nat → List Int
    | 0, _ => []
    | k + 1, idx => f idx :: go k (idx + 1)
  treeSumInt32 (go len start)

def sumRangeNat16 (f : Nat → Nat) (start len : Nat) : Nat :=
  let rec go : Nat → Nat → List Nat
    | 0, _ => []
    | k + 1, idx => f idx :: go k (idx + 1)
  treeSum16 (go len start)

def sumRangeNat32 (f : Nat → Nat) (start len : Nat) : Nat :=
  let rec go : Nat → Nat → List Nat
    | 0, _ => []
    | k + 1, idx => f idx :: go k (idx + 1)
  treeSum32 (go len start)

/-- Sum `f 0 + ... + f (total - 1)` in 32-element chunks (total `<= 1024`, depth `<= 32`). -/
def sumIntBounded (total : Nat) (f : Nat → Int) : Int :=
  let nChunks := (total + 31) / 32
  let rec go : Nat → Nat → List Int
    | 0, _ => []
    | c + 1, base =>
      let len := if total - base <= 32 then total - base else 32
      sumRange32 f base len :: go c (base + 32)
  treeSumInt32 (go nChunks 0)

def sumNatBounded32 (total : Nat) (f : Nat → Nat) : Nat :=
  let nChunks := (total + 31) / 32
  let rec go : Nat → Nat → List Nat
    | 0, _ => []
    | c + 1, base =>
      let len := if total - base <= 32 then total - base else 32
      sumRangeNat32 f base len :: go c (base + 32)
  treeSum32 (go nChunks 0)

def sumNatBounded16 (total : Nat) (f : Nat → Nat) : Nat :=
  let nChunks := (total + 15) / 16
  let rec go : Nat → Nat → List Nat
    | 0, _ => []
    | c + 1, base =>
      let len := if total - base <= 16 then total - base else 16
      sumRangeNat16 f base len :: go c (base + 16)
  treeSum16 (go nChunks 0)

/-- Verify `tChunks` equals the exact `O(n)` recurrence for `T(0..h-1)` (depth `<= 32`). -/
def checkTChunks (sp : LeafSpec) : Bool :=
  let n := sp.n
  let h := n / 2
  let t0Ref : Int := dmuPos sp n + 2 * sumIntBounded (n - 1) (fun k => dmuPos sp (k + 1))
  if !(getT sp 0 == t0Ref) then false
  else
    let checkStep (i : Nat) : Bool :=
      getT sp (i + 1) == getT sp i - (dmuPos sp (i + 1) + dmuPos sp i + dmuPos sp (n - i) + dmuPos sp (n - i - 1))
    let rec checkBlock : Nat → Nat → Bool
      | 0, _ => true
      | k + 1, idx => checkStep idx && checkBlock k (idx + 1)
    let nChunks := (h - 1 + 15) / 16
    let rec checkAll : Nat → Nat → Bool
      | 0, _ => true
      | c + 1, base =>
        let len := if (h - 1) - base <= 16 then (h - 1) - base else 16
        checkBlock len base && checkAll c (base + 16)
    checkAll nChunks 0

def computeTrWCNum (sp : LeafSpec) : Int :=
  let n := sp.n
  let nI : Int := Int.ofNat n
  (6 * nI - 2) * (2 * getMu sp n)
  + 2 * (getMu sp (2 * n) + getMu sp 0)
  + sumIntBounded (n - 1) (fun k =>
      let d := k + 1
      12 * Int.ofNat (n - d) * smu sp d)

def checkV4Lags (sp : LeafSpec) : Nat → List (Nat × Nat) → Bool × Nat × Nat
  | _, [] => (true, 0, 0)
  | prevJ, (j, xq) :: rest =>
    if !(prevJ < j && j < sp.n && 0 < xq) then (false, 0, 0)
    else
      let capP := getMu sp (sp.n + j)
      let capM := getMu sp (sp.n - j)
      let xI : Int := Int.ofNat xq
      if !(xI <= capP && xI <= capM) then (false, 0, 0)
      else
        let (ok, sx, s6jx) := checkV4Lags sp j rest
        (ok, sx + xq, s6jx + 6 * j * xq)

def checkLeafScalar (sp : LeafSpec) (cutCost6 : Nat) : Bool :=
  let n := sp.n
  let h := n / 2
  if !(2 <= n && n <= 500 && n % 2 == 0 && 0 < sp.hLoDen && 0 < sp.hHiDen) then false
  else if !(checkChunkLengths 32 (2 * n + 1) sp.muChunks &&
            checkChunkLengths 16 (h + 1) sp.lamChunks &&
            checkChunkLengths 16 (h + 1) sp.nuChunks &&
            checkChunkLengths 16 h sp.tChunks) then false
  else if !(sp.hLoNum * sp.hHiDen < sp.hHiNum * sp.hLoDen) then false
  else if !checkTChunks sp then false
  else
    let (okV4, sumX, sum6jX) := checkV4Lags sp 0 sp.xLags
    if !okV4 then false
    else
      let mu0 := getMu sp n
      let negMu0 : Nat := if mu0 < 0 then (-mu0).toNat else 0
      if !(2 * sum6jX <= n * sp.thetaNat + 2 * negMu0) then false
      else
        let twoNpos := sumNatBounded32 (2 * n + 1) (fun k =>
          let w : Nat := if k == 0 || k == 2 * n then 1 else 2
          let m := getMu sp k
          let p : Nat := if 0 < m then m.toNat else 0
          w * p)
        if !(4 * sumX < twoNpos) then false
        else
          let twoDenom : Int := Int.ofNat (twoNpos - 4 * sumX)
          let lam0 := getLam sp 0
          let lamMid := getLam sp h
          let innerLamPairs := sumNatBounded16 (h - 1) (fun k => getLam sp (k + 1))
          let sumLamInner : Nat := 2 * innerLamPairs + lamMid
          let trWCNum := computeTrWCNum sp
          let nI : Int := Int.ofNat n
          let n2 : Int := nI * nI
          let baseNum : Int :=
            2 * nI * trWCNum
            - 12 * n2 * Int.ofNat sp.g0Nat
            - n2 * Int.ofNat sp.g2Nat
            - 8 * n2 * Int.ofNat lam0
            - 12 * n2 * Int.ofNat sumLamInner
            - 8 * Int.ofNat sp.alpNat
            - 2 * n2 * Int.ofNat cutCost6
          let e0 : Nat := if lam0 < sp.thetaNat then sp.thetaNat - lam0 else 0
          let eMid : Nat := if lamMid < sp.thetaNat then sp.thetaNat - lamMid else 0
          let ePairs : Nat := sumNatBounded16 (h - 1) (fun k =>
            let lv := getLam sp (k + 1)
            if lv < sp.thetaNat then sp.thetaNat - lv else 0)
          let threeEth : Int := Int.ofNat (2 * e0 + 6 * ePairs + 3 * eMid)
          let checkEnd (pNat qNat : Nat) : Bool :=
            let pI : Int := Int.ofNat pNat
            let qI : Int := Int.ofNat qNat
            let q2 : Int := qI * qI
            let endNum : Int :=
              baseNum * q2 - 12 * n2 * Int.ofNat sp.alpNat * (pI * pI) + 12 * n2 * sp.betInt * pI * qI
            targetNum * (24 * n2 * q2 * twoDenom) <= targetDen * (endNum - 4 * n2 * q2 * threeEth)
          checkEnd sp.hLoNum sp.hLoDen && checkEnd sp.hHiNum sp.hHiDen

end Erdos36.CertKernel

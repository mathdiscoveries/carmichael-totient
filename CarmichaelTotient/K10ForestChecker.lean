/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

/-!
# `Init`-Only Reflective Checker for the `k = 10` Descent Forest (`m ≥ 10 ^ 60`)

Zero-Mathlib executable specification and pure-`Bool` checkers shared by all sharded
`K10ForestPrimes*` and `K10ForestCert*` certificate modules, so every certificate shard
compiles in sub-second time and tiny memory without loading Mathlib.

Soundness into `Nat.Prime`, `K10DescentTree`, `K10RungCertificate 60`, and
`IsDivisibleTotientWitness 10 m → 10 ^ 60 ≤ m` is proved in `CarmichaelTotient.K10ForestKernel`.
-/

@[expose] public section

namespace CarmichaelTotient.K10Forest

/-- Binary radix tree keyed by `Nat` (O(log N) lookup in the Lean 4 kernel). -/
inductive BinTree (α : Type) where
  | empty : BinTree α
  | node (val : α) (left right : BinTree α) : BinTree α
  deriving Repr, DecidableEq

/-- Lookup `idx` in `BinTree α`, returning `dflt` on empty branches.
Structurally recursive on the tree (`O(log N)` kernel steps, zero well-founded overhead). -/
def BinTree.getD {α : Type} (dflt : α) : BinTree α → Nat → α
  | .empty, _ => dflt
  | .node v l r, idx =>
    match idx with
    | 0 => v
    | n + 1 =>
      if n % 2 == 0 then l.getD dflt (n / 2)
      else r.getD dflt (n / 2)

/-- Key-preserving structural check over every stored node in a `BinTree α`, passing exact radix
key `key` and stride `step` (`2 ^ depth`) so every visited node satisfies `t.getD dflt key = v`.
Recursion depth equals tree height (≤ 8 for `a < 200`, `b < 87`). -/
def BinTree.allWithKeyAux {α : Type} (p : Nat → α → Bool) :
    Nat → Nat → BinTree α → Bool
  | _, _, .empty => true
  | key, step, .node v l r =>
    p key v &&
    l.allWithKeyAux p (key + step) (2 * step) &&
    r.allWithKeyAux p (key + 2 * step) (2 * step)

/-- Check `p key val = true` at every stored node of `t` with its exact radix lookup key `key`. -/
def BinTree.allWithKey {α : Type} (p : Nat → α → Bool) (t : BinTree α) : Bool :=
  t.allWithKeyAux p 0 1

/-- Structural universal predicate over all nodes stored in a `BinTree α`. -/
def BinTree.Forall {α : Type} (P : α → Prop) : BinTree α → Prop
  | .empty => True
  | .node v l r => P v ∧ l.Forall P ∧ r.Forall P

/-- 4-step-unrolled list lookup (recursion depth ≤ `len / 4 + 1 ≤ 14` for shards of size ≤ 55). -/
def listGet4? {α : Type} : List α → Nat → Option α
  | a :: _, 0 => some a
  | _ :: b :: _, 1 => some b
  | _ :: _ :: c :: _, 2 => some c
  | _ :: _ :: _ :: d :: _, 3 => some d
  | _ :: _ :: _ :: _ :: rest, n + 4 => listGet4? rest n
  | _, _ => none

/-- Exact literal `2 ^ 200` (avoids recomputing `2 ^ 200` per prime during kernel evaluation). -/
def twoPow200 : Nat :=
  1606938044258990275541962092341162602522202993782792835301376

/-- Exact literal `10 ^ 60` (avoids recomputing `10 ^ 60` per leaf during kernel evaluation). -/
def tenPow60 : Nat :=
  1000000000000000000000000000000000000000000000000000000000000

/-! ## Part 1: `Init`-Only Prime Table & Single-Witness Lucas Certificate Checker -/

/-- Single bit step of binary modular exponentiation. -/
def modPowStep1 (acc base exp m : Nat) : Nat × Nat × Nat :=
  if exp == 0 then (acc, base, 0)
  else
    let acc' := if exp % 2 == 1 then (acc * base) % m else acc
    let sq := (base * base) % m
    (acc', sq, exp / 2)

/-- 4-bit-unrolled tail-recursive binary modular exponentiation: each call consumes 4 exponent
bits and forces strict WHNF evaluation via `Nat.ble 0`, so `fuel = 50` covers exponents `< 2 ^ 200`
with recursion depth ≤ 50 (well below Lean's default `maxRecDepth = 512`). -/
def modPowAuxK10 : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, acc, _, _, _ => acc
  | k + 1, acc, base, exp, m =>
    if exp == 0 then acc
    else
      let (a1, b1, e1) := modPowStep1 acc base exp m
      let (a2, b2, e2) := modPowStep1 a1 b1 e1 m
      let (a3, b3, e3) := modPowStep1 a2 b2 e2 m
      let (a4, b4, e4) := modPowStep1 a3 b3 e3 m
      if Nat.ble 0 a4 && Nat.ble 0 b4 && Nat.ble 0 e4 then
        modPowAuxK10 k a4 b4 e4 m
      else
        a4

/-- Binary modular exponentiation with explicit 4-bit-chunk step bound `fuel` (`4 * fuel` bits). -/
def modPowFuelK10 (fuel a e m : Nat) : Nat :=
  modPowAuxK10 fuel (1 % m) (a % m) e m

/-- Trial division helper for small primes `p < 50`. -/
def noDivisorAux (p : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, d =>
    if Nat.blt p (d * d) then true
    else if p % d == 0 then false
    else noDivisorAux p fuel (d + 1)

/-- Pure-`Bool` primality check for small `p` (`p < 50`, fuel 10 covers `d ≤ 11`, `11^2 = 121 > 50`). -/
def isSmallPrimeBool (p : Nat) : Bool :=
  Nat.ble 2 p && Nat.blt p 50 && noDivisorAux p 10 2

/-- One primality certificate entry `(p, witness, pf)` where `pf` lists `(qIdx, exp)` pairs
factoring `p - 1` strictly in terms of earlier prime-table indices `qIdx < myIdx`. -/
structure PrimeCert where
  p : Nat
  witness : Nat
  pf : List (Nat × Nat)
  deriving Repr, DecidableEq

/-- Evaluate `∏ (qIdx, exp) ∈ pf, (pt qIdx) ^ exp` while checking `qIdx < bound` and `1 ≤ exp`. -/
def checkAndProdPF (pt : Nat → Nat) (bound : Nat) : List (Nat × Nat) → Option Nat
  | [] => some 1
  | (qIdx, e) :: rest =>
    if Nat.blt qIdx bound && Nat.ble 1 e then
      match checkAndProdPF pt bound rest with
      | none => none
      | some acc => some ((pt qIdx) ^ e * acc)
    else
      none

/-- Check the Lucas order condition `a ^ ((p - 1) / q) % p ≠ 1` for every `(qIdx, _) ∈ pf`. -/
def checkLucasOrders (pt : Nat → Nat) (p a : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (qIdx, _) :: rest =>
    (modPowFuelK10 50 a ((p - 1) / pt qIdx) p != 1) && checkLucasOrders pt p a rest

/-- Check a single `PrimeCert` at prime-table index `idx`. -/
def checkPrimeCert (pt : Nat → Nat) (idx : Nat) (c : PrimeCert) : Bool :=
  (pt idx == c.p) &&
  if Nat.blt c.p 50 then
    isSmallPrimeBool c.p
  else
    Nat.ble 2 c.p &&
    Nat.blt (c.p - 1) twoPow200 &&
    match checkAndProdPF pt idx c.pf with
    | none => false
    | some prod =>
      (prod == c.p - 1) &&
      (modPowFuelK10 50 c.witness (c.p - 1) c.p == 1) &&
      checkLucasOrders pt c.p c.witness c.pf

/-- Check a contiguous batch of prime certificates starting at table index `idx`. -/
def checkPrimeBatch (pt : Nat → Nat) : Nat → List PrimeCert → Bool
  | _, [] => true
  | idx, c :: cs => checkPrimeCert pt idx c && checkPrimeBatch pt (idx + 1) cs

/-! ## Part 2: `Init`-Only `k = 10` Descent Tree Checker -/

/-- One forced prime step (Lemma B if `isFive = true`, Lemma B2 if `isFive = false`). -/
structure K10ForceStep where
  pIdx : Nat
  dIdxs : List Nat
  ePairs : List (Nat × Nat)
  t : Nat
  isFive : Bool
  deriving Repr, DecidableEq

/-- Recursive `k = 10` descent tree (node + fate) directly encoding the proof structure. -/
inductive K10CertTree where
  | closed (forced : List K10ForceStep) (usedIdxs : List Nat)
  | power (forced : List K10ForceStep) (pIdx : Nat)
      (exactBranch : K10CertTree) (succBranch : K10CertTree)
  | lemmaC (forced : List K10ForceStep) (dIdxs : List Nat) (ePairs : List (Nat × Nat))
      (t : Nat) (isFive : Bool) (branches : List (Nat × K10CertTree))
  deriving Repr

/-- Abstract valuation state entry `(pIdx, k, exact)`. -/
abbrev K10State := List (Nat × Nat × Bool)

/-- Lookup the most recent `(k, exact)` entry for `pIdx` in `st`. -/
def lookupState : K10State → Nat → Option (Nat × Bool)
  | [], _ => none
  | (q, k, ex) :: rest, pIdx =>
    if q == pIdx then some (k, ex) else lookupState rest pIdx

/-- Linear check that `l : List Nat` is strictly increasing. -/
def isIncAux : Nat → List Nat → Bool
  | _, [] => true
  | prev, x :: xs => Nat.blt prev x && isIncAux x xs

/-- Linear check that `l : List Nat` is strictly increasing. -/
def isInc : List Nat → Bool
  | [] => true
  | x :: xs => isIncAux x xs

/-- Check whether `x` belongs to `l : List Nat`. -/
def memNatList (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => (x == y) || memNatList x ys

/-- Check `dIdxs` (all exact in `st`, `1 ≤ k`, strictly increasing prime values) and return
`(dPrimes, ∏ q ∈ D, q ^ (k - 1) * (q - 1))`. -/
def evalDList (pt : Nat → Nat) (st : K10State) : List Nat → Option (List Nat × Nat)
  | [] => some ([], 1)
  | qIdx :: rest =>
    match lookupState st qIdx with
    | some (k, true) =>
      if Nat.ble 1 k then
        match evalDList pt st rest with
        | none => none
        | some (ps, phiRest) =>
          let q := pt qIdx
          some (q :: ps, (q ^ (k - 1) * (q - 1)) * phiRest)
      else
        none
    | _ => none

/-- Check `ePairs` (each `q ∉ dPrimes`, `1 ≤ c`, `c + 1 ≤ k` in `st`, strictly increasing prime
values) and return `(ePrimes, ∏ (q, c), q ^ c)`. -/
def evalEList (pt : Nat → Nat) (st : K10State) (dPrimes : List Nat) :
    List (Nat × Nat) → Option (List Nat × Nat)
  | [] => some ([], 1)
  | (qIdx, c) :: rest =>
    let q := pt qIdx
    if !(memNatList q dPrimes) && Nat.ble 1 c then
      match lookupState st qIdx with
      | some (k, _) =>
        if Nat.ble (c + 1) k then
          match evalEList pt st dPrimes rest with
          | none => none
          | some (es, eRest) => some (q :: es, q ^ c * eRest)
        else
          none
      | none => none
    else
      none

/-- Validate `(dIdxs, ePairs, t, isFive)` against `st` and return `e * φ(d)` if valid. -/
def evalLemmaRHS (pt : Nat → Nat) (st : K10State)
    (dIdxs : List Nat) (ePairs : List (Nat × Nat)) (t : Nat) (isFive : Bool) : Option Nat :=
  let fullP := if isFive then 5 else 2
  let otherP := if isFive then 2 else 5
  match evalDList pt st dIdxs with
  | none => none
  | some (dPrimes, phiD) =>
    if isInc dPrimes && memNatList fullP dPrimes &&
       (!(memNatList otherP dPrimes) || (t == 0)) then
      match evalEList pt st dPrimes ePairs with
      | none => none
      | some (ePrimes, eVal) =>
        if isInc ePrimes then some (eVal * phiD) else none
    else
      none

/-- Apply a list of forced steps to `st`, returning the updated state if every step checks out. -/
def applyForcedSteps (pt : Nat → Nat) : K10State → List K10ForceStep → Option K10State
  | st, [] => some st
  | st, step :: rest =>
    match evalLemmaRHS pt st step.dIdxs step.ePairs step.t step.isFive with
    | none => none
    | some rhs =>
      let otherP := if step.isFive then 2 else 5
      let P := pt step.pIdx
      if (P - 1) * otherP ^ step.t == rhs then
        applyForcedSteps pt ((step.pIdx, 1, false) :: st) rest
      else
        none

/-- Evaluate `∏ pIdx ∈ usedIdxs, (pt pIdx) ^ (k - 1) * (pt pIdx - 1)` for a closed leaf,
checking `1 ≤ k` and returning `(primes, phiProd)`. -/
def evalClosedLeaf (pt : Nat → Nat) (st : K10State) : List Nat → Option (List Nat × Nat)
  | [] => some ([], 1)
  | pIdx :: rest =>
    match lookupState st pIdx with
    | some (k, _) =>
      if Nat.ble 1 k then
        match evalClosedLeaf pt st rest with
        | none => none
        | some (ps, phiRest) =>
          let p := pt pIdx
          some (p :: ps, (p ^ (k - 1) * (p - 1)) * phiRest)
      else
        none
    | none => none

/-- Compute `(branchPrimes, ∏ (pIdx, _) ∈ branches, (pt pIdx - 1))` while checking every
branch prime differs from `forbidP`. -/
def evalBranchPrimes (pt : Nat → Nat) (forbidP : Nat) :
    List (Nat × K10CertTree) → Option (List Nat × Nat)
  | [] => some ([], 1)
  | (pIdx, _) :: rest =>
    let P := pt pIdx
    if P != forbidP then
      match evalBranchPrimes pt forbidP rest with
      | none => none
      | some (ps, prodRest) => some (P :: ps, (P - 1) * prodRest)
    else
      none

mutual

/-- Pure-`Bool` checker for a recursive `K10CertTree` against abstract state `st` and cutoff
`target` (`tenPow60`). -/
def checkK10Tree (pt : Nat → Nat) (target : Nat) (st : K10State) : K10CertTree → Bool
  | .closed forced usedIdxs =>
    match applyForcedSteps pt st forced with
    | none => false
    | some st' =>
      match evalClosedLeaf pt st' usedIdxs with
      | none => false
      | some (ps, phiVal) => isInc ps && Nat.ble target phiVal
  | .power forced pIdx exBr succBr =>
    match applyForcedSteps pt st forced with
    | none => false
    | some st' =>
      let p := pt pIdx
      if (p != 2) && (p != 5) then
        match lookupState st' pIdx with
        | some (k, false) =>
          checkK10Tree pt target ((pIdx, k, true) :: st') exBr &&
          checkK10Tree pt target ((pIdx, k + 1, false) :: st') succBr
        | _ => false
      else
        false
  | .lemmaC forced dIdxs ePairs t isFive branches =>
    match applyForcedSteps pt st forced with
    | none => false
    | some st' =>
      match evalLemmaRHS pt st' dIdxs ePairs t isFive with
      | none => false
      | some rhs =>
        let fullP := if isFive then 5 else 2
        let otherP := if isFive then 2 else 5
        match evalBranchPrimes pt fullP branches with
        | none => false
        | some (ps, prodVal) =>
          isInc ps &&
          (prodVal * otherP ^ t == rhs) &&
          checkK10Branches pt target st' branches

/-- Helper checking every `(pIdx, child)` branch of a `lemmaC` node. -/
def checkK10Branches (pt : Nat → Nat) (target : Nat) (st : K10State) :
    List (Nat × K10CertTree) → Bool
  | [] => true
  | (pIdx, child) :: rest =>
    checkK10Tree pt target ((pIdx, 1, false) :: st) child &&
    checkK10Branches pt target st rest

end

/-! ## Part 3: Cover Kinds (`Point`, `HRay`, `VRay`) & Fast `O(8243)` Coverage Checker -/

/-- Coverage specification of one verified tree:
- `point a b`: covers exact `(a, b)` (initial state `[(idx2, a, true), (idx5, b, true)]`)
- `hRay a₀ b`: covers all `(a, b)` with `a ≥ a₀` (`[(idx2, a₀, false), (idx5, b, true)]`)
- `vRay a b₀`: covers all `(a, b)` with `b ≥ b₀` (`[(idx2, a, true), (idx5, b₀, false)]`) -/
inductive K10CoverKind where
  | point (a b : Nat)
  | hRay (a₀ b : Nat)
  | vRay (a b₀ : Nat)
  deriving Repr, DecidableEq

/-- Initial abstract state for a `K10CoverKind` (using prime indices `idx2 = 0`, `idx5 = 2`). -/
def initStateOfKind : K10CoverKind → K10State
  | .point a b => [(0, a, true), (2, b, true)]
  | .hRay a₀ b => [(0, a₀, false), (2, b, true)]
  | .vRay a b₀ => [(0, a, true), (2, b₀, false)]

/-- Check one `(kind, tree)` entry against `pt` and `target`. -/
def checkCoverEntry (pt : Nat → Nat) (target : Nat) (entry : K10CoverKind × K10CertTree) : Bool :=
  checkK10Tree pt target (initStateOfKind entry.1) entry.2

/-- Check a batch of `(kind, tree)` entries (used by each sharded `K10ForestCert*.lean`). -/
def checkCoverBatch (pt : Nat → Nat) (target : Nat) : List (K10CoverKind × K10CertTree) → Bool
  | [] => true
  | e :: es => checkCoverEntry pt target e && checkCoverBatch pt target es

/-- Static pre-indexed coverage map pointing every covered ray or point directly to its
`(shardIdx, entryIdx)` witness in the balanced shard tree:
- `hMin`: keyed by `b`; stores `(a₀, shardIdx, entryIdx)` with default `(1000, 0, 0)`
- `vMin`: keyed by `a`; stores `(b₀, shardIdx, entryIdx)` with default `(1000, 0, 0)`
- `pts`: 2-level radix tree keyed by `b` then `a`; stores `(shardIdx + 1, entryIdx)`
  with default `(0, 0)` (`0` means empty; `s + 1` points to shard `s`, entry `entryIdx`). -/
structure CoverMap where
  hMin : BinTree (Nat × Nat × Nat)
  vMin : BinTree (Nat × Nat × Nat)
  pts  : BinTree (BinTree (Nat × Nat))

/-- Fast O(log N) coverage test for `(a, b)` against a static `CoverMap` (max depth 15). -/
def CoverMap.covers (cm : CoverMap) (a b : Nat) : Bool :=
  Nat.ble (cm.hMin.getD (1000, 0, 0) b).1 a ||
  Nat.ble (cm.vMin.getD (1000, 0, 0) a).1 b ||
  Nat.ble 1 ((cm.pts.getD .empty b).getD (0, 0) a).1

/-- Check that `(shIdx, entIdx)` inside `shardTree` carries the exact cover kind `expected`. -/
def checkWitnessKind (shardTree : BinTree (List (K10CoverKind × K10CertTree)))
    (shIdx entIdx : Nat) (expected : K10CoverKind) : Bool :=
  match listGet4? (shardTree.getD [] shIdx) entIdx with
  | some (k, _) => k == expected
  | none => false

/-- Verify every non-default horizontal-ray entry in `hMin` points to a real `.hRay a₀ b`
in `shardTree`. -/
def checkCoverMapHMin (shardTree : BinTree (List (K10CoverKind × K10CertTree)))
    (hMin : BinTree (Nat × Nat × Nat)) : Bool :=
  hMin.allWithKey fun b (a₀, shIdx, entIdx) =>
    if Nat.ble 1000 a₀ then true
    else checkWitnessKind shardTree shIdx entIdx (.hRay a₀ b)

/-- Verify every non-default vertical-ray entry in `vMin` points to a real `.vRay a b₀`
in `shardTree`. -/
def checkCoverMapVMin (shardTree : BinTree (List (K10CoverKind × K10CertTree)))
    (vMin : BinTree (Nat × Nat × Nat)) : Bool :=
  vMin.allWithKey fun a (b₀, shIdx, entIdx) =>
    if Nat.ble 1000 b₀ then true
    else checkWitnessKind shardTree shIdx entIdx (.vRay a b₀)

/-- Verify every non-zero point entry in `pts` points to a real `.point a b` in `shardTree`. -/
def checkCoverMapPts (shardTree : BinTree (List (K10CoverKind × K10CertTree)))
    (pts : BinTree (BinTree (Nat × Nat))) : Bool :=
  pts.allWithKey fun b rowTree =>
    rowTree.allWithKey fun a (shIdx1, entIdx) =>
      match shIdx1 with
      | 0 => true
      | shIdx + 1 => checkWitnessKind shardTree shIdx entIdx (.point a b)

/-- Exact literal table of `2 ^ (2 ^ d)` for `d ≤ 7` (avoids `Nat.pow` inside divide-and-conquer). -/
def twoPowPow2 : Nat → Nat
  | 0 => 2
  | 1 => 4
  | 2 => 16
  | 3 => 256
  | 4 => 65536
  | 5 => 4294967296
  | 6 => 18446744073709551616
  | 7 => 340282366920938463463374607431768211456
  | d + 1 =>
    let x := twoPowPow2 d
    x * x

/-- Exact literal table of `5 ^ (2 ^ d)` for `d ≤ 6`. -/
def fivePowPow2 : Nat → Nat
  | 0 => 5
  | 1 => 25
  | 2 => 625
  | 3 => 390625
  | 4 => 152587890625
  | 5 => 23283064365386962890625
  | 6 => 542101086242752217003726400434970855712890625
  | d + 1 =>
    let x := fivePowPow2 d
    x * x

/-- Divide-and-conquer sweep of `a ∈ [a0, a0 + 2 ^ d)` for fixed row `b`
(recursion depth `d ≤ 8`, prunes any subinterval with `target ≤ val`). -/
def checkRowPow2 (cm : CoverMap) (target b : Nat) : Nat → Nat → Nat → Bool
  | 0, a, val =>
    if Nat.ble target val then true else cm.covers a b
  | d + 1, a, val =>
    if Nat.ble target val then true
    else
      checkRowPow2 cm target b d a val &&
      checkRowPow2 cm target b d (a + 2 ^ d) (val * twoPowPow2 d)

/-- Divide-and-conquer sweep of rows `b ∈ [b0, b0 + 2 ^ d)` (recursion depth `d ≤ 7`,
total combined depth ≤ `7 + 8 + 15 = 30 << 512`). -/
def checkAllRowsPow2 (cm : CoverMap) (target : Nat) : Nat → Nat → Nat → Bool
  | 0, b, rowVal =>
    if Nat.ble target rowVal then true else checkRowPow2 cm target b 8 2 rowVal
  | d + 1, b, rowVal =>
    if Nat.ble target rowVal then true
    else
      checkAllRowsPow2 cm target d b rowVal &&
      checkAllRowsPow2 cm target d (b + 2 ^ d) (rowVal * fivePowPow2 d)

end CarmichaelTotient.K10Forest

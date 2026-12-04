/-
Copyright (c) 2026 Brane contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brane contributors
-/
import Brane.Tabletop.Resolution

/-!
# Dice pools

Dice pools are not a single randomizer. This module covers the two common
families from `docs/tabletop-bayes/randomizer-systems.md` §3.3:

* **count successes** — each die contributes `-1` (botch), `0`, `1`, or `2`
  (double success), and the pool total is the sum of those contributions;
* **highest of a pool** — the pool's event is its maximum face.

`PoolRule` keeps the die, threshold, botch face, and double-success face
explicit. `poolPmf` convolves the exact per-die distribution, so the result is
the full net-success distribution rather than a binomial approximation. The
binomial pmf is still provided for the model-comparison exercise in Arc B.

Namespace: `Brane.Tabletop`.
-/

namespace Brane.Tabletop

/-- The rules for one die in a count-successes pool.

A face equal to `botchAt` contributes `-1`; a face at least `successAt`
contributes `1`, or `2` if it equals `doubleAt`; every other face contributes
`0`. Set `botchAt` or `doubleAt` to `faces + 1` to disable that feature. -/
structure PoolRule where
  faces : Nat := 10
  successAt : Nat := 8
  botchAt : Nat := 1
  doubleAt : Nat := 10
  deriving Repr, BEq

/-- Net successes contributed by one face. -/
def PoolRule.dieOutcome (r : PoolRule) (face : Nat) : Int :=
  if r.faces = 0 then 0
  else if face = r.botchAt then -1
  else if r.successAt ≤ face then
    if face = r.doubleAt then 2 else 1
  else 0

/-- The per-face net-success pmf, before merging equal outcomes. -/
def poolDieFaces (r : PoolRule) : List (Int × Float) :=
  let p := 1.0 / Float.ofNat r.faces
  (List.range r.faces).map (fun i => (r.dieOutcome (i + 1), p))

/-- Merge duplicate outcomes in a finite pmf represented as an association
list. -/
def mergePmf (xs : List (Int × Float)) : List (Int × Float) :=
  xs.foldl (fun acc kv =>
    let (k, v) := kv
    if acc.any (fun old => old.1 == k) then
      acc.map (fun old => if old.1 == k then (k, old.2 + v) else old)
    else acc ++ [(k, v)]) []

/-- The per-die net-success pmf. -/
def poolDiePmf (r : PoolRule) : List (Int × Float) :=
  mergePmf (poolDieFaces r)

/-- Convolution of two finite pmfs represented as association lists. -/
def convolveIntPmf (p q : List (Int × Float)) : List (Int × Float) :=
  mergePmf (p.flatMap (fun kv =>
    let (k, v) := kv
    q.map (fun kw =>
      let (l, w) := kw
      (k + l, v * w))))

/-- Exact net-success pmf for `n` dice under `rule`. -/
def poolPmf (rule : PoolRule) (n : Nat) : List (Int × Float) :=
  (List.range n).foldl (fun acc _ => convolveIntPmf acc (poolDiePmf rule))
    [(0, 1.0)]

/-- Probability that an `n`-die pool nets exactly `k` successes. -/
def poolProbability (rule : PoolRule) (n : Nat) (k : Int) : Float :=
  (poolPmf rule n).foldl (fun acc kv =>
    if kv.1 = k then acc + kv.2 else acc) 0.0

/-- Probability that an `n`-die pool nets at least `required` successes. -/
def poolAtLeast (rule : PoolRule) (n : Nat) (required : Int) : Float :=
  (poolPmf rule n).foldl (fun acc kv =>
    if required ≤ kv.1 then acc + kv.2 else acc) 0.0

/-- Probability that an `n`-die pool nets at most `limit` successes. -/
def poolAtMost (rule : PoolRule) (n : Nat) (limit : Int) : Float :=
  (poolPmf rule n).foldl (fun acc kv =>
    if kv.1 ≤ limit then acc + kv.2 else acc) 0.0

/-- The per-die success probability used by the binomial approximation. -/
def PoolRule.successProb (r : PoolRule) : Float :=
  if r.faces = 0 then 0.0
  else
    let n := (List.range r.faces).foldl (fun acc i =>
      if r.successAt ≤ i + 1 then acc + 1 else acc) 0
    Float.ofNat n / Float.ofNat r.faces

/-- The binomial approximation to a count-successes pool. -/
def binomialPoolPmf (n : Nat) (p : Float) : Array Float :=
  Array.ofFn (fun k : Fin (n + 1) => binomialPmf n p k.val)

/-- The binomial tail approximation to `P(pool ≥ required)`. -/
def binomialPoolAtLeast (n : Nat) (p : Float) (required : Nat) : Float :=
  binomialAtLeast n p required

/-- Net successes in an observed pool. -/
def countSuccesses (rule : PoolRule) (rolls : Array Nat) : Int :=
  rolls.foldl (fun acc face => acc + rule.dieOutcome face) 0

/-- The highest face in an observed pool. -/
def highestOfPool (rolls : Array Nat) : Nat :=
  highestRoll rolls

/-- Exact pmf of the highest face in an `n`-die pool. -/
def highestPoolPmf (n faces : Nat) : Array Float :=
  maxPmf n faces

/-- Exact tail probability for the highest face in an `n`-die pool. -/
def highestPoolAtLeast (n faces required : Nat) : Float :=
  highestAtLeastProb n faces required

/-- Expected highest face in an `n`-die pool. -/
def expectedHighest (n faces : Nat) : Float :=
  if faces = 0 then 0.0
  else (List.range faces).foldl (fun acc i =>
    acc + highestAtLeastProb n faces (i + 1)) 0.0

/-- Total-variation distance between the exact pool pmf and the binomial
approximation, restricted to the range `[-n, 2n]`. -/
def poolBinomialTV (rule : PoolRule) (n : Nat) : Float :=
  let exact := poolPmf rule n
  let p := rule.successProb
  let bin := binomialPoolPmf n p
  0.5 * ((List.range (3 * n + 1)).foldl (fun acc i =>
    let k : Int := Int.ofNat i - Int.ofNat n
    let e := exact.foldl (fun a kv => if kv.1 = k then a + kv.2 else a) 0.0
    let b := if k < 0 then 0.0 else pmfAt bin (Int.toNat k)
    acc + Float.abs (e - b)) 0.0)

end Brane.Tabletop

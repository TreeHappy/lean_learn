/-
Copyright (c) 2026 Brane contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brane contributors
-/
import Std

/-!
# Dice

The sampling half of the tabletop randomizer map
(`docs/tabletop-bayes/randomizer-systems.md` §3.1–§3.4 and §8).

A die is represented by its number of faces. `rollDie 20` returns a label in
`{1, …, 20}`; `rollND n faces` returns `n` such labels while threading the
seeded generator. The same module also contains the exact finite distributions
used by the resolution rules:

* `diePmf` / `sumPmf` — one die and sums of dice;
* `maxPmf` / `minPmf` — advantage, disadvantage, and highest-of-pool;
* `offsetPmf` / `mixPmf` — bonuses and critical branches;
* `explodeDie` — exploding dice with a finite fuel bound.

Everything is executable `Float` code so the modules can be used directly by
the `Model` / `metropolis` stack without a second inference layer.

Namespace: `Brane.Tabletop`.
-/

namespace Brane.Tabletop

/-- A die is described by the number of faces on it. -/
abbrev Die := Nat

/-- Roll one die with faces labelled `1, …, faces`.

The zero-face case is a defensive value, not a real die: it returns `0` and
leaves the generator untouched. -/
def rollDie (faces : Nat) (gen : StdGen) : Nat × StdGen :=
  if faces = 0 then (0, gen) else randNat gen 1 faces

/-- Roll `n` dice, threading the generator. -/
def rollND : Nat → Nat → StdGen → Array Nat × StdGen
  | 0, _, gen => (#[], gen)
  | n + 1, faces, gen =>
      let (r, gen) := rollDie faces gen
      let (rs, gen) := rollND n faces gen
      (rs.push r, gen)

/-- Roll `n` dice with a convenient argument order. -/
def rollDice (n faces : Nat) (gen : StdGen) : Array Nat × StdGen :=
  rollND n faces gen

/-- Sum an array of die faces. -/
def sumRolls (rolls : Array Nat) : Nat :=
  rolls.foldl (fun acc r => acc + r) 0

/-- The highest face in a nonempty pool (`0` for an empty pool). -/
def highestRoll (rolls : Array Nat) : Nat :=
  rolls.foldl max 0

/-- The lowest face in a nonempty pool (`0` for an empty pool). -/
def lowestRoll (rolls : Array Nat) : Nat :=
  if rolls.isEmpty then 0
  else rolls.foldl min rolls[0]!

/-- Roll two dice and keep the higher: advantage on a d20. -/
def rollAdvantage (faces : Nat) (gen : StdGen) : Nat × StdGen :=
  let (a, gen) := rollDie faces gen
  let (b, gen) := rollDie faces gen
  (max a b, gen)

/-- Roll two dice and keep the lower: disadvantage on a d20. -/
def rollDisadvantage (faces : Nat) (gen : StdGen) : Nat × StdGen :=
  let (a, gen) := rollDie faces gen
  let (b, gen) := rollDie faces gen
  (min a b, gen)

/-- Keep the highest `k` faces of a pool (in descending order). -/
def keepHighest (k : Nat) (rolls : Array Nat) : Array Nat :=
  (rolls.qsort (fun a b => a > b)).take k

/-- Sum the highest `k` faces of a pool: roll-and-keep. -/
def sumKeepHighest (k : Nat) (rolls : Array Nat) : Nat :=
  sumRolls (keepHighest k rolls)

/-- Roll a pool and sum its highest `k` dice. -/
def rollKeepHighest (n k faces : Nat) (gen : StdGen) : Nat × StdGen :=
  let (rolls, gen) := rollND n faces gen
  (sumKeepHighest k rolls, gen)

/-- A finite floating-point power. Core Lean has no `HPow Float Nat`. -/
def powNat (x : Float) : Nat → Float
  | 0 => 1.0
  | n + 1 => x * powNat x n

/-- Binomial coefficient, computed by the multiplicative recurrence.

`chooseNat n k` is exact: every intermediate division is divisible because the
running value is `n.choose i` and the next step forms `n.choose (i+1)`. -/
def chooseNat (n k : Nat) : Nat :=
  let k := Nat.min k (n - k)
  (List.range k).foldl (fun r i => r * (n - i) / (i + 1)) 1

/-- The same coefficient as a `Float`, for probability calculations. -/
def chooseFloat (n k : Nat) : Float :=
  Float.ofNat (chooseNat n k)

/-- Read a finite pmf, treating out-of-range indices as zero mass. -/
def pmfAt (p : Array Float) (k : Nat) : Float :=
  if k < p.size then p[k]! else 0.0

/-- The pmf of one `faces`-sided die, indexed by the face value.

Index `0` is a sentinel with probability zero; index `k` for `1 ≤ k ≤ faces`
is `1 / faces`. -/
def diePmf (faces : Nat) : Array Float :=
  if faces = 0 then #[]
  else Array.ofFn (fun i : Fin (faces + 1) =>
    if i.val = 0 then 0.0 else 1.0 / Float.ofNat faces)

/-- Convolution of two finite pmfs indexed by their (nonnegative) values. -/
def convolve (p q : Array Float) : Array Float :=
  if p.isEmpty || q.isEmpty then #[]
  else
    Array.ofFn (fun k : Fin (p.size + q.size - 1) =>
      (List.range p.size).foldl (fun acc i =>
        if i ≤ k.val then
          let j := k.val - i
          if j < q.size then acc + p[i]! * q[j]! else acc
        else acc) 0.0)

/-- Exact pmf of the sum of `n` `faces`-sided dice, indexed by the total. -/
def sumPmf (n faces : Nat) : Array Float :=
  if faces = 0 then #[]
  else (List.range n).foldl (fun acc _ => convolve acc (diePmf faces)) #[1.0]

/-- Exact pmf of the maximum of `n` `faces`-sided dice.

Uses the order-statistic identity
`P(max = x) = (x/N)^n - ((x-1)/N)^n`. -/
def maxPmf (n faces : Nat) : Array Float :=
  if faces = 0 then #[]
  else Array.ofFn (fun i : Fin (faces + 1) =>
    if i.val = 0 then 0.0
    else
      powNat (Float.ofNat i.val / Float.ofNat faces) n -
      powNat (Float.ofNat (i.val - 1) / Float.ofNat faces) n)

/-- Exact pmf of the minimum of `n` `faces`-sided dice.

Uses `P(min = x) = P(min ≥ x) - P(min ≥ x+1)`. -/
def minPmf (n faces : Nat) : Array Float :=
  if faces = 0 then #[]
  else Array.ofFn (fun i : Fin (faces + 1) =>
    if i.val = 0 then 0.0
    else
      powNat (Float.ofNat (faces - i.val + 1) / Float.ofNat faces) n -
      powNat (Float.ofNat (faces - i.val) / Float.ofNat faces) n)

/-- Advantage on a d20 (or any die): the maximum of two rolls. -/
def advantagePmf (faces : Nat) : Array Float := maxPmf 2 faces

/-- Disadvantage: the minimum of two rolls. -/
def disadvantagePmf (faces : Nat) : Array Float := minPmf 2 faces

/-- `P(max of n dfaces ≥ k) = 1 - ((k-1)/faces)^n`. -/
def highestAtLeastProb (n faces k : Nat) : Float :=
  if faces = 0 then 0.0
  else if k = 0 then 1.0
  else if faces < k then 0.0
  else 1.0 - powNat (Float.ofNat (k - 1) / Float.ofNat faces) n

/-- `P(max of n dfaces = k)`. -/
def highestEqProb (n faces k : Nat) : Float :=
  if faces = 0 || k = 0 || faces < k then 0.0
  else
    powNat (Float.ofNat k / Float.ofNat faces) n -
    powNat (Float.ofNat (k - 1) / Float.ofNat faces) n

/-- Shift a pmf to the right by `offset` (a flat damage bonus). -/
def offsetPmf (offset : Nat) (p : Array Float) : Array Float :=
  Array.ofFn (fun i : Fin (p.size + offset) =>
    if i.val < offset then 0.0 else p[i.val - offset]!)

/-- A two-component mixture of pmfs, indexed by value.

`mixPmf q p r` puts weight `q` on `p` and `1 - q` on `r`. -/
def mixPmf (q : Float) (p r : Array Float) : Array Float :=
  Array.ofFn (fun i : Fin (Nat.max p.size r.size) =>
    q * pmfAt p i.val + (1.0 - q) * pmfAt r i.val)

/-- Expected value of a pmf indexed by nonnegative integers. -/
def pmfMean (p : Array Float) : Float :=
  (List.range p.size).foldl (fun acc i =>
    acc + Float.ofNat i * p[i]!) 0.0

/-- One exploding die.

A maximum face adds another roll and continues; a non-maximum face stops. The
`fuel` parameter keeps the recursive tail finite in executable code; the default
is far beyond the point where the remaining mass matters for ordinary dice. -/
def explodeDie (faces : Nat) (gen : StdGen) (fuel : Nat := 100) :
    Nat × Nat × StdGen :=
  if faces = 0 then (0, 0, gen)
  else
    let rec loop (fuel total explosions : Nat) (g : StdGen) :
        Nat × Nat × StdGen :=
      match fuel with
      | 0 => (total, explosions, g)
      | fuel + 1 =>
          let (r, g) := rollDie faces g
          if r = faces then loop fuel (total + r) (explosions + 1) g
          else (total + r, explosions, g)
    loop fuel 0 0 gen

/-- Roll `n` exploding dice and return their totals. -/
def explodeND (n faces : Nat) (gen : StdGen) (fuel : Nat := 100) :
    Array Nat × StdGen :=
  let rec loop (n : Nat) (acc : Array Nat) (g : StdGen) : Array Nat × StdGen :=
    match n with
    | 0 => (acc, g)
    | n + 1 =>
        let (total, _, g) := explodeDie faces g fuel
        loop n (acc.push total) g
  loop n #[] gen

end Brane.Tabletop

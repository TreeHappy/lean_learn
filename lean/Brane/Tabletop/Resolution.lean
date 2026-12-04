/-
Copyright (c) 2026 Brane contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brane contributors
-/
import Brane.Tabletop.Dice

/-!
# Resolution grammars

A randomizer produces a sample; a resolution rule maps that sample to an event.
This module implements the dice-oriented grammars from
`docs/tabletop-bayes/randomizer-systems.md` §4:

* threshold (`roll + modifier ≥ target`);
* roll-under (`roll ≤ skill`);
* margin (`total - target`);
* bands (`10+ / 7–9 / 6−` and the general interval form);
* count (`successes ≥ required`);
* highest (`max pool ≥ required`);
* opposed (`attacker total > defender total`).

The file also provides the exact probabilities for a d20 threshold, a 2d6
band, a binomial count, an order statistic, and an opposed d20 contest. The
definitions are deterministic maps on values, so simulators in
`Brane.Tabletop.Duel` and `Brane.Tabletop.DicePool` share exactly the rules
proved here.

Namespace: `Brane.Tabletop`.
-/

namespace Brane.Tabletop

/-- Clamp a real number to the probability interval `[0,1]`. -/
def clip01 (x : Float) : Float := max 0.0 (min 1.0 x)

/-! ## Value-level rules -/

/-- Roll-high threshold: `roll + modifier ≥ target`. -/
def beatsThreshold (roll : Nat) (modifier : Int) (target : Int) : Bool :=
  target ≤ Int.ofNat roll + modifier

/-- Roll-under: `roll ≤ skill`. -/
def rollUnder (roll skill : Nat) : Bool := roll ≤ skill

/-- Margin of success: `roll + modifier - target`. Negative means failure. -/
def margin (roll : Nat) (modifier : Int) (target : Int) : Int :=
  Int.ofNat roll + modifier - target

/-- Opposed check: ties go to the defender. -/
def opposedWin (attacker defender : Int) : Bool := defender < attacker

/-- The three ordered 2d6 bands used by the narrative-fantasy example. -/
inductive Band where
  | miss
  | mixed
  | strong
  deriving Repr, BEq, DecidableEq

/-- Map a 2d6 total through the standard `10+ / 7–9 / 6−` bands. -/
def bandOfTotal (total : Nat) : Band :=
  if 10 ≤ total then .strong
  else if 7 ≤ total then .mixed
  else .miss

/-- General ordered bands: `total ≥ strongAt` is strong, `total ≥ mixedAt` is
mixed, and anything below is a miss. -/
def bandOf (strongAt mixedAt total : Nat) : Band :=
  if strongAt ≤ total then .strong
  else if mixedAt ≤ total then .mixed
  else .miss

/-- Count grammar: `successes ≥ required`. -/
def countAtLeast (successes required : Nat) : Bool := required ≤ successes

/-- Highest grammar: `max(pool) ≥ required`. -/
def highestAtLeast (highest required : Nat) : Bool := required ≤ highest

/-! ## Exact probabilities -/

/-- `P(hit)` for `d20 + modifier ≥ target`, clipped to `[0,1]`. -/
def d20ThresholdProb (target modifier : Int) : Float :=
  clip01 ((21.0 - (Float.ofInt target - Float.ofInt modifier)) / 20.0)

/-- The same threshold formula with a target total `.target - modifier`. -/
def d20ThresholdProbOfTotal (neededTotal : Int) : Float :=
  clip01 ((21.0 - Float.ofInt neededTotal) / 20.0)

/-- `P(roll ≤ skill)` on a `faces`-sided die. -/
def rollUnderProb (skill faces : Nat) : Float :=
  if faces = 0 then 0.0
  else clip01 (Float.ofNat skill / Float.ofNat faces)

/-- `P(margin ≥ m)` for a d20 threshold check. -/
def d20MarginAtLeastProb (target modifier : Int) (m : Int) : Float :=
  d20ThresholdProb (target + m) modifier

/-- Probability of a hit for an arbitrary die pmf indexed by face value. -/
def pmfHitProb (pmf : Array Float) (target : Nat) (modifier : Int) : Float :=
  (List.range pmf.size).foldl (fun acc roll =>
    if beatsThreshold roll modifier (Int.ofNat target) then acc + pmf[roll]!
    else acc) 0.0

/-- Advantage: keep the higher of two d20s. -/
def advantageHitProb (target : Nat) (modifier : Int) : Float :=
  pmfHitProb (advantagePmf 20) target modifier

/-- Disadvantage: keep the lower of two d20s. -/
def disadvantageHitProb (target : Nat) (modifier : Int) : Float :=
  pmfHitProb (disadvantagePmf 20) target modifier

/-- Exact probability of a band on `n dfaces + modifier`.

The implementation shifts the total by the modifier without allocating a
shifted pmf: each sum index is tested against the band after adding the
modifier. -/
def bandProb (n faces : Nat) (modifier : Int)
    (strongAt mixedAt : Nat) (b : Band) : Float :=
  let p := sumPmf n faces
  (List.range p.size).foldl (fun acc total =>
    let shifted := Int.ofNat total + modifier
    let b' := if shifted < 0 then Band.miss
      else bandOf strongAt mixedAt (Int.toNat shifted)
    if b' = b then acc + p[total]! else acc) 0.0

/-- Standard `2d6` band probabilities (strong `10+`, mixed `7–9`, miss `6−`). -/
def twoD6BandProb (b : Band) : Float :=
  bandProb 2 6 0 10 7 b

/-- The pmf of a binomial count, `P(K = k) = C(n,k) p^k (1-p)^(n-k)`. -/
def binomialPmf (n : Nat) (p : Float) (k : Nat) : Float :=
  chooseFloat n k * powNat p k * powNat (1.0 - p) (n - k)

/-- Binomial tail `P(K ≥ required)`. -/
def binomialAtLeast (n : Nat) (p : Float) (required : Nat) : Float :=
  (List.range (n + 1)).foldl (fun acc k =>
    if required ≤ k then acc + binomialPmf n p k else acc) 0.0

/-- `P(highest of n dfaces ≥ required)`, re-exported from `Dice`. -/
def poolHighestAtLeast (n faces required : Nat) : Float :=
  highestAtLeastProb n faces required

/-- Probability that `A + modA` beats `B + modB`, with ties going to `B`. -/
def opposedWinProb (facesA facesB : Nat) (modA modB : Int) : Float :=
  if facesA = 0 || facesB = 0 then 0.0
  else
    let wins := (List.range facesA).foldl (fun acc i =>
      let a := Int.ofNat (i + 1) + modA
      let row := (List.range facesB).foldl (fun c j =>
        let b := Int.ofNat (j + 1) + modB
        if opposedWin a b then c + 1 else c) 0
      acc + row) 0
    Float.ofNat wins / Float.ofNat (facesA * facesB)

/-- Symmetric opposed d20 contest: ties go to the defender. -/
def opposedD20WinProb (modA modB : Int) : Float :=
  opposedWinProb 20 20 modA modB

end Brane.Tabletop

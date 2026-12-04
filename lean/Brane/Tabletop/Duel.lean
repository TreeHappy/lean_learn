/-
Copyright (c) 2026 Brane contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brane contributors
-/
import Brane.Tabletop.Resolution
import Brane.MetropolisSolver

/-!
# The duel

The first composed example in
`docs/tabletop-bayes/project-canvas.md` §2 and §6:

```text
attack:  d20 + attackBonus ≥ target          (Bernoulli event)
damage:  damageBonus + normal damage dice    (sum of dice)
crit:    a special attack face adds dice     (mixture)
stop:    first round whose cumulative damage reaches HP (stopping time)
```

`simulateDuel` produces a complete round log. The exact helpers describe the
same process without simulation: hit probability, critical probability, the
normal/critical damage mixture, and damage per hit.

`hitRateModel` is the first inference hook. Given a log or a pair of hit/miss
counts it returns the unnormalized log posterior for a Beta–Bernoulli model,
ready for `Brane.MetropolisSolver.metropolis`.

Namespace: `Brane.Tabletop`.
-/

namespace Brane.Tabletop

/-- The rules and starting state of a one-attacker duel. -/
structure DuelConfig where
  /-- Faces on the attack die (normally 20). -/
  attackFaces : Nat := 20
  /-- Target total the attack must reach. -/
  target : Int := 15
  /-- Modifier added to the attack roll. -/
  attackBonus : Int := 5
  /-- Number of normal damage dice. -/
  damageDice : Nat := 2
  /-- Faces on each damage die (normally 6). -/
  damageFaces : Nat := 6
  /-- Flat damage bonus added once per hit. -/
  damageBonus : Nat := 3
  /-- Attack face that triggers a critical. -/
  criticalFace : Nat := 20
  /-- Extra damage dice rolled on a critical. -/
  criticalDice : Nat := 2
  /-- Defender's starting hit points. -/
  hp : Nat := 30
  deriving Repr

/-- One round of a duel, exactly as it appears in a combat log. -/
structure RoundLog where
  round : Nat
  attackRoll : Nat
  total : Int
  hit : Bool
  critical : Bool
  damage : Nat
  hpLeft : Nat
  deriving Repr

/-- The attack total before comparison with the target. -/
def DuelConfig.attackTotal (cfg : DuelConfig) (roll : Nat) : Int :=
  Int.ofNat roll + cfg.attackBonus

/-- Did this attack roll hit? -/
def DuelConfig.isHit (cfg : DuelConfig) (roll : Nat) : Bool :=
  beatsThreshold roll cfg.attackBonus cfg.target

/-- Did this attack roll crit? A crit must also be a hit. -/
def DuelConfig.isCritical (cfg : DuelConfig) (roll : Nat) : Bool :=
  cfg.isHit roll && roll = cfg.criticalFace

/-- Roll the damage for one hit, adding the extra dice on a critical. -/
def DuelConfig.rollDamage (cfg : DuelConfig) (critical : Bool) (gen : StdGen) :
    Nat × StdGen :=
  let (normal, gen) := rollND cfg.damageDice cfg.damageFaces gen
  let base := sumRolls normal + cfg.damageBonus
  if critical then
    let (extra, gen) := rollND cfg.criticalDice cfg.damageFaces gen
    (base + sumRolls extra, gen)
  else
    (base, gen)

/-- Simulate one round. Damage is rolled only on a hit. -/
def DuelConfig.simulateRound (cfg : DuelConfig) (hp round : Nat) (gen : StdGen) :
    RoundLog × Nat × StdGen :=
  let (roll, gen) := rollDie cfg.attackFaces gen
  let hit := cfg.isHit roll
  let critical := cfg.isCritical roll
  let (damage, gen) :=
    if hit then cfg.rollDamage critical gen else (0, gen)
  let hpLeft := hp - damage
  ({ round := round
     attackRoll := roll
     total := cfg.attackTotal roll
     hit := hit
     critical := critical
     damage := damage
     hpLeft := hpLeft }, hpLeft, gen)

/-- Simulate a complete duel.

`fuel` bounds the number of rounds so the executable recursion terminates even
for a pathological configuration (for example, zero damage). The default is
large enough for any ordinary fight. -/
def DuelConfig.simulateDuel (cfg : DuelConfig) (gen : StdGen) (fuel : Nat := 1000) :
    Array RoundLog × Nat × StdGen :=
  let rec loop (fuel hp round : Nat) (acc : Array RoundLog) (g : StdGen) :
      Array RoundLog × Nat × StdGen :=
    match fuel with
    | 0 => (acc, round - 1, g)
    | fuel + 1 =>
        if hp = 0 then (acc, round - 1, g)
        else
          let (log, hp', g) := cfg.simulateRound hp round g
          loop fuel hp' (round + 1) (acc.push log) g
  let (logs, rounds, gen) := loop fuel cfg.hp 1 #[] gen
  (logs, rounds, gen)

/-- Simulate `n` complete duels and return each fight's round count. -/
def DuelConfig.simulateRounds (cfg : DuelConfig) (n : Nat) (gen : StdGen) :
    Array Nat × StdGen :=
  let rec loop (n : Nat) (acc : Array Nat) (g : StdGen) : Array Nat × StdGen :=
    match n with
    | 0 => (acc, g)
    | n + 1 =>
        let (_, rounds, g) := cfg.simulateDuel g
        loop n (acc.push rounds) g
  loop n #[] gen

/-! ## Exact probabilities for the same rules -/

/-- Number of attack faces that hit. -/
def DuelConfig.hitFaceCount (cfg : DuelConfig) : Nat :=
  (List.range cfg.attackFaces).foldl (fun acc i =>
    if cfg.isHit (i + 1) then acc + 1 else acc) 0

/-- Number of attack faces that crit (and hit). -/
def DuelConfig.critFaceCount (cfg : DuelConfig) : Nat :=
  (List.range cfg.attackFaces).foldl (fun acc i =>
    if cfg.isCritical (i + 1) then acc + 1 else acc) 0

/-- Unconditional hit probability for the configured attack die. -/
def DuelConfig.hitProbability (cfg : DuelConfig) : Float :=
  if cfg.attackFaces = 0 then 0.0
  else Float.ofNat cfg.hitFaceCount / Float.ofNat cfg.attackFaces

/-- Unconditional critical probability. -/
def DuelConfig.criticalProbability (cfg : DuelConfig) : Float :=
  if cfg.attackFaces = 0 then 0.0
  else Float.ofNat cfg.critFaceCount / Float.ofNat cfg.attackFaces

/-- `P(critical | hit)` for the configured attack die. -/
def DuelConfig.conditionalCriticalProbability (cfg : DuelConfig) : Float :=
  if cfg.hitFaceCount = 0 then 0.0
  else Float.ofNat cfg.critFaceCount / Float.ofNat cfg.hitFaceCount

/-- Exact normal-damage pmf (`damageDice d damageFaces + damageBonus`). -/
def DuelConfig.normalDamagePmf (cfg : DuelConfig) : Array Float :=
  offsetPmf cfg.damageBonus (sumPmf cfg.damageDice cfg.damageFaces)

/-- Exact critical-damage pmf (normal dice plus the extra critical dice). -/
def DuelConfig.criticalDamagePmf (cfg : DuelConfig) : Array Float :=
  offsetPmf cfg.damageBonus
    (sumPmf (cfg.damageDice + cfg.criticalDice) cfg.damageFaces)

/-- The damage mixture on a hit: normal branch and critical branch. -/
def DuelConfig.damagePmf (cfg : DuelConfig) (critProb : Float) : Array Float :=
  mixPmf critProb cfg.criticalDamagePmf cfg.normalDamagePmf

/-- Expected damage on a hit, using a given conditional critical probability. -/
def DuelConfig.expectedDamagePerHit (cfg : DuelConfig) (critProb : Float) : Float :=
  pmfMean (cfg.damagePmf critProb)

/-- Expected damage per attack, including the chance of a miss. -/
def DuelConfig.expectedDamagePerRound (cfg : DuelConfig) (critProb : Float) : Float :=
  cfg.hitProbability * cfg.expectedDamagePerHit critProb

/-- The deterministic average-damage approximation to the fight length.

This is the shortcut the project compares with the stochastic duel: it ignores
the damage distribution and the stopping time. -/
def DuelConfig.averageDamageRounds (cfg : DuelConfig) : Float :=
  let edpr := cfg.expectedDamagePerRound cfg.conditionalCriticalProbability
  if edpr = 0.0 then 0.0 else Float.ofNat cfg.hp / edpr

/-! ## A first inference hook -/

/-- Log Beta prior on a probability, dropping the normalizing constant. -/
def betaLogPrior (a b p : Float) : Float :=
  if p ≤ 0.0 || 1.0 ≤ p then -1.0e300
  else (a - 1.0) * Float.log p + (b - 1.0) * Float.log (1.0 - p)

/-- Unnormalized log posterior for a Beta–Bernoulli hit model.

`hits` and `misses` are sufficient statistics; the Bernoulli constants are
omitted because the Metropolis acceptance ratio cancels them. -/
def betaBernoulliLogPosterior (hits misses : Nat) (a b p : Float) : Float :=
  betaLogPrior a b p
    + Float.ofNat hits * Float.log p
    + Float.ofNat misses * Float.log (1.0 - p)

/-- A `Model` for the duel's hit probability. `θ[0]` is `p_hit`. -/
def hitRateModel (hits misses : Nat) (a b : Float) : Model :=
  fun θ => betaBernoulliLogPosterior hits misses a b θ[0]!

/-- Number of hits in a combat log. -/
def countHits (logs : Array RoundLog) : Nat :=
  logs.foldl (fun acc round => if round.hit then acc + 1 else acc) 0

/-- Build the Beta–Bernoulli hit model from a full combat log. -/
def hitRateModelFromLog (logs : Array RoundLog) (a b : Float) : Model :=
  hitRateModel (countHits logs) (logs.size - countHits logs) a b

end Brane.Tabletop

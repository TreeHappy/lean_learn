/-
Copyright (c) 2026 Brane contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brane contributors
-/
import Brane.Tabletop.Duel
import Brane.Tabletop.DicePool

/-!
# A small tabletop-dice executable

Prints the worked calculations from
`docs/tabletop-bayes/randomizer-systems.md` §5 and a seeded duel log, then
checks a few exact probabilities against their closed forms. Run from `lean/`:

```console
lake exe tabletop-dice
```
-/

namespace Brane.Tabletop

/-- Fail the executable if two floating-point values disagree beyond `tol`. -/
def expectNear (label : String) (expected actual : Float) (tol : Float := 1e-9) :
    IO Unit :=
  if Float.abs (expected - actual) ≤ tol then
    IO.println s!"  ok  {label}: {actual}"
  else
    throw (IO.userError s!"FAIL {label}: expected {expected}, got {actual}")

def printBand (b : Band) : String :=
  match b with
  | .miss => "miss (6−)"
  | .mixed => "mixed (7–9)"
  | .strong => "strong (10+)"

def main : IO Unit := do
  IO.println "d20 threshold"
  let hit := d20ThresholdProb 15 5
  IO.println s!"  P(d20 + 5 ≥ 15) = {hit}"
  IO.println s!"  P(advantage + 5 ≥ 15) = {advantageHitProb 15 5}"
  IO.println s!"  P(disadvantage + 5 ≥ 15) = {disadvantageHitProb 15 5}"
  IO.println s!"  P(opposed d20, equal modifiers) = {opposedD20WinProb 0 0}"
  expectNear "d20 threshold" 0.55 hit

  IO.println "\n2d6 bands"
  for b in [Band.miss, Band.mixed, Band.strong] do
    IO.println s!"  P({printBand b}) = {twoD6BandProb b}"
  expectNear "2d6 strong" (6.0 / 36.0) (twoD6BandProb .strong)
  expectNear "2d6 mixed" (15.0 / 36.0) (twoD6BandProb .mixed)
  expectNear "2d6 miss" (15.0 / 36.0) (twoD6BandProb .miss)

  IO.println "\ndice pool: 5d10, success at 8+, botch on 1, double on 10"
  let rule : PoolRule := { faces := 10, successAt := 8, botchAt := 1, doubleAt := 10 }
  IO.println s!"  per-die success probability = {rule.successProb}"
  IO.println s!"  exact P(no successes) = {poolProbability rule 5 0}"
  IO.println s!"  exact P(at least 3) = {poolAtLeast rule 5 3}"
  IO.println s!"  binomial P(at least 3) = {binomialPoolAtLeast 5 rule.successProb 3}"
  IO.println s!"  total-variation distance   = {poolBinomialTV rule 5}"
  IO.println s!"  highest d6 in 4d6: E[max] = {expectedHighest 4 6}"
  expectNear "highest of 4d6 at least 5" (1.0 - powNat (4.0 / 6.0) 4)
    (highestPoolAtLeast 4 6 5)

  IO.println "\nduel: d20 + 5 vs 15, 2d6 + 3 damage, crit on 20 adds 2d6, 30 HP"
  let cfg : DuelConfig := {}
  IO.println s!"  exact P(hit) = {cfg.hitProbability}"
  IO.println s!"  P(crit | hit) = {cfg.conditionalCriticalProbability}"
  IO.println s!"  E[damage | hit] = {cfg.expectedDamagePerHit cfg.conditionalCriticalProbability}"
  IO.println s!"  E[damage per round] = {cfg.expectedDamagePerRound cfg.conditionalCriticalProbability}"
  IO.println s!"  average-damage rounds = {cfg.averageDamageRounds}"
  let gen := StdGen.mk 12345 67890
  let (logs, rounds, _) := cfg.simulateDuel gen
  IO.println s!"  seeded fight lasted {rounds} rounds"
  for log in logs do
    IO.println s!"  round {log.round}: d20={log.attackRoll} total={log.total} \
      hit={log.hit} crit={log.critical} damage={log.damage} hp={log.hpLeft}"
  expectNear "seeded duel rounds" 3.0 (Float.ofNat rounds)

  IO.println "\nall dice checks passed"

end Brane.Tabletop

def main : IO Unit := Brane.Tabletop.main

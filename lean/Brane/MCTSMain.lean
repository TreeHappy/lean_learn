/-
Copyright (c) 2026 Brane contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brane contributors
-/
import Brane.MCTS

/-!
# MCTS demo

Runs the executable UCT search on the three examples in `Brane.MCTS`:

* Nim, a deterministic adversarial game;
* push-your-luck with a known d6;
* Bayes-adaptive push-your-luck with a Beta posterior over the bust rate.

From `lean/`:

```console
lake exe mcts-demo
```
-/

namespace Brane.MCTS

/-- Print a root action, its visit count, and its estimated value. -/
def describe {State Action : Type} [Inhabited State] [Inhabited Action]
    [Repr Action] [BEq Action] (t : Tree State Action) : String :=
  match bestAction? t with
  | none => "no action"
  | some a =>
      let stats := rootStats t
      let row := stats.find? (fun row => row.1 == a)
      match row with
      | none => toString (repr a)
      | some (_, visits, mean) =>
          s!"{toString (repr a)} (visits {visits}, mean {mean})"

def main : IO Unit := do
  IO.println "Nim: take 1 or 2, take the last counter to win"
  for pile in [6, 10, 11] do
    let (tree, _) := search ({ pile := pile, turn := 0 } : NimState) 3000 1.4
      (StdGen.mk 12345 67890)
    IO.println s!"  pile {pile}: {describe tree}"

  IO.println "\npush-your-luck: known d6, bust on 1, bank on stop"
  for total in [6, 12, 20] do
    let (tree, _) := search
      ({ total := total, banked := 0, rollsLeft := 6, bust := false,
         stopped := false } : PushState) 5000 1.4 (StdGen.mk 12345 67890)
    IO.println s!"  unbanked {total}: {describe tree}"

  IO.println "\nBayes-adaptive push: Beta(1,1) prior on the bust rate"
  for safes in [0, 4, 8] do
    let s : BayesPushState :=
      { total := 10, banked := 0, rollsLeft := 6, safes := safes, busts := 0,
        priorBust := 1.0, priorSafe := 1.0, bust := false, stopped := false }
    let (tree, _) := search s 5000 1.4 (StdGen.mk 12345 67890)
    IO.println s!"  after {safes} safe rolls: P(bust) = {s.bustProbability}, \
      {describe tree}"

end Brane.MCTS

def main : IO Unit := Brane.MCTS.main

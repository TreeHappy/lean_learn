/-
Copyright (c) 2026 Brane contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brane contributors
-/
import Std

/-!
# Monte Carlo tree search

A small, executable UCT implementation for finite stochastic games, plus two
tabletop examples:

* `Nim` — a deterministic two-player game, used to show adversarial backup;
* `Push` — a push-your-luck dice game, used to show explicit chance nodes.

The search is intentionally the plain MCTS/UCT algorithm from
`docs/mcts-and-bayes.md`:

```text
select  -> expand -> simulate (rollout) -> backpropagate
```

It is **not** AlphaGo. There are no neural networks, no learned priors, and no
self-play training loop here; `docs/mcts-and-bayes.md` explains exactly which
pieces AlphaGo and AlphaZero add.

Namespace: `Brane.MCTS`.
-/

namespace Brane.MCTS

/-- A finite stochastic game.

`utility` is the terminal payoff to player `0`. Decision nodes are labelled
with the player to move (`0` or `1`); a single-player game always uses `0`.
`outcomes` lists `(probability, next state)` pairs for an action, so a die roll
is represented as a chance node with six explicit outcomes rather than as a
hidden side effect. -/
class Game (State : Type) (Action : outParam Type) where
  player : State → Nat
  isTerminal : State → Bool
  utility : State → Float
  actions : State → Array Action
  outcomes : State → Action → Array (Float × State)

/-- A search tree. Decision nodes choose an action by UCT; chance nodes sample
an outcome by its probability. `total` is stored from the perspective of the
node's `owner` player, so backup only needs a sign flip when ownership changes. -/
inductive Tree (State Action : Type) where
  | decision : State → Nat → Nat → Float → Array (Action × Tree State Action) →
      Tree State Action
  | chance : State → Nat → Nat → Float → Array (Float × Tree State Action) →
      Tree State Action
  deriving Inhabited

namespace Tree

variable {State Action : Type}

/-- Number of visits to this node. -/
def visits : Tree State Action → Nat
  | .decision _ _ n _ _ => n
  | .chance _ _ n _ _ => n

/-- Sum of backed-up values at this node. -/
def total : Tree State Action → Float
  | .decision _ _ _ t _ => t
  | .chance _ _ _ t _ => t

/-- The player whose perspective the stored value uses. -/
def owner : Tree State Action → Nat
  | .decision _ p _ _ _ => p
  | .chance _ p _ _ _ => p

/-- Mean backed-up value, or zero before the first visit. -/
def mean (t : Tree State Action) : Float :=
  if t.visits = 0 then 0.0 else t.total / Float.ofNat t.visits

end Tree

/-- A uniform draw on `[0,1]`. -/
def randUnit (gen : StdGen) : Float × StdGen :=
  let (n, gen) := randNat gen 0 1000000
  (Float.ofNat n / 1000000.0, gen)

/-- Pick an index from a list of nonnegative weights. -/
def pickIndex (u : Float) (cum : Float) : List Float → Nat
  | [] => 0
  | w :: ws => if u < cum + w then 0 else 1 + pickIndex u (cum + w) ws

/-- Sample a categorical index from an array of weights. -/
def sampleIndex (weights : Array Float) (gen : StdGen) : Nat × StdGen :=
  let (u, gen) := randUnit gen
  if weights.isEmpty then (0, gen)
  else
    (Nat.min (pickIndex u 0.0 weights.toList) (weights.size - 1), gen)

/-- The terminal payoff from `owner`'s perspective. -/
def signedUtility {State Action : Type} [Game State Action]
    (s : State) (owner : Nat) : Float :=
  if owner = 0 then Game.utility s else -Game.utility s

/-- A fresh decision node. -/
def mkTree {State Action : Type} [Game State Action]
    (s : State) : Tree State Action :=
  .decision s (Game.player s) 0 0 #[]

/-- A chance node whose children are the next decision states. -/
def mkChance {State Action : Type} [Game State Action]
    (s : State) (owner : Nat) (outs : Array (Float × State)) :
    Tree State Action :=
  .chance s owner 0 0
    (outs.map (fun (p, s') => (p, mkTree s')))

/-- Build one chance child per legal action. -/
def expandDecision {State Action : Type} [Game State Action]
    (s : State) (owner : Nat) : Array (Action × Tree State Action) :=
  (Game.actions s).map (fun a => (a, mkChance s owner (Game.outcomes s a)))

/-- Uniform-random rollout from `s`, returning a value from `owner`'s
perspective. `fuel` bounds the recursion for safety in executable code. -/
def rollout {State Action : Type} [Game State Action] [Inhabited State]
    [Inhabited Action] (s : State) (owner : Nat) (gen : StdGen) : Nat → Float × StdGen
  | 0 => (0.0, gen)
  | fuel + 1 =>
      if Game.isTerminal s then
        (signedUtility s owner, gen)
      else
        let acts := Game.actions s
        if acts.isEmpty then
          (signedUtility s owner, gen)
        else
          let (i, gen) := randNat gen 0 (acts.size - 1)
          let a := acts[i]!
          let outs := Game.outcomes s a
          if outs.isEmpty then
            (signedUtility s owner, gen)
          else
            let (j, gen) := sampleIndex (outs.map (fun out => out.1)) gen
            let s' := (outs[j]!).2
            rollout s' owner gen fuel

/-- UCT score for one child, converted to the parent's perspective.

An unvisited child is treated as infinitely promising, so every legal action is
tried once before exploitation begins. -/
def uctScore {State Action : Type} (c : Float) (parentVisits : Nat)
    (parentPlayer : Nat) (child : Tree State Action) : Float :=
  if child.visits = 0 then 1.0e30
  else
    let mean := if child.owner = parentPlayer then child.mean else -child.mean
    let explore := c * Float.sqrt
      (Float.log (Float.ofNat (Nat.max parentVisits 1)) / Float.ofNat child.visits)
    mean + explore

/-- Index of the child with the largest UCT score. -/
def bestChildIndex {State Action : Type} [Inhabited State] [Inhabited Action]
    (c : Float) (parentVisits : Nat)
    (parentPlayer : Nat) (children : Array (Action × Tree State Action)) : Nat :=
  (List.range children.size).foldl (fun best i =>
    let score := uctScore c parentVisits parentPlayer (children[i]!).2
    let bestScore := uctScore c parentVisits parentPlayer (children[best]!).2
    if bestScore < score then i else best) 0

/-- One MCTS simulation: select, expand, roll out, and back up.

The `fuel` parameter bounds the tree descent; ordinary games never approach it. -/
partial def visit {State Action : Type} [Game State Action] [Inhabited State]
    [Inhabited Action] (c : Float) (t : Tree State Action) (gen : StdGen) (fuel : Nat := 1000) :
    Tree State Action × Float × StdGen :=
  match t with
  | .decision s p n total children =>
      if Game.isTerminal s then
        let v := signedUtility s p
        (.decision s p (n + 1) (total + v) children, v, gen)
      else if fuel = 0 then
        (.decision s p n total children, 0.0, gen)
      else if children.isEmpty then
        let children' := expandDecision s p
        let (v, gen) := rollout s p gen 500
        (.decision s p (n + 1) (total + v) children', v, gen)
      else
        let i := bestChildIndex c n p children
        let (a, child) := children[i]!
        let (child', vChild, gen) := visit c child gen (fuel - 1)
        let v := if child.owner = p then vChild else -vChild
        (.decision s p (n + 1) (total + v) (children.set! i (a, child')), v, gen)
  | .chance s p n total children =>
      if fuel = 0 || children.isEmpty then
        (.chance s p n total children, 0.0, gen)
      else
        let (i, gen) := sampleIndex (children.map (fun child => child.1)) gen
        let (prob, child) := children[i]!
        let (child', vChild, gen) := visit c child gen (fuel - 1)
        let v := if child.owner = p then vChild else -vChild
        (.chance s p (n + 1) (total + v) (children.set! i (prob, child')), v, gen)

/-- Run `iterations` UCT simulations from `root`. -/
def search {State Action : Type} [Game State Action] [Inhabited State]
    [Inhabited Action] (root : State) (iterations : Nat) (c : Float) (gen : StdGen)
    (fuel : Nat := 1000) : Tree State Action × StdGen :=
  let rec loop (k : Nat) (t : Tree State Action) (g : StdGen) :
      Tree State Action × StdGen :=
    match k with
    | 0 => (t, g)
    | k + 1 =>
        let (t', _, g) := visit c t g fuel
        loop k t' g
  loop iterations (mkTree root) gen

/-- Root action statistics: action, visits, and mean value from the root
player's perspective. -/
def rootStats {State Action : Type}
    (t : Tree State Action) : Array (Action × Nat × Float) :=
  match t with
  | .decision _ _ _ _ children =>
      children.map (fun child => (child.1, child.2.visits, child.2.mean))
  | .chance _ _ _ _ _ => #[]

/-- The most-visited root action, the usual MCTS choice. -/
def bestAction? {State Action : Type} [Inhabited State] [Inhabited Action]
    (t : Tree State Action) : Option Action :=
  match t with
  | .decision _ _ _ _ children =>
      if children.isEmpty then none
      else
        let idx := (List.range children.size).foldl (fun best i =>
          if children[best]!.2.visits < children[i]!.2.visits then i else best) 0
        some children[idx]!.1
  | .chance _ _ _ _ _ => none

/-! ## Example 1: Nim

Take `1` or `2` counters from a pile; taking the last counter wins. The state
records the pile and the player to move. `utility` is the payoff to player `0`.
-/

structure NimState where
  pile : Nat
  turn : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

instance : Game NimState Nat where
  player s := s.turn
  isTerminal s := s.pile = 0
  utility s := if s.turn = 0 then -1.0 else 1.0
  actions s :=
    if s.pile = 0 then #[]
    else (List.range (Nat.min 2 s.pile)).map (fun i => i + 1) |>.toArray
  outcomes s a :=
    #[ (1.0, { s with pile := s.pile - a, turn := 1 - s.turn }) ]

/-! ## Example 2: push-your-luck

Roll a d6 and add the face to an unbanked total. A `1` busts and forfeits the
current total. The player may stop at any time, and the run has a finite
horizon `rollsLeft`. The reward is the banked total at the end.

The roll action has six explicit outcomes, so MCTS sees a genuine chance node
rather than hiding the die inside a simulator.
-/

structure PushState where
  total : Nat
  banked : Nat
  rollsLeft : Nat
  bust : Bool
  stopped : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

inductive PushAction where
  | roll
  | stop
  deriving Repr, BEq, DecidableEq, Inhabited

instance : Game PushState PushAction where
  player _ := 0
  isTerminal s := s.bust || s.stopped || s.rollsLeft = 0
  utility s :=
    if s.bust then Float.ofNat s.banked
    else Float.ofNat (s.banked + s.total)
  actions s :=
    if s.bust || s.stopped || s.rollsLeft = 0 then #[]
    else #[PushAction.roll, PushAction.stop]
  outcomes s a :=
    match a with
    | .stop =>
        #[ (1.0, { s with stopped := true }) ]
    | .roll =>
        if s.rollsLeft = 0 then
          #[ (1.0, { s with stopped := true }) ]
        else
          let p := 1.0 / 6.0
          #[ (p, { s with bust := true, rollsLeft := s.rollsLeft - 1 })
           , (p, { s with total := s.total + 2, rollsLeft := s.rollsLeft - 1 })
           , (p, { s with total := s.total + 3, rollsLeft := s.rollsLeft - 1 })
           , (p, { s with total := s.total + 4, rollsLeft := s.rollsLeft - 1 })
           , (p, { s with total := s.total + 5, rollsLeft := s.rollsLeft - 1 })
           , (p, { s with total := s.total + 6, rollsLeft := s.rollsLeft - 1 })
           ]

/-! ## Example 3: Bayes-adaptive push-your-luck

The plain `Push` game knows that the bust probability is `1/6`. Here the bust
probability is **unknown** and carries a Beta(`priorBust`,`priorSafe`) posterior
in the state. After `s.safes` safe rolls the posterior predictive probability of
a bust is

```text
P(bust | data) = (priorBust + busts) / (priorBust + priorSafe + busts + safes).
```

The chance node uses that predictive probability, so the search plans against
its *current belief* rather than pretending the die is known. A safe face is
still one of `2, …, 6` uniformly, conditional on not busting. -/

structure BayesPushState where
  /-- Unbanked total. -/
  total : Nat
  /-- Already banked total (kept on a bust). -/
  banked : Nat
  /-- Rolls left in the run. -/
  rollsLeft : Nat
  /-- Number of safe rolls observed. -/
  safes : Nat
  /-- Number of busts observed (always `0` in a run that ends on the first bust). -/
  busts : Nat
  /-- Beta prior parameter for the bust probability. -/
  priorBust : Float
  /-- Beta prior parameter for a safe roll. -/
  priorSafe : Float
  /-- The run has busted. -/
  bust : Bool
  /-- The player has stopped. -/
  stopped : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

inductive BayesPushAction where
  | roll
  | stop
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Posterior predictive bust probability: the mean of the Beta posterior. -/
def BayesPushState.bustProbability (s : BayesPushState) : Float :=
  (s.priorBust + Float.ofNat s.busts) /
    (s.priorBust + s.priorSafe + Float.ofNat s.busts + Float.ofNat s.safes)

/-- Apply one safe face: add its value and record the observation. -/
def BayesPushState.safe (s : BayesPushState) (face : Nat) : BayesPushState :=
  { s with total := s.total + face, safes := s.safes + 1, rollsLeft := s.rollsLeft - 1 }

instance : Game BayesPushState BayesPushAction where
  player _ := 0
  isTerminal s := s.bust || s.stopped || s.rollsLeft = 0
  utility s :=
    if s.bust then Float.ofNat s.banked
    else Float.ofNat (s.banked + s.total)
  actions s :=
    if s.bust || s.stopped || s.rollsLeft = 0 then #[]
    else #[BayesPushAction.roll, BayesPushAction.stop]
  outcomes s a :=
    match a with
    | .stop =>
        #[ (1.0, { s with stopped := true }) ]
    | .roll =>
        if s.rollsLeft = 0 then
          #[ (1.0, { s with stopped := true }) ]
        else
          let q := s.bustProbability
          let pSafe := (1.0 - q) / 5.0
          #[ (q, { s with bust := true, rollsLeft := s.rollsLeft - 1 })
           , (pSafe, s.safe 2)
           , (pSafe, s.safe 3)
           , (pSafe, s.safe 4)
           , (pSafe, s.safe 5)
           , (pSafe, s.safe 6)
           ]

end Brane.MCTS

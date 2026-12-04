# Monte Carlo Tree Search, and What AlphaGo Added

This chapter is a guided reading of
[`lean/Brane/MCTS.lean`](../lean/Brane/MCTS.lean). It starts with the problem
MCTS solves, then reads the actual Lean definitions, then explains why UCT
works and where it came from. The last sections compare it with other methods
(including Gibbs sampling) and separate plain MCTS from AlphaGo.

> **The one-sentence version.** MCTS chooses moves by playing many random
> games and concentrating future games on the branches that looked good. UCT
> is the rule that decides which branch to try next. Bayesian inference is a
> different job: it estimates unknown quantities from data. They meet when the
> game contains unknown parameters that we want to learn and then plan with.

If you remember only three things:

1. **MCTS** = build a partial game tree and evaluate it with random playouts.
2. **UCT** = use the bandit rule UCB1 at every decision node to choose which
   child to visit next.
3. **Bayes + MCTS** = use a posterior for the model (or the chance
   probabilities), and use MCTS for the decisions.

A useful reading order:

1. §1–§2: what MCTS is and how the Lean code represents it.
2. §3–§4: why UCT works and how the algorithm developed.
3. §5: alternatives, including Gibbs sampling and Thompson sampling.
4. §6–§9: the tabletop connection, AlphaGo, and the scope note.

---

## 1. The problem MCTS solves

A game tree grows exponentially. For a small game like Nim we can enumerate
every position; for Go we cannot. MCTS is for the case where:

* the game has a **simulator** — from a state and an action we can produce the
  next state, possibly with randomness;
* we cannot afford to enumerate the whole tree;
* we can afford to sample many playouts.

Instead of proving which move is best, MCTS builds a partial tree and spends
most of its samples on the parts that look promising. The four standard phases
are:

```text
select      walk down the existing tree using UCT
expand      add children to a leaf
simulate    play a random rollout to the end
backprop    add the result to every node on the path
```

With more iterations the tree grows and the value estimates improve. This is
called **anytime**: you can stop after any number of iterations and use the
best answer so far.

### 1.1 A tiny Nim example

Nim here means: there is a pile; a player takes 1 or 2 counters; the player who
takes the last counter wins. `NimState` stores the pile and whose turn it is.

From `lake exe mcts-demo`, with a pile of 10 and player 0 to move:

```text
pile 10: 1 (visits 2979, mean 0.965760)
```

The printed action is the **most-visited** root action, not necessarily the one
with the highest sample mean. In this run action 1 received almost all visits
and its estimated win probability for player 0 is about 0.966. Action 2 was
tried only a few times. That is the intended behaviour: a clearly bad branch
should not keep receiving samples.

### 1.2 What a chance node looks like

Suppose the push-your-luck player has an unbanked total of 6, six rolls left,
and nothing banked. The decision node has two actions, but `roll` is not a
single edge: it branches into six equiprobable outcomes.

```text
roll
├── 1/6  bust: the unbanked 6 is lost, bank stays 0
├── 1/6  face 2: total 8, five rolls left
├── 1/6  face 3: total 9, five rolls left
├── 1/6  face 4: total 10, five rolls left
├── 1/6  face 5: total 11, five rolls left
└── 1/6  face 6: total 12, five rolls left
stop
└── 1.0  bank 6
```

Those six outcomes are siblings in one **chance node**. This is exactly what
`Game.outcomes` returns. A rollout samples one edge; UCT decides whether to
revisit the `roll` branch, but it never decides which face appears. Keeping
that distinction visible is the main reason the Lean code has two tree node
kinds instead of hiding the die inside a simulator.

---

## 2. The Lean code, piece by piece

The code is deliberately small. This section quotes the important definitions
and explains what each field means. The file itself is the source of truth.

### 2.1 A game is a state machine with explicit chance

```lean
class Game (State : Type) (Action : outParam Type) where
  player : State → Nat
  isTerminal : State → Bool
  utility : State → Float
  actions : State → Array Action
  outcomes : State → Action → Array (Float × State)
```

* `player s` is the player to move at `s` (`0` or `1`; single-player games
  always use `0`).
* `isTerminal s` says when the game is over.
* `utility s` is the terminal payoff to player `0`.
* `actions s` lists legal actions.
* `outcomes s a` lists `(probability, next state)` pairs for action `a`.

The last field is the important design choice. A die roll is **not hidden
inside a simulator**. It is a list of explicit chance outcomes. A d6 action
becomes six children, each with probability `1/6`. That is why the tabletop
layer and MCTS fit together: both treat randomness as a distribution over next
states.

### 2.2 The search tree

```lean
inductive Tree (State Action : Type) where
  | decision : State → Nat → Nat → Float →
      Array (Action × Tree State Action) → Tree State Action
  | chance : State → Nat → Nat → Float →
      Array (Float × Tree State Action) → Tree State Action
```

Both node kinds store:

* the state,
* the player whose perspective the stored value uses (`owner`),
* the visit count `n`,
* the sum of backed-up values `total`,
* the children.

A decision node chooses an action by UCT. A chance node samples an outcome by
its probability. The helper `Tree.mean` turns the visit count and total into an
average:

```lean
def mean (t : Tree State Action) : Float :=
  if t.visits = 0 then 0.0 else t.total / Float.ofNat t.visits
```

The `owner` field matters in a two-player game. Values are stored from the
owner's point of view. When a value is passed to a parent owned by the other
player, the sign flips. That is the only place adversarial play enters the
backup.

### 2.3 The UCT score

This is the heart of MCTS:

```lean
def uctScore {State Action : Type} (c : Float) (parentVisits : Nat)
    (parentPlayer : Nat) (child : Tree State Action) : Float :=
  if child.visits = 0 then 1.0e30
  else
    let mean := if child.owner = parentPlayer then child.mean else -child.mean
    let explore := c * Float.sqrt
      (Float.log (Float.ofNat (Nat.max parentVisits 1)) / Float.ofNat child.visits)
    mean + explore
```

Read it in three pieces:

1. **Unvisited child:** return a huge number. This forces every action to be
   tried once before exploitation starts.
2. **Exploitation:** `child.mean` is the average payoff seen through this
   child. If the child belongs to the opponent, negate it so the value is from
   the parent's perspective.
3. **Exploration:** `c * sqrt(log N / N_a)` is large when the child has few
   visits and shrinks as `N_a` grows. `N` is the parent visit count.

`Nat.max parentVisits 1` avoids `log 0`. The constant `c` controls how curious
the search is:

* larger `c` → more exploration;
* smaller `c` → more exploitation.

In symbols, the rule is

```math
\text{UCT}(a) = \bar{x}_a + c\sqrt{\frac{\log N}{N_a}}.
```

Here `a` is one legal action at the decision node, and `UCT(a)` is the score
assigned to that action; the search visits the child with the largest score.
The symbols are:

| Symbol | Meaning | In the Lean code |
|---|---|---|
| `a` | a legal action at this decision node (one child, or bandit arm) | an element of `children` |
| `UCT(a)` | the selection score for action `a` | the return value of `uctScore` |
| `x̄_a` | the sample mean payoff observed through action `a`, from the parent player's point of view | `child.mean`, negated when `child.owner ≠ parentPlayer` |
| `N` | the total number of visits to the parent decision node | `parentVisits` |
| `N_a` | the number of visits to the child reached by action `a` | `child.visits` |
| `c` | the exploration constant: a non-negative tuning parameter; larger values explore more | `c` (`mcts-demo` uses `1.4`) |
| `log` | the natural logarithm; changing the base only rescales `c` | `Float.log` |
| `sqrt` | the square root | `Float.sqrt` |

The term `x̄_a` is **exploitation**: it is the payoff estimate for this action.
The term `c√(log N / N_a)` is **exploration**: it grows when the parent has
many visits (`N` large) or the child has few (`N_a` small), and shrinks as the
child is visited more. The two terms are added because UCT chooses the action
with the best optimistic estimate.

If the formula is copied as plain text, the square root can disappear. The
intended expression is `c` times the square root of `log N / N_a`, not `c`
times `log N / N_a`.

This is the Lean score above; the only extra rule in the code is the huge
value for an unvisited child (`N_a = 0`), so every action is tried once. The
formula itself would divide by zero in that case.

#### A worked UCT choice

Let the parent have `N = 100` visits, let `c = 1.4` (the value used by
`mcts-demo`), and suppose two children owned by the same player have these
statistics. Here `log 100 ≈ 4.605`.

| child | visits `N_a` | mean `x̄_a` | exploration `c√(log N / N_a)` | UCT score |
|---|---:|---:|---:|---:|
| A | 80 | 0.60 | 0.336 | 0.936 |
| B | 20 | 0.50 | 0.672 | 1.172 |

Child A has the better mean, but child B gets the next visit because it is much
less certain. That is exploration. If B keeps losing after more visits, its
bonus shrinks; if it starts winning, its mean rises. The bonus is a temporary
loan of attention, not a permanent reward.

`bestChildIndex` simply scans the children and returns the index with the
largest score:

```lean
def bestChildIndex {State Action : Type} [Inhabited State] [Inhabited Action]
    (c : Float) (parentVisits : Nat)
    (parentPlayer : Nat) (children : Array (Action × Tree State Action)) : Nat :=
  (List.range children.size).foldl (fun best i =>
    let score := uctScore c parentVisits parentPlayer (children[i]!).2
    let bestScore := uctScore c parentVisits parentPlayer (children[best]!).2
    if bestScore < score then i else best) 0
```

### 2.4 One visit

`visit` is the whole four-phase loop in one function. The code is long because
it handles both node kinds, but each branch is short.

```lean
partial def visit {State Action : Type} [Game State Action] [Inhabited State]
    [Inhabited Action] (c : Float) (t : Tree State Action) (gen : StdGen)
    (fuel : Nat := 1000) : Tree State Action × Float × StdGen :=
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
```

The branches:

* **Terminal decision node:** the game is over; add the utility and count the
  visit.
* **Out of fuel:** return zero. This is only a safety bound for executable
  recursion; ordinary games never hit it.
* **Fresh decision node:** expand the legal actions, run a random rollout, and
  back up the rollout value.
* **Expanded decision node:** select a child by UCT, recurse, flip the sign if
  the child is owned by the opponent, and update `total`.
* **Chance node:** sample an outcome according to its probability. Do **not**
  apply UCT here. You do not choose which die face comes up; the distribution
  chooses it.

The sign flip is the only subtle part of the backup. If a child is owned by the
same player, the value is already from the parent's perspective. If not, negate
it.

### 2.5 Running the search

```lean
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
```

This is just “run `visit` `iterations` times, threading the random generator.”
The result is the tree and the advanced generator. `rootStats` reports the
visits and mean value for each root action:

```lean
def rootStats {State Action : Type}
    (t : Tree State Action) : Array (Action × Nat × Float) :=
  match t with
  | .decision _ _ _ _ children =>
      children.map (fun child => (child.1, child.2.visits, child.2.mean))
  | .chance _ _ _ _ _ => #[]
```

`bestAction?` returns the most-visited root action:

```lean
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
```

MCTS usually chooses the **most-visited** action rather than the highest sample
mean. The visit count is less noisy: a branch can have a lucky high mean after
only a few rollouts. AlphaGo/AlphaZero also use visit counts (or a temperature
version of them) at the root.

### 2.6 Chance nodes and the Bayesian version

The known-d6 push-your-luck game `PushState` expands `roll` into six chance
children with probability `1/6`. That is the tabletop layer’s resolution
discipline: represent the randomizer, then apply the rule.

`BayesPushState` makes the chance probability itself uncertain. The bust rate
has a Beta(`priorBust`, `priorSafe`) posterior, updated by the safe rolls seen
so far:

```lean
def BayesPushState.bustProbability (s : BayesPushState) : Float :=
  (s.priorBust + Float.ofNat s.busts) /
    (s.priorBust + s.priorSafe + Float.ofNat s.busts + Float.ofNat s.safes)
```

The roll action then uses this number:

```lean
let q := s.bustProbability
let pSafe := (1.0 - q) / 5.0
#[ (q, { s with bust := true, rollsLeft := s.rollsLeft - 1 })
 , (pSafe, s.safe 2)
 , (pSafe, s.safe 3)
 , (pSafe, s.safe 4)
 , (pSafe, s.safe 5)
 , (pSafe, s.safe 6)
 ]
```

So the chance node is not a fixed die. It is the **posterior predictive**
distribution: what the player currently believes about the next roll. This is
the smallest honest example of Bayes-adaptive planning in the repository.

---

## 3. Why UCT works

UCT looks like a heuristic, but it comes from a precise bandit argument. The
key is to stop thinking of the whole tree at once and look at one decision
node.

### 3.1 One node is a multi-armed bandit

At a decision node, each legal action is like a slot-machine arm:

* pulling an arm gives a noisy reward;
* the true mean reward is unknown;
* we want to spend most pulls on the best arm, but still try the others enough
  to be confident.

If we pull arm `a` exactly `N_a` times and observe average reward `x̄_a`, the
true mean `μ_a` is unknown. For rewards in `[0, 1]`, Hoeffding's inequality
bounds how far the sample mean can stray:

```math
P\bigl(|\bar{x}_a - \mu_a| \ge \varepsilon\bigr)
  \le 2\exp(-2 N_a \varepsilon^2).
```

Choosing

```math
\varepsilon = \sqrt{\frac{2\log N}{N_a}}
```

makes the failure probability small across all rounds. So, with high
probability,

```math
\mu_a \le \bar{x}_a + \sqrt{\frac{2\log N}{N_a}}.
```

The right-hand side is an **upper confidence bound**. The `log N` is the price
of making the bound hold simultaneously over many rounds and arms, not just at
one fixed time. The `1/N_a` says that more samples shrink the interval: a
larger `N_a` makes the estimate more reliable, so its bonus shrinks.

The UCB1 rule chooses the arm with the largest upper confidence bound:

```math
\text{UCB1}(a) = \bar{x}_a + \sqrt{\frac{2\log N}{N_a}}.
```

This is the same shape as the Lean `uctScore`. The `mean` is exploitation; the
square-root term is exploration. The constant `c` in the code absorbs the
theoretical `sqrt 2` and lets you tune the balance. The strategy is often
called **optimism in the face of uncertainty**: act as if an uncertain action
might be as good as its upper confidence bound.

Without the bonus, a greedy rule that always picks the highest observed mean
can lock onto an arm that got lucky early: it stops sampling the alternatives,
so it never discovers whether they are better. The bonus forces enough visits
to uncertain arms to rule them out. If a doubtful arm is truly worse, its mean
stays low and its bonus shrinks; if it is better, more samples raise its mean.

Why does this produce logarithmic regret? Let `μ*` be the best true mean and
let `Δ_a = μ* - μ_a` be the gap for a suboptimal arm `a`. Write `r_a` for the
exploration radius. If UCB1 selects `a` instead of the best arm `a*`, then

```math
\bar{x}_a + r_a \ge \bar{x}_{a*} + r_{a*}.
```

On the high-probability event that every mean lies inside its confidence
interval, `x̄_{a*} + r_{a*} ≥ μ*` and `x̄_a ≤ μ_a + r_a`. Therefore

```math
\mu_a + 2r_a \ge \mu^*
\quad\Longrightarrow\quad
r_a \ge \frac{\Delta_a}{2}.
```

Substituting `r_a = sqrt(2 log N / N_a)` gives

```math
N_a \le \frac{8\log N}{\Delta_a^2}.
```

So each suboptimal arm is pulled only `O(log N / Δ_a²)` times: the worse it
is, the faster it is ruled out. Summed over arms, this is logarithmic rather
than linear regret. That is the formal reason the exploration term works.

### 3.2 UCT applies the bandit rule at every node

UCT (Kocsis and Szepesvári, 2006) takes UCB1 and applies it recursively:

* at the root, every action is an arm;
* after choosing an action and a chance outcome, the next decision state is
  another bandit;
* the value backed up from a rollout tells each ancestor how good that branch
  looked;
* visits flow to the branches with the best upper bounds.

A good deep line raises the mean along its path, so it gets more visits. A bad
line stops receiving visits after its confidence interval collapses. The tree
is allocating samples where they are most useful.

### 3.3 Why the unvisited-child trick is necessary

If every child started at mean `0`, a child that is actually bad might look
neutral until it is tried, while a known-good child keeps winning. The huge
score for unvisited children forces one trial per action. After that, the
ordinary UCT score takes over.

### 3.4 What the guarantee does and does not say

The logarithmic-regret result is for a **single stationary bandit**. UCT is a
tree of bandits, and the values of a subtree change as the tree grows. The
practical guarantees are weaker than the bandit theorem, and adversarial games
add another layer: the opponent adapts.

What remains true is the design principle:

* explore uncertain branches;
* exploit branches with good estimates;
* let the number of visits control how uncertain a branch is;
* stop anytime and use the most-visited action.

In practice UCT is a strong baseline, not a theorem that every game is solved.
It can be fooled by noisy rollouts, traps, and rare events. That is exactly why
AlphaGo added learned priors and value estimates.

### 3.5 Why not just play random games?

Flat Monte Carlo plays many random games from the root and picks the first move
with the best average. It ignores the tree: every sample starts from scratch,
and a bad first move still consumes a full rollout. MCTS reuses information:
the tree remembers which branches were good, so later rollouts start deeper and
spend less time re-discovering the same facts. UCT is the mechanism that turns
that memory into a sampling rule.

---

## 4. How we ended up with UCT

The short history is a chain from exhaustive search to bandits to tree search:

1. **Minimax and alpha-beta pruning (1950s–60s).** Exact for small deterministic
   games. Needs a full tree, or a hand-written evaluation function at a depth
   cutoff. Branching in Go makes this hopeless.
2. **Monte Carlo Go (early 2000s).** Play random games to the end and use the
   win rate to evaluate moves. This worked surprisingly well, but flat Monte
   Carlo wasted samples and had no tree memory.
3. **Multi-armed bandits.** UCB1 (Auer, Cesa-Bianchi, Fischer, 2002) gave a
   principled way to balance exploration and exploitation with a confidence
   bound and logarithmic regret.
4. **UCT (Kocsis and Szepesvári, 2006).** Apply UCB1 at every tree node. This
   is the standard MCTS selection rule and the one implemented here.
5. **MCTS improvements.** RAVE, MCTS-Solver, double progressive widening, and
   other variants improve specific weaknesses.
6. **AlphaGo (2016).** Replace uniform priors and rollouts with neural
   networks, and use PUCT instead of plain UCT.
7. **AlphaGo Zero / AlphaZero (2017–18).** Remove human data and rollouts;
   train a policy/value network entirely by self-play with MCTS as the policy
   improvement operator.

So “UCT” is not a synonym for MCTS. It is the default answer to one subproblem:
*which child should this node visit next?* You can replace it with PUCT,
Thompson sampling, or another bandit rule and still have an MCTS-style search.

---

## 5. Other methods, and when to use them

Different methods answer different questions. This table is the quick map.

| Method | Question it answers | Needs | Main strength | Main weakness |
|---|---|---|---|---|
| minimax / alpha-beta | what is the optimal move in a small deterministic game? | full tree or evaluation function | exact, explainable | exponential; needs a good evaluator |
| dynamic programming / value iteration | what is the value of every state? | full state space and transition model | exact values, reusable policy | state explosion |
| flat Monte Carlo | which first move wins most often? | simulator | simple, anytime | wastes samples, no tree memory |
| MCTS / UCT | which action should I explore next? | simulator, tree | anytime, handles large/stochastic games | noisy values, tuning `c`, no strong finite-sample guarantee |
| PUCT / AlphaZero | same, with learned guidance | simulator + policy/value network + training | strong play, learns representation | expensive; not Bayesian posterior over weights |
| policy gradient / REINFORCE | how do I optimize a parametric policy? | differentiable policy, environment | handles huge action spaces | high variance, needs many episodes |
| Q-learning | what is the value of each action? | state-action visits | off-policy, model-free | instability, exploration design |
| Gibbs sampling | what does the posterior look like? | full conditional distributions | no rejection, exact conditionals | needs tractable conditionals; not a planner |
| Metropolis–Hastings | what does the posterior look like? | unnormalized log density | general | tuning, autocorrelation |
| Thompson sampling | which arm should I pull, Bayesian-style? | posterior over arm means | natural exploration, Bayesian | needs a posterior; can be expensive |

Three more worth knowing:

* **Beam search.** Keep the top `k` partial plans and extend them. Cheap and
  deterministic, but it can discard a plan that looks bad now and good later.
* **Simulated annealing.** Move around a single solution and accept worse moves
  with a temperature that cools. Good for optimization landscapes, not for
  games with an explicit opponent.
* **Cross-entropy method.** Sample many trajectories, keep the best, fit a
  distribution to them, and repeat. A population-based alternative to MCTS
  when the action space is continuous or the tree is not the right shape.

### 5.1 Gibbs sampling, carefully

Gibbs sampling is an MCMC method for drawing from a joint distribution
`p(θ₁, …, θ_d | data)`. It updates one coordinate at a time from its
**full conditional**:

```math
\theta_i^{(t+1)}
  \sim p\bigl(\theta_i \mid \theta_1^{(t+1)}, \dots,
  \theta_{i-1}^{(t+1)}, \theta_{i+1}^{(t)}, \dots, \theta_d^{(t)}, y\bigr).
```

Then it cycles through `i = 1, …, d`. There is no proposal distribution and no
accept/reject step. Equivalently, it is Metropolis–Hastings with a proposal
equal to the full conditional, so the acceptance ratio is always 1. If each
conditional can be sampled exactly, Gibbs is often simple and efficient.

Why it is not a replacement for UCT:

* Gibbs answers **“what does the posterior look like?”**. UCT answers **“which
  action should I take next?”**.
* Gibbs produces a sequence of parameter draws. UCT produces a tree of visit
  counts and value estimates.
* Gibbs needs the full conditionals. A joint `Model` alone is not enough.
* In a game, sampling actions from a distribution is not the same as allocating
  search effort to actions. You still need a decision rule.

> [!IMPORTANT]
> Gibbs did not “lose” to UCT. They solve different problems. Gibbs is an
> inference engine; UCT is a search/decision rule. A Bayesian pipeline can use
> Gibbs (or Metropolis) to learn the model and UCT to plan with it.

A Bayesian way to use sampling for decisions is **Thompson sampling**. Keep a
posterior over each action’s mean reward, draw one value from each posterior,
and pick the action with the largest draw. That naturally explores uncertain
actions and is a legitimate alternative to UCT’s confidence bonus. It is not
implemented here, but it is the cleanest place to plug a posterior directly
into the selection step.

In this repository, the Metropolis interface is built around a joint model:

```lean
abbrev Model := Array Float → Float

structure Solver where
  name : String
  step : Model → Array Float → StdGen → StepResult
```

`metropolis` only needs `model θ`, so random-walk Metropolis fits this
interface. Gibbs would need a richer object: one conditional sampler per
coordinate. That is why
[`metropolis-samplers.md`](metropolis-samplers.md) treats Gibbs as a different
kind of sampler rather than another `metropolis` call. For the Beta–Bernoulli
duel model, the posterior is conjugate and can be sampled directly; for
`BayesPushState` the posterior predictive is exact as well. Gibbs becomes
useful when there are several parameters and the conditionals are available.

### 5.2 Thompson sampling versus UCT

At one decision node:

* UCT picks `arg max` of `mean + exploration bonus`.
* Thompson sampling draws a plausible mean for each action from its posterior
  and picks the largest draw.

Both explore. UCT explores because a rarely visited action has a large
confidence bonus. Thompson sampling explores because an uncertain action has a
wide posterior and sometimes draws a high value. Thompson is more explicitly
Bayesian; UCT is cheaper and does not require a posterior model.

### 5.3 When to use what

* **Small deterministic game:** minimax/alpha-beta, or exact dynamic
  programming.
* **Large game with a simulator and no learned model:** UCT/MCTS.
* **Large game with a learned policy/value model:** PUCT plus a network, as in
  AlphaGo/AlphaZero.
* **Unknown model parameters:** fit a posterior with Metropolis/Gibbs, then use
  a posterior summary or posterior predictive inside the planner.
* **Need a distribution over actions rather than one action:** sample from a
  policy or posterior, or use Thompson sampling.

---

## 6. The tabletop and Bayesian connection

The push-your-luck game is the bridge. The known-d6 version has six chance
children with probability `1/6`. The action `roll` expands into explicit
outcomes, and a rollout is just another consumer of the same finite
distribution that `sumPmf` and `poolPmf` compute exactly.

The Bayesian version makes the die uncertain. `BayesPushState` carries a Beta
posterior over the bust rate. After `s.safes` safe rolls the chance node uses

```math
q = \frac{\text{priorBust} + \text{busts}}
         {\text{priorBust} + \text{priorSafe} + \text{busts} + \text{safes}}.
```

`lake exe mcts-demo` shows the effect:

```text
after 0 safe rolls: P(bust) = 0.500000, stop
after 4 safe rolls: P(bust) = 0.166667, roll
after 8 safe rolls: P(bust) = 0.100000, roll
```

After several safe rolls the estimated bust probability falls, so the search
changes its recommendation. That is Bayes-adaptive planning: the posterior is
part of the state, and the chance probabilities are posterior predictive.

There are three honest ways to combine MCTS with Bayesian inference:

1. **Plug in a posterior summary.** Use the posterior mean or MAP as the chance
   probability. Cheap, but throws away uncertainty.
2. **Sample a parameter, then plan.** Draw `θ` from a Metropolis chain, fix it
   in `Game.outcomes`, and run MCTS. Repeat to see how recommendations vary.
3. **Keep the posterior in the state.** Use posterior predictive probabilities
   at chance nodes, as `BayesPushState` does. This is exact here because the
   Beta–Bernoulli model is conjugate.

> [!WARNING]
> UCT’s exploration bonus is not a Bayesian posterior. It measures how often
> an action has been tried, not how uncertain a model parameter is. Those are
> different kinds of uncertainty, and mixing them up leads to bad diagnostics.

---

## 7. What AlphaGo added

AlphaGo (Silver et al., 2016) kept the MCTS skeleton and replaced its weakest
parts with learned components.

### 7.1 Policy priors and PUCT

A convolutional **policy network** predicts plausible moves from a position.
Instead of treating every unvisited action equally, the search uses the
network’s prior `P(s,a)`. AlphaGo used

```math
\text{choose } a \text{ maximizing } Q(s,a)
  + c_{\mathrm{puct}} \frac{P(s,a)}{1 + N(s,a)}.
```

AlphaGo Zero/AlphaZero changed the exploration factor to

```math
U(s,a) = c_{\mathrm{puct}} P(s,a) \frac{\sqrt{N(s)}}{1 + N(s,a)}.
```

The mean action value `Q` is still learned from search; the prior tells the
search where to look first. This is the single biggest difference from the
plain UCT in this repository.

### 7.2 A value network and learned rollouts

A **value network** estimates the expected outcome from a position, giving a
low-variance leaf evaluation. AlphaGo also used a lighter, faster rollout policy
instead of uniform random play. Later systems replaced rollouts entirely with
the value network.

### 7.3 Self-play

AlphaGo Zero and AlphaZero removed the supervised start:

```text
network parameters → MCTS → played game → outcome → network update
```

MCTS is both the planner and the policy-improvement operator. Each search is
stronger than the raw network policy, so training the network toward the search
output improves the next search. This is essentially generalized policy
iteration.

### 7.4 What is *not* Bayesian

AlphaGo’s networks are trained point estimates, not a posterior over weights.
PUCT’s prior is a learned heuristic, not a Bayesian prior in the sense used in
[`bayesian-workflow.md`](bayesian-workflow.md). You *can* put a posterior over
network weights (Bayesian neural networks, ensembles, bootstrap particles), but
AlphaGo itself did not.

| Component | Plain MCTS (this repo) | AlphaGo / AlphaZero |
|---|---|---|
| Action selection | UCT from visit counts | PUCT with learned prior `P(s,a)` |
| Leaf evaluation | uniform random rollout | value network, sometimes policy rollout |
| Domain knowledge | hand-written `Game` instance | learned policy + value network |
| Improvement loop | none during a search | self-play trains the networks |
| Uncertainty | frequency estimates of values | trained point estimates, not a posterior |

---

## 8. Where to go in this repository

* [`lean/Brane/MCTS.lean`](../lean/Brane/MCTS.lean) — executable UCT, Nim,
  known-d6 push-your-luck, and `BayesPushState`.
* [`lean/Brane/MCTSMain.lean`](../lean/Brane/MCTSMain.lean) — the demo.
* [`lean/Brane/Tabletop/Duel.lean`](../lean/Brane/Tabletop/Duel.lean) — a
  `Model`/game source that could drive a Bayes-adaptive fight.
* [`lean/Brane/MetropolisSolver.lean`](../lean/Brane/MetropolisSolver.lean) —
  the `Model` and `Solver` interfaces used by Metropolis.
* [`docs/metropolis-samplers.md`](metropolis-samplers.md) — Gibbs, slice, MALA,
  HMC, and why they are different tools.

The natural next exercise is to extend `BayesPushState` from a Beta model of
bust/safe to a full Dirichlet model over the six faces, then compare exact
posterior-predictive rollouts with Metropolis-sampled rollouts. A second
exercise is to replace `uctScore` with a Thompson-sampling selection rule and
measure how the visit distribution changes.

---

## 9. Honest scope note

The Lean code implements plain UCT MCTS with explicit chance nodes. It does
**not** implement neural networks, PUCT priors, value networks, or self-play,
and it does not claim AlphaGo’s empirical results. The prose explains those
additions conceptually; the code is the small, inspectable foundation they
build on. The convergence discussion in §3 is the bandit intuition behind UCT,
not a formal proof for arbitrary games.

## References

* R. Coulom, “Efficient Selectivity and Backup Operators in Monte-Carlo Tree
  Search,” *Computers and Games*, 2006.
* L. Kocsis and C. Szepesvári, “Bandit Based Monte-Carlo Planning,” *ECML*,
  2006 — the UCT rule.
* P. Auer, N. Cesa-Bianchi, and P. Fischer, “Finite-time Analysis of the
  Multiarmed Bandit Problem,” *Machine Learning* 47, 2002 — UCB1.
* D. Silver et al., “Mastering the game of Go with deep neural networks and
  tree search,” *Nature* 529 (2016) — AlphaGo.
* D. Silver et al., “Mastering the game of Go without human knowledge,”
  *Nature* 550 (2017) — AlphaGo Zero.
* D. Silver et al., “A general reinforcement learning algorithm that masters
  chess, shogi, and Go through self-play,” *Science* 362 (2018) — AlphaZero.
* C. Browne et al., “A Survey of Monte Carlo Tree Search Methods,” *IEEE
  Transactions on Computational Intelligence and AI in Games* 4(1), 2012.

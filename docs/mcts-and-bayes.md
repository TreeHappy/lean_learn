# Monte Carlo Tree Search, and What AlphaGo Added

This chapter connects three ideas that are already in the repository:

1. the **tabletop dice layer** in
   [`lean/Brane/Tabletop/`](../lean/Brane/Tabletop/) — a randomizer produces
   samples, and a resolution grammar maps samples to events;
2. **Bayesian computation** in [`bayesian-workflow.md`](bayesian-workflow.md)
   and [`metropolis-tutorial.md`](metropolis-tutorial.md) — uncertain quantities
   get a posterior, and we approximate it with Monte Carlo;
3. the new executable UCT search in
   [`lean/Brane/MCTS.lean`](../lean/Brane/MCTS.lean) — a decision rule that
   uses Monte Carlo rollouts to choose actions in a game tree.

The short version is:

> **MCTS is a search/planning algorithm. Bayesian inference is a probability
> computation. They meet when the game contains unknown parameters: learn the
> parameters posterior, then plan with an averaged or sampled model. AlphaGo
> did not invent MCTS; it replaced the weak parts of plain MCTS with neural
> networks trained by self-play.**

---

## 1. Plain MCTS in one pass

The implementation in `MCTS.lean` represents a finite game with two node kinds:

```lean
class Game (State : Type) (Action : outParam Type) where
  player : State → Nat
  isTerminal : State → Bool
  utility : State → Float
  actions : State → Array Action
  outcomes : State → Action → Array (Float × State)
```

A **decision node** chooses among `actions`; a **chance node** samples one of
the `(probability, next state)` pairs in `outcomes`. That distinction is the
same one the tabletop layer makes between rolling a die and resolving what the
roll means: the die is an explicit chance child, not a hidden side effect in a
simulator.

Each MCTS iteration does four things:

```text
select      walk down the tree using UCT at decision nodes
expand      add children once a node has been reached
simulate    roll out uniformly to a terminal state
backprop    add the payoff to every node on the path
```

The selection rule is UCT:

```math
\operatorname{UCT}(a)
  = \bar{x}_a + c\sqrt{\frac{\log N}{N_a}}.
```

Here $N$ is the parent visit count, $N_a$ is the child's visit count, and
$c$ controls exploration. In `MCTS.lean` an unvisited child gets an
artificially huge score so every action is tried once. Values are stored from
the current player's perspective, and backup flips sign when ownership
changes; that is how the two-player Nim example learns adversarial play.

The chance-node detail matters. At a decision node UCT picks the most
promising action; at a chance node the tree **samples according to the stated
probabilities**. It would be wrong to apply UCT to die faces: you do not choose
which face comes up.

---

## 2. The tabletop connection

The push-your-luck example in `MCTS.lean` uses a six-sided die:

```text
roll a d6, add the face to an unbanked total
a 1 busts and forfeits the current total
you may stop and bank the total
```

The action `roll` expands into six chance children, each with probability
`1/6`. This reuses exactly the resolution discipline from
[`randomizer-systems.md`](tabletop-bayes/randomizer-systems.md): represent the
randomizer, then apply the rule. An MCTS rollout is therefore just another
consumer of the same kind of finite distribution that `sumPmf` and `poolPmf`
compute exactly.

The module then makes the Bayesian step concrete with `BayesPushState`. The
bust probability is unknown, with a Beta prior in the state. After `s.safes`
safe rolls the chance node uses the posterior predictive

```math
q = \frac{\text{priorBust} + \text{busts}}
         {\text{priorBust} + \text{priorSafe} + \text{busts} + \text{safes}},
```

so the search plans against its current belief. `lake exe mcts-demo` shows the
effect: after several safe rolls `q` falls and the best action changes from
`stop` to `roll`. That is a small, exact example of Bayes-adaptive planning.

There are two complementary ways to use dice here:

* **Exact dynamic programming.** For small states, compute the expected value
  of `roll` by summing over the known d6 pmf. `docs/figures/tt-push-luck.svg`
  does this kind of calculation.
* **Monte Carlo search.** When the state space is too large to enumerate,
  sample outcomes and let UCT concentrate visits on promising decisions.

MCTS is not a replacement for exact probability. It is what you use when the
exact sum is too expensive.

---

## 3. The Bayesian connection

The existing duel module supplies the cleanest bridge. It already gives two
kinds of quantity:

```lean
cfg.hitProbability                           -- exact rule probability
cfg.conditionalCriticalProbability            -- exact rule probability
hitRateModelFromLog logs 2.0 2.0              -- unnormalized log posterior
```

`hitRateModel` is a `Model : Array Float → Float`, the same interface the
Metropolis solver consumes. Given observed hits and misses, the posterior over
$p_{\text{hit}}$ is Beta–Bernoulli:

```math
p(p_{\text{hit}} \mid \text{hits}, \text{misses})
  \propto p^{a-1+\text{hits}}(1-p)^{b-1+\text{misses}}.
```

That is Bayesian inference. MCTS then answers a different question: *given a
model, what action should I choose?*

There are three honest ways to combine them.

### 3.1 Plug in a posterior summary

Fit the model, take a posterior mean or MAP, and use it as the chance node
probability:

```text
posterior over p_hit  →  E[p_hit]  →  chance nodes in MCTS
```

This is cheap and often good enough, but it throws away uncertainty. A rare
high-posterior state may matter more than the average suggests.

### 3.2 Sample a parameter, then plan

Draw $\theta \sim p(\theta \mid \text{data})$ once per episode (or per root),
fix it inside the `Game.outcomes`, and run MCTS. Repeating this gives a
distribution over recommended actions. This is the direct link to the
Metropolis chain: the chain produces the $\theta$ values; MCTS consumes them.

### 3.3 Bayes-adaptive MCTS

Keep the posterior itself in the state. After each transition, update the
sufficient statistics; chance-node probabilities become **posterior predictive**
probabilities:

```math
P(\text{hit again} \mid \text{data})
  = \frac{a+\text{hits}}{a+b+\text{hits}+\text{misses}}.
```

With a Beta prior this is exact and needs no Metropolis chain. With a more
complicated likelihood you can use particle filters or MCMC inside the rollout.
The important conceptual move is that **exploration is now double**: UCT
explores actions, while the posterior represents uncertainty about the model.

> [!WARNING]
> Do not confuse the $c\sqrt{\log N / N_a}$ term with a confidence interval
> over model parameters. UCT's bonus is about *how often an action has been
> sampled*, not about statistical uncertainty in a fitted parameter.

---

## 4. What MCTS does not do by itself

Plain MCTS with uniform rollouts has three well-known weaknesses:

1. **Weak rollouts.** A random playout in Go is almost meaningless; the game
   is far too strategic for uniform actions.
2. **No prior knowledge.** Every action starts from the same UCT prior except
   for what rollouts discover.
3. **No representation learning.** The tree is over legal moves and raw
   states, not over learned features or patterns.

For small tabletop games these are manageable. For Go they are fatal.

---

## 5. What AlphaGo added

AlphaGo (Silver et al., 2016) kept the MCTS skeleton and replaced the weak
parts with learned components.

### 5.1 A policy network for priors and rollouts

A convolutional **policy network** $p_\sigma(a \mid s)$ predicts plausible
moves from board positions. It enters MCTS in two places:

* **Priors.** Unvisited actions are no longer equal. The search score becomes
  PUCT, which adds a prior term to the mean action value. AlphaGo (2016) used
  ```math
  a^* = \arg\max_a \left(Q(s,a) + c_{puct}
        \frac{P(s,a)}{1+N(s,a)}\right),
  ```
  where $P(s,a)$ is the network's prior probability for the action.
  AlphaGo Zero/AlphaZero changed the exploration factor to
  ```math
  U(s,a) = c_{puct} P(s,a)\frac{\sqrt{N(s)}}{1+N(s,a)}.
  ```
* **Rollouts.** Instead of uniform random playouts, AlphaGo sampled actions
  from a lighter, faster rollout policy network until the game ended, and
  blended the value network with the rollout result. Later work showed that a
  strong value network can replace rollouts entirely.

This is the biggest practical answer to “what does AlphaGo add to MCTS”:
**learned move priors and learned rollout policies instead of blind uniform
simulation.**

### 5.2 A value network instead of (or alongside) rollouts

A **value network** $v_\theta(s)$ estimates the expected outcome from a
position. It gives a low-variance evaluation of leaves, replacing a long
noisy playout. Training combines:

* supervised learning from expert games (initial policy/value networks),
* reinforcement learning by self-play,
* using MCTS itself as a stronger policy during self-play.

The target for the value network is the game outcome; the improved MCTS policy
produces the next generation of data. That loop is why the system improves
without human games after initialization.

### 5.3 Self-play training

AlphaGo Zero and AlphaZero removed the supervised starting point entirely:

```text
network parameters → MCTS → played game → outcome → network update
```

MCTS becomes both a planner and a policy-improvement operator. Each iteration's
search is better than the raw network policy, so training the network toward
the search output improves the next search. This is essentially generalized
policy iteration.

### 5.4 Representation and search-scale engineering

Go's branching factor and length make raw MCTS expensive. AlphaGo used large
convolutional networks and hardware acceleration, and AlphaGo Zero/AlphaZero
used TPUs. Those are engineering essentials but not the mathematical idea.

### 5.5 What is *not* Bayesian

AlphaGo's networks are trained weights, not a posterior over parameters.
PUCT's prior is a learned heuristic, not a Bayesian prior in the sense used in
[`bayesian-workflow.md`](bayesian-workflow.md). You *can* put a posterior over
network weights (Bayesian neural networks, ensembles, bootstrap particles),
but AlphaGo itself did not do that.

So the clean distinction is:

| Component | Plain MCTS (this repo) | AlphaGo / AlphaZero |
| --- | --- | --- |
| Action selection | UCT from visit counts | PUCT with learned prior $P(s,a)$ |
| Leaf evaluation | uniform random rollout | value network, sometimes policy rollout |
| Domain knowledge | hand-written `Game` instance | learned policy + value networks |
| Improvement loop | none during a search | self-play trains the networks |
| Uncertainty | frequency estimates of values | trained point estimates, not a posterior |

---

## 6. Where to go in this repository

* Read [`lean/Brane/MCTS.lean`](../lean/Brane/MCTS.lean) for the executable
  UCT implementation, the Nim / push-your-luck instances, and the
  `BayesPushState` example whose chance probabilities come from a Beta
  posterior predictive.
* Read [`lean/Brane/Tabletop/Duel.lean`](../lean/Brane/Tabletop/Duel.lean) for
  a `Game.outcomes` that could be driven by `hitRateModel`.
* Read [`lean/Brane/MetropolisSolver.lean`](../lean/Brane/MetropolisSolver.lean)
  for the `Model` interface that produces posterior draws.
* The natural next exercise is to extend `BayesPushState` from a Beta model
  of bust/safe to a full Dirichlet model over the six faces, then compare the
  exact posterior-predictive rollouts with Metropolis-sampled rollouts.

---

## 7. Honest scope note

The Lean code here implements plain UCT MCTS with explicit chance nodes. It
does **not** implement neural networks, PUCT priors, value networks, or
self-play, and it does not claim AlphaGo's empirical results. The prose above
explains those additions conceptually; the code is the small, inspectable
foundation they build on.

## References

* R. Coulom, “Efficient Selectivity and Backup Operators in Monte-Carlo Tree
  Search,” *Computers and Games*, 2006.
* L. Kocsis and C. Szepesvári, “Bandit Based Monte-Carlo Planning,” *ECML*,
  2006 — the UCT rule.
* D. Silver et al., “Mastering the game of Go with deep neural networks and
  tree search,” *Nature* 529 (2016) — AlphaGo.
* D. Silver et al., “Mastering the game of Go without human knowledge,”
  *Nature* 550 (2017) — AlphaGo Zero.
* D. Silver et al., “A general reinforcement learning algorithm that masters
  chess, shogi, and Go through self-play,” *Science* 362 (2018) — AlphaZero.
* C. Browne et al., “A Survey of Monte Carlo Tree Search Methods,” *IEEE
  Transactions on Computational Intelligence and AI in Games* 4(1), 2012.

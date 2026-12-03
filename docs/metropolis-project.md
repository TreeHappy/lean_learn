# metropolis

A topic in the Brane math exploration repo that makes Bayesian computation
learnable in Lean 4. It combines a small executable sampler, a generic solver
architecture, machine-checked proofs of the normalizing-constant cancellation,
and the surrounding
[Bayesian workflow](https://avehtari.github.io/Bayesian-Workflow/) that tells
you what to do before and after sampling.

The chapters live in `docs/`; the Lean code lives in `lean/Brane/`.

## Workflow at a glance

| Stage | Repo support |
|---|---|
| generative model | `Model`, `data`, `model` |
| prior predictive check | ingredients in `randNormal`; exercise in [`bayesian-workflow.md`](bayesian-workflow.md) |
| posterior computation | `metropolis`, `mala`, `hmc`, `runChain` |
| computation diagnosis | `runChainDetailed` acceptance count; R̂/ESS planned |
| posterior predictive check | posterior draws exist; simulator is an exercise |
| model comparison | KL / Wasserstein labs; LOO / SMC planned |

## Layout

```text
docs/
├── bayesian-workflow.md       loop, read through the existing code
├── metropolis-index.md        learning plan
├── metropolis-tutorial.md     model, step, chain, proof
├── metropolis-samplers.md     sampler zoo as computation diagnosis
├── langevin-dynamics.md       MALA and HMC
├── entropy-and-kl.md          entropy, cross-entropy, KL
├── wasserstein.md             optimal transport vs KL
└── figures/                   figures + make_figs.py

lean/Brane/
├── MetropolisSolver.lean      Model, StepResult, Solver, RNG, runChain, metropolis
├── BayesDensity.lean          concrete μ model + Bayes equation in code
├── BayesDensityMain.lean      prints logU, exp(logU), Z grid, U/Z
├── MetropolisMain.lean        metropolis executable
├── MetropolisProofs.lean      normalizing-constant cancellation proofs
├── MetropolisDivergence.lean  entropy / KL / Wasserstein lab
├── Langevin.lean              MALA, HMC, OU variance fixed point
├── Hamiltonian.lean           symplectic geometry behind HMC
└── InformationTheory.lean     finite entropy / KL / JS / Wasserstein theorems
```

## Build & run

```bash
cd lean
lake build
lake exe bayes-density
lake exe metropolis
lake exe divergence
lake env lean Brane/MetropolisProofs.lean
```

Output of the seeded sampler:

```text
true μ = 3.0
posterior mean = 3.097873
posterior std  = 0.140863
acceptance rate = 0.473000
num samples = 5000
```

Every theorem in `MetropolisProofs.lean` depends only on Lean's standard kernel
axioms (`propext`, `Classical.choice`, `Quot.sound`) — no `sorry` or `admit`.

## Key ideas

- A model is an unnormalized log-density: `abbrev Model := Array Float → Float`.
- The Bayes equation itself is code in `BayesDensity.lean`: `U = Float.exp (logU μ)` and `Z` from a midpoint grid; see [`bayesian-workflow.md`](bayesian-workflow.md) §2.
- Metropolis needs only differences; the normalizing constant cancels — see
  `posterior_diff_rat` and `ratio_rat`.
- A solver is anything with a `step`; `runChain` is solver-agnostic, so
  Gibbs/MALA/HMC can be added without touching the loop.
- Computation diagnosis chooses the solver; model checking decides whether the
  posterior is worth computing at all.
- Entropy is average surprise; cross-entropy is entropy plus KL; Wasserstein is
  transport cost, not a special case of KL.

## Learning path

Start with [`metropolis-index.md`](metropolis-index.md), then read
[`metropolis-tutorial.md`](metropolis-tutorial.md) next to the Lean files.
The exercises cover tuning `σ`, adding parameters, thinning, swapping the
model, and plugging in `Brane.Langevin.mala` / `hmc` through the same interface.

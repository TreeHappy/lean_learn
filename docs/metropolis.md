# metropolis — Bayesian workflow in Lean 4

This topic makes Bayesian computation learnable: a normal-mean model written as
an unnormalized log density, a generic `Solver` interface, random-walk Metropolis,
implemented MALA/HMC solvers, and a machine-checked proof of why the sampler
never needs the normalizing constant. It also places those pieces in the
[Bayesian workflow](https://avehtari.github.io/Bayesian-Workflow/) — model,
check, compute, diagnose, check again, compare, iterate.

The chapters live in `docs/`; the runnable Lean code lives in `lean/Brane/`.

## Layout

```text
docs/
├── bayesian-workflow.md      the iterative loop, read through the code
├── metropolis-index.md       learning plan — start here
├── metropolis-tutorial.md    Ch. 1: model, step, chain, proof
├── metropolis-samplers.md    Ch. 2: sampler zoo as computation diagnosis
├── langevin-dynamics.md      Ch. 5: SDEs, MALA, HMC
├── entropy-and-kl.md         Ch. 3: entropy and KL divergence
├── wasserstein.md            Ch. 4: optimal transport vs KL
├── hamiltonian-mechanics.md  symplectic geometry behind HMC
├── metropolis-project.md     short project overview
└── figures/                  Ch. 1 figures + make_figs.py

lean/Brane/
├── MetropolisSolver.lean     Model, StepResult, Solver, runChain, metropolis
├── BayesDensity.lean         concrete Bayes equation: logU, exp, Z grid
├── BayesDensityMain.lean     prints every term of that equation
├── MetropolisMain.lean       metropolis executable for the concrete model
├── MetropolisProofs.lean     normalizing-constant cancellation
├── MetropolisDivergence.lean entropy / KL / Wasserstein lab
├── Langevin.lean             MALA, HMC, OU variance fixed point
├── Hamiltonian.lean          symplectic form, Verlet, modified energy
└── InformationTheory.lean    finite entropy / KL / JS / Wasserstein
```

The formal entropy/KL/Wasserstein statements live in
[`../lean/Brane/InformationTheory.lean`](../lean/Brane/InformationTheory.lean)
because they need `Real.log`.

## Build & run

From the repository root:

```bash
cd lean
lake build
lake exe bayes-density                      # print p(μ|x) = exp(logU)/Z
lake exe metropolis                         # run the seeded sampler
lake exe divergence                         # entropy / KL / Wasserstein lab
lake env lean Brane/MetropolisProofs.lean   # check the proof file
```

Expected output of `lake exe metropolis`:

```text
true μ = 3.0
posterior mean = 3.097873
posterior std  = 0.140863
acceptance rate = 0.473000
num samples = 5000
```

## Learning path

Read [`metropolis-index.md`](metropolis-index.md) first. It maps the workflow
questions onto chapters:

1. [`bayesian-workflow.md`](bayesian-workflow.md) — what a Bayesian analysis
   does besides calling a sampler; §0 defines `exp`, `Z` and Bayes' theorem, and
   §2 shows them in code.
2. [`metropolis-tutorial.md`](metropolis-tutorial.md) — model → proposal →
   log-space coin flip → chain → proof.
3. [`metropolis-samplers.md`](metropolis-samplers.md) — what to change when
   diagnostics say the computation is poor.
4. [`langevin-dynamics.md`](langevin-dynamics.md) — the two implemented
   gradient-based solvers.
5. [`entropy-and-kl.md`](entropy-and-kl.md) and
   [`wasserstein.md`](wasserstein.md) — comparing distributions after fitting.

The running theme: **same `Model`, same `Solver`, same `runChain`; only `step`
changes.** The workflow stage that changes is computation, not the model.

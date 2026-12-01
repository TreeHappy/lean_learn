# metropolis

A topic in the Brane math exploration repo that makes Metropolis–Hastings MCMC
learnable: the simplest sampler, a generic solver architecture, and
machine-checked proofs of why it works. The learning track extends the same
probability story to entropy, KL divergence, and Wasserstein distance.

The chapters live in `docs/`; the Lean code lives in `lean/Brane/`.

## Layout

```text
docs/
├── metropolis-tutorial.md   Hands-on walkthrough of Metropolis in Lean (start here)
├── metropolis-samplers.md   The sampler zoo (Gibbs, slice, MALA, HMC, NUTS, …)
├── entropy-and-kl.md        Entropy, cross-entropy, KL divergence
├── wasserstein.md           Optimal transport, and why it is not KL
└── figures/                 Figures (fig1 why logs, fig2 shift differences,
                             fig3 worked example) + make_figs.py

lean/Brane/
├── MetropolisSolver.lean    Model (unnormalized log-density), the generic Solver
│                            architecture, randFloat/randNormal, runChain, metropolis
├── MetropolisMain.lean      A concrete model (μ ~ N(0,5), 50 obs from N(3,1)) + executable
├── MetropolisDivergence.lean  Entropy / KL / Wasserstein numerical lab (Ch. 3–4)
└── MetropolisProofs.lean    Lean proof that the normalizing constant cancels
```

## Build & run

From the repository root:

```bash
cd lean
lake build
lake exe metropolis
lake exe divergence
```

Output of the sampler (deterministic — the RNG is seeded):

```text
true μ = 3.0
posterior mean = 3.097873
posterior std  = 0.140863
acceptance rate = 0.473000
num samples = 5000
```

Check the proofs:

```bash
cd lean
lake env lean Brane/MetropolisProofs.lean
```

Every theorem should depend only on Lean's standard kernel axioms
(`propext`, `Classical.choice`, `Quot.sound`) — no `sorry`.

The formal entropy/KL/Wasserstein statements are in the main Mathlib package:

```bash
cd lean && lake env lean Brane/InformationTheory.lean
```

## Key ideas

- A model is any unnormalized log-density: `abbrev Model := Array Float → Float`.
- Metropolis only needs *differences* of log-densities; the normalizing constant
  cancels — see `Brane/MetropolisProofs.lean`.
- A solver is anything with a `step : Model → Array Float → StdGen → StepResult`;
  `runChain` is solver-agnostic, so Gibbs/HMC can be added without touching the loop.
- Entropy is average surprise; cross-entropy is entropy plus KL; Wasserstein is
  optimal-transport cost, not a special case of KL.

## Learning path

Read [`metropolis-index.md`](metropolis-index.md), then try the
exercises (tune σ, add a second parameter, thinning, swap the model, write a new
solver, compare KL and Wasserstein). Next steps on the roadmap: HMC, multiple
chains + R-hat, reparameterization, and a second solver against the same
`Solver` interface.

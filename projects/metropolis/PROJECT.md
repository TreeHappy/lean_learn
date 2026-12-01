# metropolis

A small Lean 4 project that makes Metropolis–Hastings MCMC learnable: the simplest
sampler, a generic solver architecture, and machine-checked proofs of why it works.
The learning track then extends the same probability story to entropy, KL
divergence, and Wasserstein distance.

## Layout

```text
Solver.lean           Model (unnormalized log-density), the generic Solver
                      architecture, randFloat/randNormal, runChain, metropolis
Main.lean             A concrete model (μ ~ N(0,5), 50 obs from N(3,1)) + executable
Divergence.lean       Entropy / KL / Wasserstein numerical lab (Ch. 3–4)
learn-metropolis/     The learning folder:
├── TUTORIAL.md       Hands-on walkthrough of Metropolis in Lean (start here)
├── SAMPLERS.md       The sampler zoo (Gibbs, slice, MALA, HMC, NUTS, …)
├── 03-entropy-and-kl.md   Entropy, cross-entropy, KL divergence
├── 04-wasserstein.md      Optimal transport, and why it is not KL
├── Proofs.lean       Lean proof that the normalizing constant cancels
└── images/           Figures (fig1 why logs, fig2 shift differences,
                      fig3 worked example) + make_figs.py
```

## Build & run

```bash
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
lake env lean learn-metropolis/Proofs.lean
```

Every theorem should depend only on Lean's standard kernel axioms
(`propext`, `Classical.choice`, `Quot.sound`) — no `sorry`.

The formal entropy/KL/Wasserstein statements are in the main Mathlib package:

```bash
cd ../../lean && lake env lean Brane/InformationTheory.lean
```

## Key ideas

- A model is any unnormalized log-density: `abbrev Model := Array Float → Float`.
- Metropolis only needs *differences* of log-densities; the normalizing constant
  cancels — see `learn-metropolis/Proofs.lean`.
- A solver is anything with a `step : Model → Array Float → StdGen → StepResult`;
  `runChain` is solver-agnostic, so Gibbs/HMC can be added without touching the loop.
- Entropy is average surprise; cross-entropy is entropy plus KL; Wasserstein is
  optimal-transport cost, not a special case of KL.

## Learning path

Read [`learn-metropolis/index.md`](learn-metropolis/index.md), then try the
exercises (tune σ, add a second parameter, thinning, swap the model, write a new
solver, compare KL and Wasserstein). Next steps on the roadmap: HMC, multiple
chains + R-hat, reparameterization, and a second solver against the same
`Solver` interface.

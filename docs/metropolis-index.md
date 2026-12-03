# Metropolis Learning Track — Start Here

This track is organized around the
[Bayesian workflow](https://avehtari.github.io/Bayesian-Workflow/): specify a
model, check it before fitting, compute the posterior, diagnose the
computation, check the fitted model, compare and expand. MCMC is one box in
that loop — an important box, but not the whole analysis.

The workflow overview is [`bayesian-workflow.md`](bayesian-workflow.md). Every
chapter below is tied to declarations in
[`lean/Brane/MetropolisSolver.lean`](../lean/Brane/MetropolisSolver.lean) and
its neighbours, so you can always read the prose next to the code it explains.

> [!NOTE]
> **The spine of the track.** Same `Model`, same `Solver` interface, same
> `runChain` loop; only `step` changes. A workflow diagnosis tells you *which*
> `step` to choose.

---

## 1. The workflow map

```mermaid
flowchart LR
    W["bayesian-workflow.md<br/>the loop"] --> T["metropolis-tutorial.md<br/>build and run one chain"]
    T --> S["metropolis-samplers.md<br/>choose a different step"]
    S --> L["langevin-dynamics.md<br/>MALA + HMC, implemented"]
    L --> I["entropy-and-kl.md<br/>compare by information"]
    I --> D["wasserstein.md<br/>compare by transport"]
    D --> W
```

| Workflow question | Chapter | Code anchor |
|---|---|---|
| What are `p(μ|x)`, `exp` and `Z`, and how are they coded? | [`bayesian-workflow.md`](bayesian-workflow.md) §§0, 2 | `logU`, `unnormalizedPosterior`, `evidenceGrid` |
| What is a Bayesian model, and why simulate before fitting? | [`bayesian-workflow.md`](bayesian-workflow.md) | `Model`, `randNormal` |
| How does one sampler produce a posterior sample? | [`metropolis-tutorial.md`](metropolis-tutorial.md) | `metropolis`, `runChain` |
| Why can `model` skip the normalizing constant? | [`metropolis-tutorial.md`](metropolis-tutorial.md) §4 | `MetropolisProofs.*` |
| What if the chain mixes badly? | [`metropolis-samplers.md`](metropolis-samplers.md) | `Solver.step` |
| What do the gradient samplers actually do? | [`langevin-dynamics.md`](langevin-dynamics.md) | `mala`, `hmc` |
| How do we say two distributions disagree? | [`entropy-and-kl.md`](entropy-and-kl.md), [`wasserstein.md`](wasserstein.md) | `kl`, `wasserstein1` |
| How do we check and compare fitted models? | [`bayesian-workflow.md`](bayesian-workflow.md) §§7–9 | exercises; planned diagnostics |

---

## 2. Chapter-by-chapter

### 0. Bayesian workflow — the frame

[`bayesian-workflow.md`](bayesian-workflow.md) introduces the book's tangled
loop and reads it against the existing model. It is short enough to read first
and returns at the end to the stages that are still unimplemented: R̂, ESS,
prior/posterior predictive simulators, and LOO.

### 1. Metropolis core — the hands-on chapter

[`metropolis-tutorial.md`](metropolis-tutorial.md) walks from the normal-mean
model in `BayesDensity.lean` through the exact `step` in
`MetropolisSolver.lean`, the log-space coin flip, the shape of `runChain`, and
the machine-checked normalizing-constant cancellation. It closes with an
honest ledger of what is proved and what is only explained.

Key invariant established here:

```text
Δ = logU(θ') − logU(θ) = log posterior(θ') − log posterior(θ).
```

`Z` never appears, and `MetropolisProofs.lean` proves why.

### 2. The sampler zoo — computation diagnosis in action

[`metropolis-samplers.md`](metropolis-samplers.md) answers "if Metropolis
works, why are there other samplers?" by asking what a workflow diagnostic
would recommend: exact conditionals (Gibbs), no step-size tuning (slice),
uphill drift (MALA), or long energy-preserving trajectories (HMC/NUTS). It
also explains why importance sampling and SMC are *not* `Solver`s.

### 3. Entropy and KL — the information lens

[`entropy-and-kl.md`](entropy-and-kl.md) develops surprise → entropy →
cross-entropy → KL, then connects KL back to the log densities the sampler
already uses. The executable lab is
[`lean/Brane/MetropolisDivergence.lean`](../lean/Brane/MetropolisDivergence.lean).

### 4. Wasserstein — the geometric lens

[`wasserstein.md`](wasserstein.md) develops couplings, transport plans, the
1-D CDF formula, and Gaussian closed forms. Its main corrective lesson is that
Wasserstein is **not** a special case of KL; the two answer different workflow
questions about the same fitted distributions.

### 5. Langevin dynamics — the implemented upgrade

[`langevin-dynamics.md`](langevin-dynamics.md) and
[`lean/Brane/Langevin.lean`](../lean/Brane/Langevin.lean) implement MALA and
HMC against the same interface. This is the concrete answer when Chapter 1's
random walk mixes too slowly.

### 6. Planned — diagnostics and beyond

The next workflow boxes to build, in order of usefulness:

1. trace plots, running means, and multiple chains;
2. split-R̂ and ESS/ACT against the `Array (Array Float)` returned by `runChain`;
3. prior/posterior predictive simulators using `randNormal`;
4. importance sampling and SMC as *different runners*, reusing `Model`.

---

## 3. Proven vs. declared

| Item | Status |
|---|---|
| Metropolis step and chain loop | implemented, executable |
| Bayes equation `exp(logU)/Z` with grid `Z` | implemented, executable (`bayes-density`) |
| normalizing-constant cancellation | proved in `MetropolisProofs.lean`, no `sorry` |
| finite entropy, KL, JS, 1-D Wasserstein | proved in `Brane.Info`, no `sorry` |
| OU variance fixed point | proved in `Brane.Langevin`, no `sorry` |
| MCMC detailed balance / stationarity | explained, not formalized |
| R̂, ESS, predictive checks, LOO | planned |

---

## 4. Running the code

```bash
cd lean
lake build
lake exe bayes-density                         # Bayes equation in code
lake exe metropolis                            # Ch. 1 chain
lake exe divergence                            # Ch. 3–4 numerical lab
lake env lean Brane/MetropolisProofs.lean      # Ch. 1 §4 proof chain
lake env lean Brane/Langevin.lean              # Ch. 5 solvers
```

The RNG is deterministically seeded with `StdGen.mk 12345 67890`, so outputs
can be checked byte for byte. That is useful for exercises, but remember that
a single seed is not a convergence diagnostic.

---

## 5. File map

```text
docs/
├── bayesian-workflow.md      the loop, read through the existing code
├── metropolis.md             short project overview
├── metropolis-project.md     repository layout and build notes
├── metropolis-index.md       this file
├── metropolis-tutorial.md    Ch. 1: model, step, chain, proofs
├── metropolis-samplers.md    Ch. 2: sampler zoo as computation diagnosis
├── langevin-dynamics.md      Ch. 5: MALA and HMC
├── entropy-and-kl.md         Ch. 3
├── wasserstein.md            Ch. 4
└── figures/                  Ch. 1 figures + make_figs.py

lean/Brane/
├── MetropolisSolver.lean     Model, StepResult, Solver, runChain, metropolis
├── BayesDensity.lean         concrete model + Bayes equation in code
├── BayesDensityMain.lean     prints logU, exp(logU), Z grid, U/Z
├── MetropolisMain.lean       metropolis executable
├── MetropolisProofs.lean     normalizing-constant cancellation
├── MetropolisDivergence.lean entropy/KL/Wasserstein lab
├── Langevin.lean             MALA, HMC, OU variance fixed point
└── InformationTheory.lean    finite entropy/KL/JS/Wasserstein theorems
```

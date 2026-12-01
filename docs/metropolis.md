# 🎲 metropolis — probabilistic programming in Lean 4

Metropolis–Hastings MCMC with a generic solver architecture, plus
machine-checked proofs of the core invariants. ✨ Topic project in the
[Brane](../README.md) math exploration repo.

The learning chapters live in `docs/`; the runnable Lean code lives in the
main `lean/Brane/` package (so it can share the Mathlib toolchain).

## 🗂️ Layout

```text
docs/
├── metropolis-index.md        The learning plan — start here
├── metropolis-tutorial.md     Ch. 1: Metropolis core, log-space, chain anatomy, proofs
├── metropolis-samplers.md     Ch. 2: the sampler zoo (Gibbs, slice, MALA, HMC, NUTS, …)
├── entropy-and-kl.md          Ch. 3: entropy, cross-entropy, KL divergence
├── wasserstein.md             Ch. 4: optimal transport, and why it is not KL
├── metropolis-project.md      Short project overview
└── figures/                   Ch. 1 figures + make_figs.py

lean/Brane/
├── MetropolisSolver.lean      Model (unnormalized log-density), generic Solver,
│                              RNG helpers, runChain, metropolis
├── MetropolisMain.lean        A concrete model (μ ~ N(0,5), 50 obs from N(3,1))
│                              + the `metropolis` executable
├── MetropolisDivergence.lean  Entropy / KL / Wasserstein numerical lab (Ch. 3–4)
│                              + the `divergence` executable
├── MetropolisProofs.lean      Lean proof that the normalizing constant cancels
└── InformationTheory.lean     Entropy, KL, Jensen–Shannon, 1-D Wasserstein
```

The formal entropy/KL/Wasserstein statements live in
[`../lean/Brane/InformationTheory.lean`](../lean/Brane/InformationTheory.lean),
because they need `Real.log`.

## 🏗️ Build & run

From the repository root:

```bash
cd lean
lake build
lake exe metropolis                         # 👉 run the sampler (deterministic)
lake exe divergence                         # 👉 entropy/KL/Wasserstein lab
lake env lean Brane/MetropolisProofs.lean   # ✅ check the proofs (no `sorry`)
```

Expected (seeded, so exact):

```text
true μ = 3.0
posterior mean = 3.097873
posterior std  = 0.140863
acceptance rate = 0.473000
num samples = 5000
```

## 🎓 Learning track

Read [`metropolis-index.md`](metropolis-index.md) first — it maps
the chapters (🧱 Metropolis core → 🦓 sampler zoo → 📊 entropy/KL →
🚚 Wasserstein → 🔧 second solver → 🔬 diagnostics → 🚀 beyond MCMC).
Chapter 1 lives in [`metropolis-tutorial.md`](metropolis-tutorial.md), Chapter 2 in
[`metropolis-samplers.md`](metropolis-samplers.md), Chapters 3–4 in
[`entropy-and-kl.md`](entropy-and-kl.md) and
[`wasserstein.md`](wasserstein.md).

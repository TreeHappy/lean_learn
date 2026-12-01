# 🎲 metropolis — probabilistic programming in Lean 4

Metropolis–Hastings MCMC with a generic solver architecture, plus
machine-checked proofs of the core invariants. ✨ Topic project in the
[Brane](../../README.md) math exploration repo.

## 🗂️ Layout

```
📄 Solver.lean           Model (unnormalized log-density), generic Solver
                         architecture, RNG helpers, runChain, metropolis
📄 Main.lean             A concrete model (μ ~ N(0,5), 50 obs from N(3,1)) + executable
📄 Divergence.lean       Entropy / KL / Wasserstein numerical lab (Ch. 3–4)
📁 learn-metropolis/     The learning folder — start here: index.md
 ├ 📖 TUTORIAL.md        Ch. 1: Metropolis core, log-space, chain anatomy, proofs
 ├ 🦓 SAMPLERS.md        Ch. 2: the sampler zoo (Gibbs, slice, MALA, HMC, NUTS, …)
 ├ 📊 03-entropy-and-kl.md   Ch. 3: entropy, cross-entropy, KL divergence
 ├ 🚚 04-wasserstein.md      Ch. 4: optimal transport, and why it is not KL
 ├ 🧾 Proofs.lean        Lean proof that the normalizing constant cancels
 └ 🖼️ images/            Figures + make_figs.py
```

The formal entropy/KL/Wasserstein statements live in the main Mathlib package,
[`../../lean/Brane/InformationTheory.lean`](../../lean/Brane/InformationTheory.lean),
because they need `Real.log`.

## 🏗️ Build & run

```bash
lake build
lake exe metropolis                         # 👉 run the sampler (deterministic)
lake exe divergence                         # 👉 entropy/KL/Wasserstein lab
lake env lean learn-metropolis/Proofs.lean  # ✅ check the proofs (no `sorry`)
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

Read [`learn-metropolis/index.md`](learn-metropolis/index.md) first — it maps
the chapters (🧱 Metropolis core → 🦓 sampler zoo → 📊 entropy/KL →
🚚 Wasserstein → 🔧 second solver → 🔬 diagnostics → 🚀 beyond MCMC).
Chapter 1 lives in [`TUTORIAL.md`](learn-metropolis/TUTORIAL.md), Chapter 2 in
[`SAMPLERS.md`](learn-metropolis/SAMPLERS.md), Chapters 3–4 in
[`03-entropy-and-kl.md`](learn-metropolis/03-entropy-and-kl.md) and
[`04-wasserstein.md`](learn-metropolis/04-wasserstein.md).

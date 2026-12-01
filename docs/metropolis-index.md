# 🎲 Metropolis → Samplers in Lean 4 — the learning plan

Welcome to the learning track for this project. The chapters live in `docs/`;
the runnable code lives in the main `lean/Brane/` package:
`MetropolisSolver.lean` (generic solver architecture + Metropolis) and
`MetropolisMain.lean` (a concrete Bayesian model).

## 🧭 How the chapters fit together

```mermaid
flowchart LR
    C1["Ch. 1 — Metropolis core<br/>(metropolis-tutorial.md)"] --> C2["Ch. 2 — The sampler zoo<br/>(metropolis-samplers.md)"]
    C2 --> C3["Ch. 3 — Entropy & KL<br/>(entropy-and-kl.md)"]
    C3 --> C4["Ch. 4 — Wasserstein<br/>(wasserstein.md)"]
    C4 --> C5["Ch. 5 — Adding a second solver<br/>(planned: hands-on code)"]
    C5 --> C6["Ch. 6 — Diagnosing chains<br/>(planned: R-hat, ESS, ACT)"]
    C6 --> C7["Ch. 7 — Beyond MCMC<br/>(planned: importance, SMC, VI)"]
```

Each chapter has its own markdown file and builds on the previous one. Every
time a chapter introduces a new sampler, the goal is: **same `Model`, same
`Solver` interface, same `runChain` loop** — only the `step` changes. That is
the theme of the whole course.

---

## 1️⃣ Chapter 1 — Metropolis core ([metropolis-tutorial.md](metropolis-tutorial.md)) ✅ done

What one MCMC sampler is, and *why it is allowed to work*:

| § | Content |
|---|---------|
| §1–§3 | The model (`logPosterior`), the random helpers, one Metropolis `step`, the `runChain` loop |
| §4 | **Why log-posterior** (underflow, monotonicity) and **how the log-space coin flip** works (`log u < Δ ≡ u < exp Δ`) |
| §4.4 | How the chain is *built*: state tuple, burn-in at collection, `termination_by` replacing for-loops; variants (init / proposal / collection) |
| §4.5 | A glimpse of the professional state of the art (adaptive σ, multiple chains, R̂/ESS, Gibbs/MALA/HMC/NUTS, reparameterization) |
| §5 | The **Lean proofs** that the normalizing constant cancels: `diff_shift_rat` → `posterior_diff_rat` → `decision_shift_rat`, with a Mermaid proof-chain diagram |
| §6–§9 | Exercises, Lean pitfalls, next steps, file map |

Key invariant established in Ch. 1 (proved in `MetropolisProofs.lean`):
$\Delta = \log U(\theta') - \log U(\theta)$ is all the sampler ever needs —
$Z$ never computed.

## 2️⃣ Chapter 2 — The sampler zoo ([metropolis-samplers.md](metropolis-samplers.md)) ✅ done (survey)

The landscape question: *if Metropolis works, why is there any other sampler?*
and *what makes each one "better"?*

Planned outline:
1. **The three knobs** every MCMC sampler tweaks — proposal shape, whose
   density derivatives it may touch, and how far it moves per accept.
2. **Direct samplers** — Gibbs sampling (exact conditionals), slice sampling;
   when "exact inside one coordinate" beats random walking.
3. **Gradient-based samplers** — Metropolis-adjusted Langevin (MALA), HMC,
   NUTS: what trading gradients buys you (dimension scaling, far moves,
   fewer autocorrelated samples) and what they cost (differentiability).
4. **Beyond pointwise samplers** — importance sampling, rejection sampling,
   sequential Monte Carlo: not chains at all, and when chains are the wrong
   tool.
5. **Comparison table** — dimension sensitivity, need for gradients, tuning
   burden, ESS-per-iteration, and how each one plugs into our `Solver`
   interface.

## 3️⃣ Chapter 3 — Entropy and KL divergence ([entropy-and-kl.md](entropy-and-kl.md)) ✅ done

The information-theoretic half of the story:

| § | Content |
|---|---------|
| §3.1–§3.2 | Distributions, surprise, Shannon entropy, and the maximum-entropy principle |
| §3.3 | Cross-entropy: the average cost of using the wrong model |
| §3.4 | KL divergence, the entropy bridge `D(p‖q) = H(p,q) − H(p)`, Gibbs' inequality, asymmetry, triangle failure, infinite support mismatch, local chi-square approximation |
| §3.5 | Where KL appears: maximum likelihood, variational inference, Jensen–Shannon, and how it relates to Metropolis' normalizing-constant cancellation |
| §3.6–§3.7 | The Lean proofs in `Brane.InformationTheory`, the executable `MetropolisDivergence.lean`, and exercises |

## 4️⃣ Chapter 4 — Wasserstein distance ([wasserstein.md](wasserstein.md)) ✅ done

The geometric half, including the correction to a common misconception:

| § | Content |
|---|---------|
| §4.1–§4.2 | Couplings, transport plans, earth-mover intuition, and three failures of KL as a geometric distance |
| §4.3 | Why `W_p` is a genuine metric; the Kantorovich–Rubinstein dual view |
| §4.4 | The 1-D CDF/quantile formula, with worked examples |
| §4.5 | Closed forms for Gaussians, and a KL-vs-`W₂` comparison table |
| §4.6 | **Wasserstein is not a special case of KL** — the differences, Pinsker/Talagrand inequalities, and the one genuine special case (`W₁ = TV` for the discrete metric) |
| §4.7–§4.9 | Choosing between them, the Lean 1-D formalisation, and exercises |

## 5️⃣ Chapter 5 + 🚧 — hands-on planned chapters
- **Ch. 5: Second solver** — implement Gibbs (then MALA) against the `Solver`
  interface and measure them on the same model.
- **Ch. 6: Diagnosing chains** — implement R̂ and ESS/closest-match ACT in
  Lean, run them on the Ch. 5 solvers.
- **Ch. 7: Beyond MCMC** — importance/SMC sketches and where they genuinely
  outperform all MCMC (model comparison, evidence, streaming data).

---

## 🏃 Running the code

```bash
cd lean
lake build
lake exe metropolis                            # the sampler of Ch. 1
lake exe divergence                            # entropy/KL/Wasserstein lab (Ch. 3–4)
lake env lean Brane/MetropolisProofs.lean     # the proofs of Ch. 1 §5
```

The formal entropy/KL/Wasserstein statements live in the same Mathlib package
because they need `Real.log`:

```bash
lake env lean Brane/InformationTheory.lean
```

The RNG is deterministically seeded (`StdGen.mk 12345 67890`) so you always
see the same numbers — great for verifying exercises by exact output match.

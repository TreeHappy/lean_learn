# The Sampler Zoo — Computation Diagnosis in Action

Chapter 1 ([`metropolis-tutorial.md`](metropolis-tutorial.md)) built one
sampler: coordinate-wise random-walk Metropolis. It is correct and easy, but a
[Bayesian workflow](bayesian-workflow.md) does not stop at "correct". Once the
computation diagnostics say "the chain mixes too slowly", the natural question
is: *which other `step` should replace it?*

This chapter answers that question by surveying the samplers the workflow can
choose from, then pointing to the ones actually implemented in the repository.
Everything below is tied to the interface in
[`lean/Brane/MetropolisSolver.lean`](../lean/Brane/MetropolisSolver.lean):

```lean
structure Solver where
  name : String
  step : Model → Array Float → StdGen → StepResult
```

`runChain` never inspects `name`, so choosing a sampler is literally choosing a
`Solver` value.

> [!NOTE]
> **The one-sentence version.** Samplers differ in how they propose the next
> state; correctness comes from the acceptance rule that repairs the proposal,
> and quality comes from how far the chain can move before being repaired.

---

## 1. The three knobs every chain sampler tunes

| Knob | Random-walk Metropolis | What changing it buys | What it costs |
|---|---|---|---|
| **Proposal shape** | `θᵢ + N(0,σ²)`, one coordinate | drifted or exact proposals move further per accepted step | more math or gradient calls |
| **Derivatives** | none; only `model θ` values | `∇ log π` points uphill; HMC follows level sets | model must be differentiable |
| **Conditionals** | none | exact full conditionals remove rejections | must derive one draw per coordinate |

Two workflow warnings stay in force:

1. **A better sampler fixes computation, not the model.** If the posterior
   predictive check in [`bayesian-workflow.md`](bayesian-workflow.md) §8 fails,
   changing from Metropolis to HMC will not help.
2. **All valid MCMC targets the same posterior.** They differ in mixing speed,
   tuning burden and cost per step, not in correctness. Autocorrelation and ESS
   are the measures that matter.

---

## 2. Direct samplers — replacing the coin flip

### 2.1 Gibbs sampling

If each full conditional $p(\theta_i\mid\theta_{-i},y)$ can be sampled
exactly, cycle through coordinates with no proposal and no rejection. For the
normal-mean model in `BayesDensity.lean`, the conditional of `μ` is normal in
closed form, so Gibbs is available.

**Why nice.** No step-size tuning and no rejects.

**Why not always.** Most models have no conjugate conditionals; then one gets
"Metropolis within Gibbs", which is the old tuning problem with extra nesting.
Strongly correlated coordinates also crawl: a coordinate-wise Gibbs chain
follows a diagonal ridge one tiny axis-aligned step at a time, where HMC can
slide along it.

### 2.2 Slice sampling

Draw a height below the density, bracket the slice
$\{\theta : \log\pi(\theta)\ge \log y\}$, then sample uniformly inside it. The
interval adapts to local scale, so there is no `σ` to tune, and it can grow
across valleys a random walk would miss. The stepping-out and shrinkage
bookkeeping is more code than one Metropolis step, and coordinate-wise slice
sampling inherits the correlation problem.

Neither Gibbs nor slice is implemented here; both would be a `Solver` if they
were.

---

## 3. Gradient samplers — the implemented upgrade

The log posterior defines a landscape and `∇ log π(θ)` points uphill.
Random-walk Metropolis explores it like a drunkard; gradient samplers carry a
compass. The repository implements two of them in
[`lean/Brane/Langevin.lean`](../lean/Brane/Langevin.lean), and the theory is in
[`langevin-dynamics.md`](langevin-dynamics.md).

### 3.1 MALA — one drifted Gaussian step

The proposal is one Euler–Maruyama step of the Langevin SDE:

```math
\theta' = \theta + h\,\nabla\log\pi(\theta) + \sqrt{2h}\,\xi,
\qquad \xi\sim N(0,I).
```

In Lean:

```lean
def malaProposal (h : Float) (grad : GradModel) (θ ξ : Array Float) : Array Float :=
  addVec (addVec θ (scale h (grad θ))) (scale (Float.sqrt (2 * h)) ξ)
```

The proposal mean depends on the current state, so it is **not symmetric**.
Metropolis–Hastings needs the correction

```math
\log\frac{q(\theta\mid\theta')}{q(\theta'\mid\theta)}
= \frac{\|\theta'-\theta-h\nabla\log\pi(\theta)\|^2
      - \|\theta-\theta'-h\nabla\log\pi(\theta')\|^2}{4h},
```

implemented as `Brane.Langevin.logProposalRatio`. The solver is

```lean
def mala (h : Float) (grad : GradModel) : Solver
```

with the same `step` signature as `metropolis`.

**Workflow use.** When acceptance is fine but ESS per iteration is low because
the random walk is diffusing slowly, MALA's drift takes larger uphill-informed
steps. It still needs a small `h` for a good acceptance rate.

### 3.2 HMC — long energy-preserving trajectories

Add a fresh momentum $p\sim N(0,I)$ and define

```math
H(\theta,p) = -\log\pi(\theta) + \tfrac12\|p\|^2 .
```

The force is `∇ log π`, and the leapfrog step is

```lean
def leapfrog (h : Float) (grad : GradModel) (θ p : Array Float) :
    Array Float × Array Float :=
  let p₁ := addVec p (scale (h / 2) (grad θ))
  let θ' := addVec θ (scale h p₁)
  let p' := addVec p₁ (scale (h / 2) (grad θ'))
  (θ', p')
```

This is the array version of
`Brane.Ham.stormerVerlet` in
[`lean/Brane/Hamiltonian.lean`](../lean/Brane/Hamiltonian.lean): symplectic
integrators preserve phase-space area and nearly conserve energy, so a long
trajectory still ends near the same energy shell. After `L` leapfrog steps,
accept with

```math
\alpha = \min\bigl(1,\exp(H_{\mathrm{old}}-H_{\mathrm{new}})\bigr).
```

The solver is `Brane.Langevin.hmc h L grad`.

**Workflow use.** This is the answer when the posterior is smooth and
moderate-to-high dimensional and random walk / MALA mix too slowly. The cost is
a gradient of the log posterior and two knobs (`h`, `L`).

### 3.3 NUTS

NUTS automates the trajectory length `L` with a no-U-turn criterion and tunes
`h` during warm-up. It is the default in Stan and PyMC, but it is not
implemented here: it needs recursive tree building and is the natural final
milestone after fixed-`L` HMC.

---

## 4. Beyond chains — different animals

These methods are not `Solver`s because they are not Markov chains. They solve
problems MCMC cannot, so they belong in the workflow picture.

| Method | Idea | Uniquely good at | Main trap |
|---|---|---|---|
| importance sampling | draw from `q`, weight by $p/q$ | evidence `Z`, parallelism, streaming | weights degenerate in high dimension |
| rejection sampling | accept with probability $p/(Mq)$ | i.i.d. exact draws, no burn-in | needs a known bound `M` |
| SMC | reweight, resample and move particles | model comparison, streaming, annealing | particle collapse |

This connects directly to `MetropolisProofs.lean`: MCMC deliberately avoids
computing $Z$, so if the workflow asks for evidence or predictive comparison,
one needs a different runner. Chapters 3–4
([`entropy-and-kl.md`](entropy-and-kl.md), [`wasserstein.md`](wasserstein.md))
give two ways to compare distributions from samples, but not full LOO/WAIC.

---

## 5. What to pick, by workflow symptom

| Diagnostic symptom | Natural response | Fit with our code |
|---|---|---|
| one-dimensional, no gradient, acceptance near `0.44` | keep random-walk Metropolis | `metropolis σ` |
| acceptance too low / too high | tune `σ`; then reconsider | change `metropolis 0.3` in `MetropolisMain.lean` |
| conjugate conditional available | Gibbs | would be a new `Solver` |
| want no proposal tuning in 1–5 dimensions | slice | would be a new `Solver` |
| low ESS per step, gradient available | MALA | implemented: `mala h grad` |
| high dimension, smooth posterior, long autocorrelation | HMC / NUTS | HMC implemented; NUTS planned |
| need `Z`, streaming, or parallelism | importance / SMC | different runner, not a `Solver` |

Rules of thumb are only rules of thumb: dimension, curvature, gradient cost
and tuning budget all matter. The workflow loop, not the table, makes the
final decision.

---

## 6. Comparison table

| | Metropolis | Gibbs | Slice | MALA | HMC | NUTS | Importance | SMC |
|---|---|---|---|---|---|---|---|---|
| gradients | no | no | no | yes | yes | yes | no | optional |
| tuning | `σ` | none | none | `h` | `h`,`L` | auto | good `q` | particles, schedule |
| acceptance | ~0.44 (1-D) | none | none | ~0.57 (opt.) | ~1 | ~1 | n/a | n/a |
| dimension scaling | poor | correlated | correlated | $\sim O(d^{1/3})$ | $\sim O(d^{1/2})$ | $\sim O(d^{1/2})$ | collapses | task-dependent |
| our `Solver` fit | yes | yes | yes | yes | yes | harder | no | runner of runners |
| implemented here | yes | no | no | yes | yes | no | no | no |

---

## 7. Proven vs. declared

| Claim | Status | Where |
|---|---|---|
| `Solver` has one `step` and `runChain` is solver-agnostic | implemented | `MetropolisSolver.lean` |
| random-walk Metropolis step | implemented | `metropolis` |
| MALA proposal and Hastings correction | implemented | `mala`, `logProposalRatio` |
| HMC leapfrog and energy acceptance | implemented | `hmc`, `leapfrog` |
| normalizing constant cancels | **proved** | `MetropolisProofs.lean` |
| OU variance fixed point | **proved** | `ouVariance_fixed` |
| Gaussian proposal ratio formula | implemented, not proved at measure level | `logProposalRatio` |
| stationarity / ergodicity of MALA and HMC | explained | not formalized |
| NUTS, Gibbs, slice, importance, SMC | surveyed | not implemented |

---

## 8. Cheat sheet: concept ↔ Lean name

| Concept | Lean name | File |
|---|---|---|
| shared interface | `Solver`, `StepFn`, `StepResult` | `MetropolisSolver.lean` |
| baseline sampler | `metropolis` | `MetropolisSolver.lean` |
| informed drift proposal | `malaProposal`, `logProposalRatio` | `Langevin.lean` |
| MALA solver | `mala` | `Langevin.lean` |
| energy and leapfrog | `hamiltonianEnergy`, `leapfrog` | `Langevin.lean` |
| HMC solver | `hmc` | `Langevin.lean` |
| geometric reason HMC works | `stormerVerlet`, `harmonicVerlet_det` | `Hamiltonian.lean` |
| distribution comparisons | `kl`, `wasserstein1` | `InformationTheory.lean`, `MetropolisDivergence.lean` |

---

## References

* The loop this chapter serves: [`bayesian-workflow.md`](bayesian-workflow.md).
* Hands-on baseline: [`metropolis-tutorial.md`](metropolis-tutorial.md).
* Implemented gradient samplers: [`langevin-dynamics.md`](langevin-dynamics.md).
* Geometry behind HMC: [`hamiltonian-mechanics.md`](hamiltonian-mechanics.md).
* A. Gelman, A. Vehtari et al.,
  [*Bayesian Workflow*](https://avehtari.github.io/Bayesian-Workflow/),
  especially the chapters on computational diagnostics and model comparison.

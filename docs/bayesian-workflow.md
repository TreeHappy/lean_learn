# Bayesian Workflow, Read Through the Metropolis Code

A Bayesian analysis is not a single call to a sampler. The
[Bayesian Workflow book](https://avehtari.github.io/Bayesian-Workflow/) and its
companion paper
[*Bayesian Workflow*](https://arxiv.org/abs/2011.01808) describe a **tangled,
iterative loop**: write a model, simulate from it before seeing data, fit it,
diagnose the computation, check whether the fitted model reproduces the data,
compare or expand it, and start again. The loop matters more than any one step:
a posterior mean is only trustworthy if the computation that produced it and
the model that defined it have both survived checking.

This chapter reads that loop using the code that already exists in the
repository. You only need conditional probability, sums and logs, and the idea
of drawing a random number. Everything below cites real Lean definitions from:

* [`lean/Brane/MetropolisSolver.lean`](../lean/Brane/MetropolisSolver.lean) —
  the `Model` / `Solver` interface, the RNG helpers, `runChain`, and
  random-walk Metropolis;
* [`lean/Brane/MetropolisMain.lean`](../lean/Brane/MetropolisMain.lean) — one
  concrete Bayesian model and its executable;
* [`lean/Brane/MetropolisProofs.lean`](../lean/Brane/MetropolisProofs.lean) —
  the proof that the normalizing constant cancels;
* [`lean/Brane/Langevin.lean`](../lean/Brane/Langevin.lean) — MALA and HMC as
  alternative `Solver`s.

The step-by-step sampler tutorial is
[`metropolis-tutorial.md`](metropolis-tutorial.md); the map of the whole
learning track is [`metropolis-index.md`](metropolis-index.md).

> [!NOTE]
> **The one-sentence version.** Bayesian workflow asks two separate questions:
> *did the computation work?* and *is the model any good?* The Metropolis code
> answers a third, narrower question — how to take one valid step when only
> the unnormalized log posterior is available.

---

## 1. The loop, and where the code sits in it

```mermaid
flowchart TD
    A["1. State a generative model<br/>p(y | θ) p(θ)"] --> B["2. Prior predictive check<br/>simulate y before fitting"]
    B --> C["3. Compute the posterior<br/>Model → Solver → runChain"]
    C --> D["4. Diagnose the computation<br/>trace, acceptance, R̂/ESS, divergences"]
    D -- "bad" --> C
    D -- "ok" --> E["5. Posterior predictive check<br/>simulate y_rep and compare with y"]
    E -- "bad" --> A
    E -- "ok" --> F["6. Compare / expand models"]
    F --> A
    F --> G["7. Report with uncertainty"]
```

The repository currently implements the box in the middle and one of the
diagnostics. The other boxes are explained and turned into exercises, with the
exact Lean hooks they would use. That separation is deliberate: the code should
be honest about what it proves, and the workflow should be honest about what a
sampler alone cannot tell you.

| Workflow stage | Existing code | Still to build |
|---|---|---|
| generative model | `Model`, `data`, `model` | prior-predictive draw helper |
| posterior computation | `metropolis`, `mala`, `hmc`, `runChain` | adaptive tuning |
| computation diagnosis | `runChainDetailed` (acceptance count) | R̂, ESS, trace plots, divergence counts |
| posterior checking | posterior samples from `runChain` | `y_rep` simulator and test statistics |
| comparison / expansion | KL and Wasserstein labs | LOO/WAIC, importance sampling, SMC |

---

## 2. Stage 1 — the model is a log density

The concrete problem in `MetropolisMain.lean` is the smallest useful Bayesian
model: 50 observations `x_i` from a normal distribution with unknown mean `μ`
and known variance `1`, with a `N(0, 25)` prior on `μ`.

> [!NOTE]
> **Definition (`Model`).** The model type is an abbreviation for a function
> from a parameter array to a number:
>
> ```lean
> abbrev Model := Array Float → Float
> ```
>
> The number is the **unnormalized log posterior** `logU(θ)`: higher means more
> plausible. It is not a probability and it is not normalized. `MetropolisMain.lean`
> supplies the instance:
>
> ```lean
> def model : Model := fun θ =>
>   let μ := θ[0]!
>   let prior := -(μ * μ) / (2.0 * 25.0)
>   let ll := data.foldl (fun acc x => acc - 0.5 * (x - μ) * (x - μ)) 0.0
>   prior + ll
> ```

Reading the code against Bayes' theorem:

```math
p(\mu \mid x) = \frac{p(x \mid \mu)\,p(\mu)}
                     {\int p(x \mid \mu')p(\mu')\,d\mu'}
             = \frac{\exp(\texttt{model}(\mu))}{Z}.
```

The three pieces line up as follows.

| Bayes term | Mathematics | Lean expression |
|---|---|---|
| prior | $\log p(\mu) = -\mu^2/(2\cdot 25)$ | `prior` |
| likelihood | $\log p(x\mid\mu) = -\tfrac12\sum_i(x_i-\mu)^2$ | `ll`, a `foldl` over `data` |
| unnormalized log posterior | $\log U(\mu)=\log p(x\mid\mu)+\log p(\mu)$ | `prior + ll` |
| evidence | $Z=\int U(\mu)\,d\mu$ | never computed |

The Gaussian normalizing constant $-\tfrac{50}{2}\log(2\pi)$ is missing from
`ll`. That is not a mistake: it is independent of `μ`, so it cancels from every
Metropolis difference. This is the first workflow lesson in miniature — **drop
constants early, but know why you are allowed to**.

---

## 3. Stage 2 — prior predictive checking

Before fitting, ask whether the model can produce data that look remotely like
the data you actually observed. Simulate from the **prior predictive**
distribution:

```math
\mu_{\text{true}} \sim N(0,25), \qquad x_i \sim N(\mu_{\text{true}},1),
```

then compare the simulated `x_i` with `data` (range, mean, spread, plausible
outliers). If simulated datasets never look like the real one, no sampler can
rescue the model.

The repository has the raw ingredient but no dedicated helper yet:

```lean
def randNormal (g : StdGen) : Float × StdGen :=
  let (u1, g) := randFloat g
  let (u2, g) := randFloat g
  let u1 := if u1 == 0.0 then 0.000001 else u1
  let r := Float.sqrt (-2.0 * Float.log u1)
  let θ := 2.0 * 3.141592653589793 * u2
  (r * Float.cos θ, g)
```

`Brane.Langevin.randNormalVec` applies this one coordinate at a time to an
`Array Float`. A prior-predictive draw would therefore be `μ = 5·z₀` followed
by `x_i = μ + z_i` for fresh standard normals `z_i`. This is an exercise, not a
declaration in the code — see §9.

> [!WARNING]
> **Do not confuse the two predictive distributions.** The prior predictive
> draws parameters from `p(θ)`; the posterior predictive (§7) draws them from
> `p(θ | y)`. The first checks the *model before data*; the second checks the
> *fitted model after data*.

---

## 4. Stage 3 — why MCMC can ignore `Z`

The posterior is normalized by an integral `Z` we cannot evaluate. Metropolis
does not need it because the accept/reject decision depends only on a
difference:

```math
\Delta = \log p(\theta' \mid y) - \log p(\theta \mid y)
       = \bigl(\log U(\theta') - \log Z\bigr)
         - \bigl(\log U(\theta) - \log Z\bigr)
       = \log U(\theta') - \log U(\theta).
```

At the density level the same cancellation is

```math
\frac{p(\theta' \mid y)}{p(\theta \mid y)}
= \frac{U(\theta')/Z}{U(\theta)/Z}
= \frac{U(\theta')}{U(\theta)} \quad (Z \neq 0).
```

`MetropolisProofs.lean` proves this algebraically over `Rat` (exact rational
numbers, chosen so the equalities are exact and the file stays in core Lean):

| Theorem | Statement in words |
|---|---|
| `diff_shift_rat` | adding the same constant to two values does not change their difference |
| `posterior_diff_rat` | subtracting `log Z` from both log densities does not change their difference |
| `accept_prob_shift_rat` | an acceptance probability that is a function of `Δ` is unchanged |
| `decision_shift_rat` | any Boolean accept/reject decision based on `Δ` is unchanged |
| `ratio_rat` | the common factor `Z` cancels in a density ratio |

The proof chain is therefore

```text
diff_shift_rat → posterior_diff_rat → accept_prob_shift_rat
                                    → decision_shift_rat
ratio_rat  (same cancellation, non-log form)
```

and the sampler in `MetropolisSolver.lean` is licensed to call `model θ`
directly. The `#print axioms` lines at the end of the file confirm the proofs
use only Lean's standard kernel axioms; there is no `sorry`.

> [!IMPORTANT]
> **What this proof does *not* say.** It proves the algebra of normalization,
> not that the resulting Markov chain has the posterior as its stationary
> distribution. Stationarity comes from detailed balance of the proposal plus
> acceptance rule; that argument is explained below but not formalized here.

---

## 5. Stage 3 (continued) — the computation engine

The interface is three small definitions. Everything that follows is in
`MetropolisSolver.lean`.

> [!NOTE]
> **Definition (`StepResult` and `StepFn`).** One move returns the next state,
> the advanced generator, and whether the move was accepted:
>
> ```lean
> structure StepResult where
>   params   : Array Float
>   gen      : StdGen
>   accepted : Bool
>
> abbrev StepFn := Model → Array Float → StdGen → StepResult
> ```

> [!NOTE]
> **Definition (`Solver`).** A sampler is a name plus a `step` function:
>
> ```lean
> structure Solver where
>   name : String
>   step : StepFn
> ```
>
> This is the seam the workflow uses. When computation diagnosis says
> "random-walk Metropolis mixes too slowly", we replace `step` — with
> `Brane.Langevin.mala` or `Brane.Langevin.hmc` — and leave the model and the
> runner alone.

> [!NOTE]
> **Definition (`runChain`).** The runner iterates any solver and discards
> burn-in at collection time:
>
> ```lean
> def runChain (solver : Solver) (model : Model) (init : Array Float)
>     (nBurn nSamples : Nat) (gen : StdGen) : Array (Array Float) × StdGen :=
>   let rec loop (k : Nat) (θ : Array Float) (g : StdGen)
>       (acc : Array (Array Float)) : Array (Array Float) × StdGen :=
>     if k = 0 then (acc, g)
>     else
>       let r := solver.step model θ g
>       let acc := if k ≤ nSamples then acc.push r.params else acc
>       loop (k - 1) r.params r.gen acc
>     termination_by k
>   loop (nBurn + nSamples) init gen #[]
> ```

The state is exactly `(θ, StdGen)`: no hidden global randomness, no hidden
current position. `runChainDetailed` adds one accumulator for accepted moves,
leaving the transition loop unchanged — a good example of separating
diagnostics from inference.

---

## 6. One Metropolis step, line by line

Here is the whole proposal mechanism from `MetropolisSolver.lean`:

```lean
def metropolis (σ : Float) : Solver := {
  name := "metropolis"
  step := fun model θ gen =>
    let n := θ.size
    if n == 0 then { params := θ, gen, accepted := false }
    else
      let (iNat, gen) := randNat gen 0 (n - 1)
      let (eps, gen) := randNormal gen
      let θ' := θ.set! iNat (θ[iNat]! + eps * σ)
      let logp  := model θ
      let logp' := model θ'
      let (u, gen) := randFloat gen
      let u := if u == 0.0 then 0.000001 else u
      let accept := Float.log u < (logp' - logp)
      if accept then { params := θ', gen, accepted := true }
      else            { params := θ,  gen, accepted := false }
}
```

### 6.1 The proposal is symmetric

Pick a coordinate uniformly with `randNat`, then add a normal increment with
standard deviation `σ`. The reverse move has the same probability: the
coordinate choice is uniform and the normal is symmetric about zero. Hence the
Hastings ratio `q(θ|θ') / q(θ'|θ)` is `1` and only the posterior ratio remains.
This is where the sampler zoo in [`metropolis-samplers.md`](metropolis-samplers.md)
starts to differ: MALA's drifted proposal is *not* symmetric, so it needs the
`logProposalRatio` correction in `Brane.Langevin`.

### 6.2 The log-space coin flip

The acceptance probability is $\alpha=\min(1,e^\Delta)$ with
$\Delta=\texttt{logp'}-\texttt{logp}$. Instead of computing `exp Δ` — which
underflows to zero for large negative `Δ` — the code uses monotonicity of
`log`:

```math
u < e^\Delta \quad\Longleftrightarrow\quad \log u < \Delta,
\qquad u \sim \operatorname{Uniform}(0,1).
```

The guard `if u == 0.0 then 0.000001 else u` keeps `log u` finite. When `Δ > 0`
the move is always accepted; when `Δ < 0` it is accepted with probability
`exp Δ`. That is the Metropolis rule in one line.

### 6.3 Why this gives the posterior

For a symmetric proposal, the transition kernel $K(\theta\to\theta')$ has
weight $\alpha(\theta,\theta')$. Then

```math
\pi(\theta)\,\alpha(\theta,\theta')
= \min\bigl(\pi(\theta),\pi(\theta')\bigr)
= \pi(\theta')\,\alpha(\theta',\theta),
```

which is detailed balance. Together with irreducibility and aperiodicity it
makes `π` the stationary distribution; `runChain` is a particular way of
iterating that kernel. This argument is standard mathematics, not a Lean
theorem in this repository.

---

## 7. Stage 4 — diagnose the computation

`MetropolisMain.lean` runs 2000 burn-in iterations and collects 5000 samples,
then prints the posterior mean, posterior standard deviation and acceptance
rate:

```text
true μ = 3.0
posterior mean = 3.097873
posterior std  = 0.140863
acceptance rate = 0.473000
num samples = 5000
```

The acceptance rate comes from `runChainDetailed`; note that it counts all
7000 iterations (`nBurn + nSamples`), not just the retained 5000.

A workflow reader should not stop at "the mean is close to 3". Ask what could
be wrong with the *computation*:

| Symptom | Diagnostic | Response in this codebase |
|---|---|---|
| chain still remembers `init = #[0.0]` | running mean / trace plot | keep `nBurn`, or start from a better guess |
| acceptance far below ~0.44 | `runChainDetailed` acceptance count | change `metropolis 0.3` to another `σ` |
| high autocorrelation, low ESS | ESS / ACT (not implemented) | use `Brane.Langevin.mala` or `hmc` |
| chains disagree | split-R̂ (not implemented) | multiple `StdGen` seeds, compare |
| proposal invalid near a boundary | trace / rejected moves | reparameterize (e.g. sample `log σ`) before changing the solver |

Two professional diagnostics deserve their names even though they are not
implemented here:

* **R̂** compares variance *between* several chains with variance *within*
  each chain. Values near `1` are reassuring; the modern target is below
  `1.01`.
* **ESS** converts autocorrelated draws into an equivalent number of
  independent draws. Five thousand Metropolis iterations can easily be worth
  only a few hundred independent samples.

> [!IMPORTANT]
> **Computation checking is not model checking.** A chain can converge
> perfectly to the wrong posterior. The next two stages ask whether the
> posterior being computed is one we should believe.

Simulation-based calibration closes the loop: draw $\theta_{\text{true}}$ from
the prior, simulate $y$ from $p(y\mid\theta_{\text{true}})$, fit the model, and
check that the posterior draws are calibrated relative to
$\theta_{\text{true}}$. Chapters 14 and 31 of the workflow book make this a
central computational check. The repo has the ingredients (`randNormal`,
`Model`, `runChain`) but no dedicated runner yet.

---

## 8. Stages 5–6 — posterior predictive checking and comparison

A fitted model can be summarized — here, by posterior mean and standard
deviation — but that is not a check of fit. The posterior predictive check
asks: *if the model were true, would data like the observed data be ordinary
or surprising?*

The algorithm is:

1. pick posterior draws `μ^(s)` from the collected samples;
2. for each draw, simulate $x_i^{\mathrm{rep}} \sim N(\mu^{(s)},1)$ using
   `randNormal`;
3. compare a test statistic $T(y^{\mathrm{rep}})$ with $T(y)$ — minimum,
   maximum, mean, spread, or a histogram;
4. if the observed statistic sits in the tail of the replicated distribution,
   expand the model.

This mirrors the prior predictive check of §3 with one crucial change: the
parameters now come from the posterior, so the check includes the information
in the data. Neither predictive simulator exists as a named declaration yet;
§9 gives the exercise.

Once several models survive checking, compare their **predictive** performance
rather than their posterior means. The information-theoretic chapters already
in the repo provide two lenses:

* [`entropy-and-kl.md`](entropy-and-kl.md) — KL measures extra surprise when
  the wrong distribution is used; `kl` in `MetropolisDivergence.lean` computes
  it for finite arrays and for Gaussians.
* [`wasserstein.md`](wasserstein.md) — Wasserstein measures the cost of moving
  probability mass, so it notices geometry that KL ignores.

Neither is a drop-in LOO/WAIC implementation. Importance sampling and SMC,
which *can* estimate predictive performance and the evidence `Z`, are surveyed
in [`metropolis-samplers.md`](metropolis-samplers.md) but are intentionally not
chains and therefore sit outside the `Solver` interface.

Model expansion in this repository is concrete: change `data` or `model` to a
regression or an unknown-variance normal model, keep `Solver` and `runChain`
unchanged, and repeat the loop from §2. That is the payoff of the
model/solver separation.

---

## 9. Exercises: finish the missing boxes

1. **Prior predictive draw.** Write `priorPredictive (g : StdGen) :
   Float × Array Float × StdGen` using `randNormal`, with `μ = 5·z` and 50
   observations `μ + zᵢ`. Compare 20 simulated datasets with `data`.
2. **Posterior predictive check.** Use the `samples` array from
   `runChain` as posterior draws of `μ` and simulate replicated datasets.
   Plot or tabulate the distribution of their minima and maxima against the
   observed ones.
3. **Diagnose step size.** Run `metropolis σ` for `σ ∈ {0.05, 0.3, 1.0, 3.0}`.
   Record acceptance rate, posterior mean and ESS (ESS can be approximated
   with an autocorrelation function you write).
4. **Swap the sampler.** Replace `metropolis 0.3` with
   `Brane.Langevin.mala 0.1 grad` and then `hmc 0.1 20 grad` for the same
   model. The runner must not change. Compare acceptance rates and effective
   samples per gradient evaluation.
5. **Expand the model.** Add an unknown `logσ` coordinate to `model`; propose
   it with the existing coordinate-wise Metropolis step. Re-run the whole
   workflow and explain which stage changed first.
6. **Prove a small bridge.** The normalizing-constant cancellation is proved;
   detailed balance is not. State a finite-state version of detailed balance
   and prove that a symmetric proposal with the Metropolis rule satisfies it.

---

## 10. Proven vs. declared

| Claim | Status | Where |
|---|---|---|
| `logU` and the unnormalized model are well-defined executable functions | implemented | `MetropolisMain.lean` |
| subtracting `log Z` does not change the acceptance decision | **proved**, no `sorry` | `MetropolisProofs.lean` |
| density-ratio form of the same cancellation | **proved**, no `sorry` | `ratio_rat` |
| random-walk proposal is symmetric, so Hastings ratio is 1 | mathematical argument in §6 | not formalized |
| Metropolis chain has the posterior as stationary distribution | explained | not formalized |
| burn-in discards early draws | implemented | `runChain` collection rule |
| acceptance rate diagnostic | implemented | `runChainDetailed` |
| R̂, ESS, ACT, trace plots | declared | not implemented |
| prior / posterior predictive simulators | declared | exercises in §9 |
| LOO / WAIC, evidence estimation, SMC | surveyed | [`metropolis-samplers.md`](metropolis-samplers.md) |

---

## 11. Cheat sheet: file ↔ workflow concept

| File / declaration | Workflow role | Plain-language description |
|---|---|---|
| `data`, `model` | model specification | 50 observations and the unnormalized log posterior |
| `Model` | interface | `Array Float → Float`; higher is more plausible |
| `randFloat`, `randNormal` | simulation seed | uniform and standard-normal draws from a pure `StdGen` |
| `Solver`, `StepFn` | computation choice | one Markov move, swappable without touching the runner |
| `metropolis σ` | computation | coordinate-wise random-walk proposal + log-space coin flip |
| `Brane.Langevin.mala`, `.hmc` | computation choice | informed proposals for when mixing is poor |
| `runChain` | inference loop | burn-in then collect posterior draws |
| `runChainDetailed` | computation diagnosis | same loop plus an acceptance counter |
| `MetropolisProofs.*` | algebra of normalization | why `Z` never appears in `model` or `step` |
| `Brane.Info.klDiv`, `Divergence.klGaussian` | model comparison | information-theoretic discrepancy |
| `Divergence.wasserstein1`, `w2Gaussian` | model comparison | transport-distance discrepancy |

---

## References

* A. Gelman, A. Vehtari, R. McElreath, D. Simpson, C. Margossian, Y. Yao,
  L. Kennedy, J. Gabry, P.-C. Bürkner, M. Modrák, and V. L. Barajas,
  [*Bayesian Workflow*](https://avehtari.github.io/Bayesian-Workflow/).
  Free book website with case studies and exercises.
* A. Gelman, A. Vehtari, D. Simpson, C. C. Margossian, B. Carpenter, Y. Yao,
  L. Kennedy, J. Gabry, P.-C. Bürkner, and M. Modrák,
  ["Bayesian Workflow"](https://arxiv.org/abs/2011.01808), arXiv:2011.01808.
* A. Gelman, X.-L. Meng, and H. Stern, "Posterior predictive assessment of
  model fitness via realized discrepancies", *Statistica Sinica* 6 (1996),
  733–807.
* A. Vehtari, A. Gelman, D. Simpson, B. Carpenter, and J. Gabry,
  ["Rank-normalization, folding, and localization: An improved R̂ for assessing
  convergence of MCMC"](https://arxiv.org/abs/1907.00608), arXiv:1907.00608.

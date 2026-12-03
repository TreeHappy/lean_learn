# Bayesian Workflow, Read Through the Metropolis Code

A Bayesian analysis is not a single call to a sampler. The
[Bayesian Workflow book](https://avehtari.github.io/Bayesian-Workflow/) and its
companion paper
[*Bayesian Workflow*](https://arxiv.org/abs/2011.01808) describe a **tangled,
iterative loop**: write a model, simulate from it before seeing data, fit it,
diagnose the computation, check whether the fitted model reproduces the data,
compare or expand it, and start again. The loop matters more than any one step:
the reported posterior mean (defined in §0.3) is only trustworthy if the
computation that produced it and the model that defined it have both survived
checking.

This chapter reads that loop using the code that already exists in the
repository. Read [§0](#0-notation-and-definitions-read-this-first) first: every
symbol used below is defined there, or is already defined in a chapter we link
to — [`entropy-and-kl.md` §1](entropy-and-kl.md#1-the-objects-probability-distributions)
for distributions, sums and logarithms, and
[`metropolis-tutorial.md`](metropolis-tutorial.md) for the sampler interface.
Everything below cites real Lean definitions from:

* [`lean/Brane/MetropolisSolver.lean`](../lean/Brane/MetropolisSolver.lean) —
  the `Model` / `Solver` interface, the RNG helpers, `runChain`, and
  random-walk Metropolis;
* [`lean/Brane/BayesDensity.lean`](../lean/Brane/BayesDensity.lean) — the
  concrete Bayes equation in code: prior, likelihood, `logU`, `exp`, and the
  grid approximation of `Z`;
* [`lean/Brane/MetropolisMain.lean`](../lean/Brane/MetropolisMain.lean) — the
  sampler executable for that model;
* [`lean/Brane/MetropolisProofs.lean`](../lean/Brane/MetropolisProofs.lean) —
  the proof that the normalizing constant cancels;
* [`lean/Brane/Langevin.lean`](../lean/Brane/Langevin.lean) — MALA and HMC as
  alternative `Solver`s.

Run `lake exe bayes-density` from `lean/` to print every term of the Bayes
equation; `lake exe metropolis` runs the sampler on the same model.

The step-by-step sampler tutorial is
[`metropolis-tutorial.md`](metropolis-tutorial.md); the map of the whole
learning track is [`metropolis-index.md`](metropolis-index.md).

> [!NOTE]
> **The one-sentence version.** Bayesian workflow asks two separate questions:
> *did the computation work?* and *is the model any good?* The Metropolis code
> answers a third, narrower question — how to take one valid step when only
> the unnormalized log posterior is available.

---

## 0. Notation and definitions (read this first)

This chapter uses a symbol only after defining it. We do **not** redefine
objects that are already formal elsewhere in the learning track:

| already defined | where it is defined |
|---|---|
| distribution, probability mass, finite sum `∑ i, f i`, expectation, `log` | [`entropy-and-kl.md` §1](entropy-and-kl.md#1-the-objects-probability-distributions), especially the [notation table in §1.2](entropy-and-kl.md#12-notation-used-in-this-chapter) |
| a continuous density as the analogue of a finite distribution | the continuous-distributions note in [`entropy-and-kl.md` §1](entropy-and-kl.md) |
| `abbrev Model`, `StepResult`, `StepFn`, `Solver`, `metropolis`, `randFloat`, `randNormal`, `runChain`, `runChainDetailed` | [`metropolis-tutorial.md`](metropolis-tutorial.md) §§2–4 and 7; quoted in §§2, 3, 5, 6 below |
| the cancellation theorems `diff_shift_rat`, `posterior_diff_rat`, `ratio_rat` | [`metropolis-tutorial.md` §5.2](metropolis-tutorial.md#52-the-normalizing-constant-cancels); used in §4 below |

### 0.1 `exp`, `e`, `π`, `sqrt`, `min`

> [!NOTE]
> **Definition (exponential function).** The natural logarithm `log` is defined in
> [`entropy-and-kl.md` §1.2](entropy-and-kl.md#12-notation-used-in-this-chapter).
> Its inverse on positive numbers is the **exponential function** `exp`:
>
> ```math
> \exp(\log a) = a \quad (a > 0), \qquad \log(\exp t) = t.
> ```
>
> The number `e` is `exp(1)`, and `e^t` is just another notation for `exp(t)`;
> no separate notion of real powers is needed here. The smaller of two numbers
> is `min(a,b)`. In Lean this function is `Float.exp` (or `Real.exp` in
> Mathlib): `Float.exp 1.0 = 2.718282`.

> [!NOTE]
> **Definitions (`π`, `sqrt`, `cos`).** `π` is the circle constant, written as
> `3.141592653589793` in the RNG code below. `sqrt a` is the nonnegative number
> whose square is `a`; in Lean, `Float.sqrt`. `cos` is the cosine function from
> trigonometry: `cos θ` is the `x`-coordinate of the point at angle `θ` on the
> unit circle. In Lean, `Float.cos`.

### 0.2 Probability vocabulary used below

> [!NOTE]
> **Definition (normal / Gaussian density).** For a real number `m` and a real
> `v > 0`, define
>
> ```math
> N(t \mid m, v) = \frac{1}{\sqrt{2\pi v}}\,
>                  \exp\!\left(-\frac{(t-m)^2}{2v}\right).
> ```
>
> `N(m, v)` denotes the distribution whose density is `N(t | m, v)`. The number
> `m` is its **mean** and `v` its **variance**; `sqrt v` is its **standard
> deviation**, often written `σ`. The notation `∏_{i=1}^n f_i` means the product
> `f_1 f_2 ⋯ f_n` (the multiplicative twin of the `∑` from
> [`entropy-and-kl.md` §1](entropy-and-kl.md#1-the-objects-probability-distributions)).
> The notation `u ~ D` means that `u` is a draw from distribution `D`.

> [!NOTE]
> **Definition (uniform distribution).** `Uniform(a,b)` has constant density
> `1/(b-a)` on `[a,b]` and density `0` outside it. `randFloat` (quoted in §6)
> draws from a uniform grid on `[0,1)`, a finite approximation of
> `Uniform(0,1)`.

> [!NOTE]
> **Definition (integral).** For `f : ℝ → ℝ`, the integral `∫ f(μ) dμ` is the
> limit of the sums `∑_k f(μ_k) Δμ` as the partition width `Δμ` tends to zero,
> when that limit exists. It is the continuous version of the finite sum
> defined in [`entropy-and-kl.md` §1](entropy-and-kl.md#1-the-objects-probability-distributions).
> `evidenceGrid` in §2 computes exactly such a finite sum.

> [!NOTE]
> **Definitions (joint, conditional and marginal density).** If `p(x, μ)` is a
> joint density of data `x` and parameter `μ`, then the **conditional density**
> of `μ` given `x` is `p(μ | x) = p(x, μ) / p(x)`, where
> `p(x) = ∫ p(x, μ') dμ'` is the **marginal density** of `x`. These are defined
> only when the denominator is positive.

### 0.3 Bayes' theorem, named piece by piece

> [!NOTE]
> **Definitions (prior, likelihood, evidence, posterior).** A modeller supplies
> a **prior density** `p(μ)` and, for each fixed `μ`, a **likelihood** `p(x | μ)`.
> The **joint density** is *defined* by the factorization
> `p(x, μ) = p(x | μ) p(μ)`. Substituting into §0.2's conditional density gives
> **Bayes' theorem**:
>
> ```math
> p(\mu \mid x) = \frac{p(x\mid\mu)\,p(\mu)}
>                      {\int p(x\mid\mu')p(\mu')\,d\mu'}
>               = \frac{U(\mu)}{Z},
> ```
>
> where `U(μ) = p(x | μ)p(μ)` is the **unnormalized posterior**,
> `Z = ∫ U(μ') dμ'` is the **evidence** (one positive number, independent of
> `μ`), and `p(μ | x)` is the **posterior density**. Since `log(ab) = log a +
> log b` and `log` is strictly increasing, define
> `logU(μ) = log p(x | μ) + log p(μ)`; by §0.1,
> `U(μ) = exp(logU(μ))`, so the theorem is also
>
> ```math
> p(\mu \mid x) = \frac{\exp(\mathrm{logU}(\mu))}{Z}.
> ```
>
> Here `x` denotes the observed dataset; later sections also write `y` for the
> same role, and the code calls the array of observations `data`. The
> **posterior mean** is the expectation `E[μ | x]` of `μ` under the posterior
> density (expectation notation in
> [`entropy-and-kl.md` §1.2](entropy-and-kl.md#12-notation-used-in-this-chapter));
> §7 estimates it by averaging posterior draws. This is the exact equation
> implemented in §2.

### 0.4 Code-level and chain-level words

> [!NOTE]
> **Code-level words.** `ℝ` is the set of real numbers; `Nat` is the type of
> natural numbers `0, 1, 2, …`; `Bool` is `true` or `false`; `String` is text;
> `IO Unit` is a program with no return value. `Float` is binary floating point;
> `Array Float` is an array of floats; `StdGen` is Lean's pure random-number
> generator from `Std` — a draw consumes a generator and returns an updated one.
> `List.range n` is the list `[0, 1, …, n-1]`; `foldl f init xs` accumulates
> `f` over `xs` from left to right starting at `init`; `A × B` is the type of
> pairs `(a, b)`; `#[a, b, …]` is an array literal; and `Float.ofNat n` converts
> a natural number to a float. `xs[i]!` indexes an array (the `!` asserts the
> index is in range), `xs.set! i v` returns a copy with entry `i` replaced by
> `v`, `xs.size` is the array length, and `termination_by k` tells Lean that the
> recursion terminates because `k` decreases.

> [!NOTE]
> **Definitions (proposal, acceptance, detailed balance).** Here `θ` denotes a
> parameter value and `θ'` a proposed value; `θ` is the same idea as the scalar
> `μ` of §§0.2–0.3, but is convenient when the parameter is an array. A
> **proposal density** `q(θ, θ')` gives the density of proposing `θ'` from
> `θ`; the **Hastings ratio** is `q(θ, θ') / q(θ', θ)`, and the proposal is
> **symmetric** when `q(θ, θ') = q(θ', θ)`, making that ratio `1`. The
> **acceptance probability** is `α(θ, θ') = min(1, exp Δ)`, where
> `Δ = logU(θ') − logU(θ)` is the change in the unnormalized log posterior
> `logU` of §0.3; this is the difference computed in §4 and §6.2. The
> **acceptance rate** of a run is the fraction of proposed moves that were
> accepted. A **transition kernel** `K` assigns to each state `θ` a distribution `K(θ, ·)`
> over next states. A **Markov chain** is the sequence produced by iterating
> such a kernel: each next state is drawn from `K` applied to the current state.
> A distribution `π` (always written with an argument, `π(θ)`, to distinguish it
> from the circle constant `π` of §0.1) is **stationary** for `K` if one `K`
> move starting from a `π` draw gives another `π` draw. **Detailed balance** is the stronger
> condition `π(θ) q(θ, θ') α(θ, θ') = π(θ') q(θ', θ) α(θ', θ)`, which implies
> stationarity. A chain is **irreducible** if every set with positive `π`-mass
> is reachable from every state, and **aperiodic** if it is not trapped in a
> fixed cycle. The standard argument using these words is in
> [`metropolis-tutorial.md` §6](metropolis-tutorial.md#6-why-the-rule-is-valid-the-mathematical-step-not-a-lean-theorem);
> §6.3 below only states its shape.

> [!NOTE]
> **Definitions (diagnostics named in §1).** **R̂** compares variance between
> chains with variance within each chain. **ESS** (effective sample size) is the
> number of independent draws that would carry the same information as the
> autocorrelated chain; **autocorrelation** is correlation between draws at
> different positions in the chain. **ACT** (autocorrelation time) is the ratio
> of sample count to ESS. A **trace plot** shows the sampled values against
> their iteration number. A **divergence** is a Hamiltonian Monte Carlo (HMC)
> trajectory rejected because numerical integration strayed too far. None of
> these is implemented here; §7 describes how they would be used.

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

Every declaration named in this map has a formal definition in this chapter
(`Model` and `model` in §2, with `data` defined in `BayesDensity.lean`;
`Solver` and `runChain` in §5; `metropolis`, `randFloat` and `randNormal` in
§6) or in a linked chapter ([`metropolis-tutorial.md`](metropolis-tutorial.md)
for the sampler interface, [`langevin-dynamics.md`](langevin-dynamics.md) for
`mala` and `hmc`); the names in the table are labels on the map, not
definitions. The diagnostic words (R̂, ESS, ACT, divergences) are defined in
§0.4.

| Workflow stage | Existing code | Still to build |
|---|---|---|
| generative model | `Model`, `data`, `model` | prior-predictive draw helper |
| posterior computation | `metropolis`, `mala`, `hmc`, `runChain` | adaptive tuning |
| computation diagnosis | `runChainDetailed` (acceptance count) | R̂, ESS, trace plots, divergence counts |
| posterior checking | posterior samples from `runChain` | `y_rep` simulator and test statistics |
| comparison / expansion | KL and Wasserstein labs | LOO/WAIC, importance sampling, SMC |

---

## 2. Stage 1 — the model is a log density

The concrete problem in
[`BayesDensity.lean`](../lean/Brane/BayesDensity.lean) is the smallest useful
Bayesian model: 50 observations `x_i` from the normal distribution of §0.2 with
unknown mean `μ` and known variance `1`, with a `N(0, 25)` prior (§0.3) on `μ`.
The 50 numbers are stored in the array `data : Array Float` at the top of
`BayesDensity.lean`; `data[i]` is the `i`-th observation. **Conditional
independence** means the modelling assumption `p(x | μ) =
∏_{i=1}^{50} p(x_i | μ)`; with the normal density of §0.2 it gives the
likelihood `p(x | μ) = ∏_{i=1}^{50} N(x_i | μ, 1)`, so Bayes' theorem of §0.3
becomes the code below.

> [!NOTE]
> **Definition (`Model`).** Formally introduced in
> [`metropolis-tutorial.md` §2](metropolis-tutorial.md#2-the-model-an-unnormalized-log-density):
> `abbrev Model := Array Float → Float`. The returned number is the `logU(θ)` of
> §0.3: higher means more plausible, but it is neither a probability nor
> normalized. `BayesDensity.lean` supplies the concrete instance in the listing
> below.

```lean
def logPrior (μ : Float) : Float :=
  -(μ * μ) / (2.0 * 25.0)

def logLikelihood (μ : Float) : Float :=
  data.foldl (fun acc x => acc - 0.5 * (x - μ) * (x - μ)) 0.0

def logU (μ : Float) : Float :=
  logPrior μ + logLikelihood μ

def model : Model := fun θ => logU θ[0]!

def unnormalizedPosterior (μ : Float) : Float :=
  Float.exp (model #[μ])

def evidenceGrid (lo hi : Float) (n : Nat) : Float :=
  if n = 0 then 0.0 else
    let h := (hi - lo) / Float.ofNat n
    (List.range n).foldl (fun acc k =>
      let μ := lo + (Float.ofNat k + 0.5) * h
      acc + unnormalizedPosterior μ * h) 0.0

def posteriorGrid (lo hi : Float) (n : Nat) (μ : Float) : Float :=
  let Z := evidenceGrid lo hi n
  if Z == 0.0 then 0.0 else unnormalizedPosterior μ / Z
```

Every symbol of the equation in §0.3 now has a Lean name:

```math
p(\mu \mid x) = \frac{p(x \mid \mu)\,p(\mu)}
                     {\int p(x \mid \mu')p(\mu')\,d\mu'}
             = \frac{\exp(\mathrm{logU}(\mu))}{Z}
             = \frac{\texttt{unnormalizedPosterior}\,\mu}
                    {\texttt{evidenceGrid}\,lo\,hi\,n}.
```

`Float.exp` is the `exp` of §0.1 — it undoes `Float.log` — and `evidenceGrid`
is the midpoint sum of §0.2's integral over `n` equal intervals of `[lo, hi]`.
It is a finite approximation of `Z`, not Mathlib's Lebesgue integral, and the
sampler never calls it.

| Bayes term (§0.3) | Mathematics | Lean expression |
|---|---|---|
| prior | $\log p(\mu) = -\mu^2/(2\cdot 25)$ | `logPrior μ` |
| likelihood | $\log p(x\mid\mu) = -\tfrac12\sum_i(x_i-\mu)^2$ | `logLikelihood μ`, a `foldl` over `data` |
| unnormalized log posterior | $U(\mu)=p(x\mid\mu)p(\mu)$, $\log U(\mu)=\log p(x\mid\mu)+\log p(\mu)$ | `logU μ`, and `model #[μ]` |
| exponential (§0.1) | $U(\mu)=\exp(\mathrm{model}(\mu))$ | `Float.exp (model #[μ])`, `unnormalizedPosterior μ` |
| evidence | $Z=\int U(\mu')\,d\mu'$ | `evidenceGrid lo hi n` (midpoint approximation) |
| posterior | $p(\mu\mid x)=U(\mu)/Z$ | `posteriorGrid lo hi n μ` |

Because `model #[μ] = logU μ`, the last line is literally
`Float.exp (model #[μ]) / evidenceGrid lo hi n` — the equation
`p(μ | x) = exp(model(μ))/Z` written in Lean.

> [!TIP]
> **Run the whole equation.** `lake exe bayes-density` prints:
>
> ```text
> exp(1.0) = 2.718282
> logU(3.0) = model(#[3.0]) = -1.970000
> U(3.0) = exp(model(#[3.0])) = 0.139457
> Z (midpoint, [-2,8], 20000 intervals) = 0.062692
> p(3.0 | x) = U(3.0)/Z = 2.224471
> p(3.5 | x) = U(3.5)/Z = 0.049022
> grid mass check: sum_k p(μ_k|x) Δμ = 1.000000
> ```
>
> `p(3.0 | x) = 2.224471` is a **density**, not a probability (§0.2–0.3):
> densities may exceed `1`. The mass check integrates the whole posterior back
> to `1`, so `Z` really is its normalizing constant.

The Gaussian normalizing constant $-\tfrac{50}{2}\log(2\pi)$ from §0.2 is
missing from `logLikelihood`. That is not a mistake: multiplying `U` by a
constant independent of `μ` multiplies `Z` by the same constant, so the ratio
`U/Z` in §0.3 is unchanged. This is the first workflow lesson in miniature —
**drop constants early, but know why you are allowed to** (§4 proves the general
cancellation).

---

## 3. Stage 2 — prior predictive checking

Before fitting, ask whether the model can produce data that look remotely like
the data you actually observed. The **prior predictive distribution** is the
distribution of `x` obtained by drawing `μ ~ p(μ)` from the prior (§0.3) and
then `x_i ~ p(x_i | μ)` from the likelihood (§0.3):

```math
\mu_{\text{true}} \sim N(0,25), \qquad x_i \sim N(\mu_{\text{true}},1).
```

Here `~` and `N(m,v)` are as in §0.2. Compare the simulated `x_i` with `data`
(range, mean, spread, plausible outliers). If simulated datasets never look like
the real one, no sampler can rescue the model.

The repository has the raw ingredient — `randNormal`, formally introduced in
[`metropolis-tutorial.md` §4.1](metropolis-tutorial.md#41-the-proposal) and
quoted here — but no dedicated prior-predictive helper:

```lean
def randNormal (g : StdGen) : Float × StdGen :=
  let (u1, g) := randFloat g
  let (u2, g) := randFloat g
  let u1 := if u1 == 0.0 then 0.000001 else u1
  let r := Float.sqrt (-2.0 * Float.log u1)
  let θ := 2.0 * 3.141592653589793 * u2
  (r * Float.cos θ, g)
```

`Brane.Langevin.randNormalVec`, formally defined in
[`Langevin.lean`](../lean/Brane/Langevin.lean), applies this one coordinate at a
time to an `Array Float`. A prior-predictive draw would therefore be `μ = 5·z₀`
followed by `x_i = μ + z_i` for fresh standard normals `z_i` (`N(0,1)` draws).
This is an exercise, not a declaration in the code — see §9.

> [!WARNING]
> **Do not confuse the two predictive distributions.** The prior predictive
> draws parameters from `p(θ)`; the posterior predictive (§8) draws them from
> `p(θ | y)`. The first checks the *model before data*; the second checks the
> *fitted model after data*.

---

## 4. Stage 3 — why MCMC can ignore `Z`

**MCMC** (Markov chain Monte Carlo) means sampling by running a Markov chain
(§0.4) whose stationary distribution is the target distribution.

The posterior density defined in §0.3 is normalized by an integral `Z` we
cannot evaluate in general. Metropolis does not need it because the accept/reject
decision depends only on a difference (here `y` denotes the observed data, as
`x` did in §0.3):

```math
\Delta = \log p(\theta' \mid y) - \log p(\theta \mid y)
       = \bigl(\log U(\theta') - \log Z\bigr)
         - \bigl(\log U(\theta) - \log Z\bigr)
       = \log U(\theta') - \log U(\theta).
```

Here `U` and `Z` are exactly as in §0.3, and `Δ` (the Greek capital letter
delta) names the difference. At the density level the same cancellation is

```math
\frac{p(\theta' \mid y)}{p(\theta \mid y)}
= \frac{U(\theta')/Z}{U(\theta)/Z}
= \frac{U(\theta')}{U(\theta)} \quad (Z \neq 0).
```

`MetropolisProofs.lean` proves this algebraically over `Rat` (Lean's type of
exact rational numbers, chosen so the equalities are exact and the file stays in
core Lean; the same theorems are quoted in [metropolis-tutorial.md §5.2](metropolis-tutorial.md#52-the-normalizing-constant-cancels)):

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
> **What this proof does *not* say.** It proves the algebra of normalization
> (§0.3), not that the resulting Markov chain has the posterior as its
> stationary distribution (§0.4). Stationarity comes from detailed balance of
> the proposal plus acceptance rule (§0.4); that argument is explained in §6.3
> and in [metropolis-tutorial.md §6](metropolis-tutorial.md#6-why-the-rule-is-valid-the-mathematical-step-not-a-lean-theorem),
> but not formalized here.

---

## 5. Stage 3 (continued) — the computation engine

The interface is a small set of definitions, formally introduced in
[`metropolis-tutorial.md` §§3, 7](metropolis-tutorial.md) and quoted here from
[`MetropolisSolver.lean`](../lean/Brane/MetropolisSolver.lean). **Burn-in** means
the first `nBurn` iterations of a chain, discarded before samples are collected;
the remaining `nSamples` iterations are the **posterior draws**.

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
> `Brane.Langevin.mala` or `Brane.Langevin.hmc`, both introduced in
> [`langevin-dynamics.md`](langevin-dynamics.md) — and leave the model and the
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

The first component of the result is the array of collected posterior draws;
`MetropolisMain.lean` calls it `samples`. The state is exactly
`(θ, StdGen)`: no hidden global randomness, no hidden current position.
`runChainDetailed` adds one accumulator for accepted moves, leaving the
transition loop unchanged — a good example of separating diagnostics from
inference.

---

## 6. One Metropolis step, line by line

Here is the whole proposal mechanism, quoted from `MetropolisSolver.lean` and
formally explained in [`metropolis-tutorial.md` §4](metropolis-tutorial.md#4-one-metropolis-step-line-by-line):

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

In that listing `θ'` is the proposed next state and `σ` is the proposal step
size, i.e. the standard deviation of the normal increment (§0.2).
`randNat g 0 (n - 1)` draws a coordinate index uniformly from
`0, 1, …, n-1`; it is the integer analogue of `randFloat`. The reverse move has
the same probability: the coordinate choice is uniform and the normal is
symmetric about zero. Hence the Hastings ratio
`q(θ, θ') / q(θ', θ)` defined in §0.4 is `1`, and only the posterior ratio
remains. This is where the sampler zoo in
[`metropolis-samplers.md`](metropolis-samplers.md) starts to differ:
**MALA** (Metropolis-adjusted Langevin algorithm) uses a *drifted* proposal
that is not symmetric, so it needs the `logProposalRatio` correction in
`Brane.Langevin`.

### 6.2 The log-space coin flip

With the `exp` of §0.1, the `min` of §0.1 and the acceptance probability `α` of
§0.4, the rule is $\alpha=\min(1,e^\Delta)$ with
$\Delta=\texttt{logp'}-\texttt{logp}$. Instead of computing `exp Δ` — which
underflows to zero for large negative `Δ` — the code uses monotonicity of
`log` (defined in [`entropy-and-kl.md` §1.2](entropy-and-kl.md#12-notation-used-in-this-chapter)):

```math
u < e^\Delta \quad\Longleftrightarrow\quad \log u < \Delta,
\qquad u \sim \operatorname{Uniform}(0,1).
```

Here `u ~ Uniform(0,1)` is as in §0.2. The guard `if u == 0.0 then 0.000001
else u` keeps `log u` finite. When `Δ > 0` the move is always accepted; when
`Δ < 0` it is accepted with probability `exp Δ`. That is the Metropolis rule in
one line.

### 6.3 Why this gives the posterior

For a symmetric proposal (§0.4), let $p(\cdot \mid y)$ be the posterior density
of §0.3. The transition kernel $K(\theta\to\theta')$ defined in §0.4 has weight
$\alpha(\theta,\theta')$. Then

```math
p(\theta\mid y)\,q(\theta,\theta')\,\alpha(\theta,\theta')
= q(\theta,\theta')\min\bigl(p(\theta\mid y),p(\theta'\mid y)\bigr)
= q(\theta',\theta)\min\bigl(p(\theta\mid y),p(\theta'\mid y)\bigr)
= p(\theta'\mid y)\,q(\theta',\theta)\,\alpha(\theta',\theta),
```

using the symmetry `q(θ,θ') = q(θ',θ)` from §0.4 and the definition
`α(θ,θ') = min(1, p(θ'|y)/p(θ|y))` from §0.4. This is detailed balance
(§0.4). Together with irreducibility and aperiodicity
(§0.4) it makes the posterior the stationary distribution; `runChain` (§5) is a
particular way of iterating that kernel. This argument is standard mathematics,
not a Lean theorem in this repository; see [metropolis-tutorial.md §6](metropolis-tutorial.md#6-why-the-rule-is-valid-the-mathematical-step-not-a-lean-theorem).

---

## 7. Stage 4 — diagnose the computation

`MetropolisMain.lean` runs 2000 burn-in iterations (§5) and collects 5000
samples, then prints the **posterior mean** (defined in §0.3; in the code it is
the average `E[μ | x]` of the posterior draws, using the expectation notation of
[`entropy-and-kl.md` §1.2](entropy-and-kl.md#12-notation-used-in-this-chapter)),
the **posterior standard deviation** (the square root, `sqrt` of §0.1, of the
posterior variance, i.e. of the expected squared distance from the posterior
mean) and the acceptance rate (§0.4):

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

Two professional diagnostics defined in §0.4 deserve their names even though
they are not implemented here:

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

A **test statistic** `T` is any function of a dataset; `y^{rep}` means a
replicated dataset simulated from the fitted model. The algorithm is:

1. pick posterior draws `μ^(s)` from the collected samples;
2. for each draw, simulate $x_i^{\mathrm{rep}} \sim N(\mu^{(s)},1)$ using
   `randNormal` (quoted in §3 and §6);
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

* [`entropy-and-kl.md`](entropy-and-kl.md) — Kullback–Leibler (KL) divergence
  is formally defined
  in [`entropy-and-kl.md` §4](entropy-and-kl.md#4-kl-divergence-the-extra-cost)
  as the extra average surprise when the wrong distribution is used;
  `Divergence.kl` in `MetropolisDivergence.lean` computes it for finite arrays,
  and `Divergence.klGaussian` does so for Gaussians (§0.2).
* [`wasserstein.md`](wasserstein.md) — Wasserstein distance is formally defined
  in [`wasserstein.md` §4.1](wasserstein.md#41-the-picture-two-piles-of-dirt) as
  the cost of moving probability mass, so it notices geometry that KL ignores.

Neither is a drop-in **LOO/WAIC** implementation (leave-one-out
cross-validation / widely applicable information criterion), which are out of
scope here. **Importance sampling** and **SMC** (sequential Monte Carlo), which
*can* estimate predictive performance and the evidence `Z` (§0.3), are surveyed
in [`metropolis-samplers.md`](metropolis-samplers.md) but are intentionally not
chains and therefore sit outside the `Solver` interface.

Model expansion in this repository is concrete: change `data` or `model` to a
regression or an unknown-variance normal model, keep `Solver` and `runChain`
unchanged, and repeat the loop from §2. That is the payoff of the
model/solver separation.

---

## 9. Exercises: finish the missing boxes

1. **Prior predictive draw.** Write `priorPredictive (g : StdGen) :
   Float × Array Float × StdGen` using `randNormal` (§6), with `μ = 5·z` and 50
   observations `μ + zᵢ` for fresh standard normals `z_i` (§0.2). Compare 20
   simulated datasets with `data`.
2. **Posterior predictive check.** Use the `samples` array from
   `runChain` (§5) as posterior draws of `μ` and simulate replicated datasets.
   Plot or tabulate the distribution of their minima and maxima against the
   observed ones.
3. **Diagnose step size.** Run `metropolis σ` for `σ ∈ {0.05, 0.3, 1.0, 3.0}`.
   Record acceptance rate, posterior mean and ESS (§0.4; ESS can be approximated
   with an autocorrelation function you write).
4. **Swap the sampler.** Replace `metropolis 0.3` with
   `Brane.Langevin.mala 0.1 grad` and then `hmc 0.1 20 grad` for the same
   model. `grad` is the gradient of the log posterior, as defined in
   [`langevin-dynamics.md`](langevin-dynamics.md) and
   `Brane.Langevin.GradModel`. The runner must not change. Compare acceptance
   rates and effective samples per gradient evaluation.
5. **Expand the model.** Add an unknown `logσ` coordinate to `model`; propose
   it with the existing coordinate-wise Metropolis step. Re-run the whole
   workflow and explain which stage changed first.
6. **Prove a small bridge.** The normalizing-constant cancellation is proved;
   detailed balance (§0.4) is not. State a finite-state version of detailed
   balance and prove that a symmetric proposal (§0.4) with the Metropolis rule
   `α = min(1, p(y)/p(x))`, for a target density `p`, satisfies it.

---

## 10. Proven vs. declared

| Claim | Status | Where |
|---|---|---|
| `logU`, `exp` and the grid approximation of `Z` are executable Bayes pieces | implemented | `BayesDensity.lean` |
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
| `logPrior`, `logLikelihood`, `logU`, `model` | model specification | prior, likelihood and unnormalized log posterior |
| `unnormalizedPosterior`, `evidenceGrid`, `posteriorGrid` | Bayes display | `exp(logU)`, grid approximation of `Z`, and `U/Z` |
| `Float.exp` | exponential (§0.1) | inverse of `Float.log` |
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

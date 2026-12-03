# Metropolis in Lean 4 — A Hands-On Tutorial

This chapter explains the computation box of the
[Bayesian workflow](bayesian-workflow.md): given a posterior that is known only
up to a multiplicative constant, how do we produce draws from it? The answer
used here is random-walk Metropolis–Hastings.

Everything below cites the actual Lean code. The definitions live in
[`lean/Brane/MetropolisSolver.lean`](../lean/Brane/MetropolisSolver.lean),
the concrete model and the Bayes equation in code in
[`lean/Brane/BayesDensity.lean`](../lean/Brane/BayesDensity.lean), the sampler
executable in [`lean/Brane/MetropolisMain.lean`](../lean/Brane/MetropolisMain.lean),
and the normalizing-constant proof in
[`lean/Brane/MetropolisProofs.lean`](../lean/Brane/MetropolisProofs.lean).
For the definitions of `exp`, the integral, conditional density and Bayes'
theorem itself, see [`bayesian-workflow.md` §0](bayesian-workflow.md#0-notation-and-definitions-read-this-first).

You only need to know that a probability density can be multiplied by a
constant and renormalized, and that `log(a/b) = log a - log b`.

> [!NOTE]
> **What this chapter does and does not prove.** It walks through executable
> definitions and proves that the posterior's normalizing constant cancels from
> every accept/reject decision. The mathematical theorem that the chain has the
> posterior as stationary distribution is explained but not formalized. The
> honest ledger is in §8.

---

## 1. The question the code answers

We pretend to observe 50 numbers drawn from `N(3.0, 1.0)` and ask for the
posterior distribution of the unknown mean `μ`. The program starts at
`μ = 0.0`, takes 7000 Metropolis steps, discards the first 2000, and estimates
the posterior from the remaining 5000:

```text
true μ = 3.0
posterior mean = 3.097873
posterior std  = 0.140863
acceptance rate = 0.473000
num samples = 5000
```

The output is deterministic because the generator is seeded with
`StdGen.mk 12345 67890`. Determinism makes exercises reproducible; it is not a
substitute for the workflow diagnostics in
[`bayesian-workflow.md`](bayesian-workflow.md) §7.

---

## 2. The model: an unnormalized log density

> [!NOTE]
> **Definition (`Model`).** `MetropolisSolver.lean` declares
>
> ```lean
> abbrev Model := Array Float → Float
> ```
>
> Given a parameter vector `θ`, a `Model` returns a number that is larger where
> the posterior is more plausible. This number is $\log U(\theta)$, the
> *unnormalized log posterior*; no probability and no normalizing constant is
> involved.

The concrete instance is in `BayesDensity.lean` (the same code that
[`bayesian-workflow.md` §2](bayesian-workflow.md#2-stage-1--the-model-is-a-log-density)
maps term by term to Bayes' theorem):

```lean
def logPrior (μ : Float) : Float :=
  -(μ * μ) / (2.0 * 25.0)

def logLikelihood (μ : Float) : Float :=
  data.foldl (fun acc x => acc - 0.5 * (x - μ) * (x - μ)) 0.0

def logU (μ : Float) : Float :=
  logPrior μ + logLikelihood μ

def model : Model := fun θ => logU θ[0]!
```

Reading it as Bayes:

```math
\underbrace{\texttt{logPrior}(\mu)}_{\log p(\mu)}
+ \underbrace{\texttt{logLikelihood}(\mu)}_{\log p(x\mid\mu) \text{ up to a constant}}
= \underbrace{\log U(\mu)}_{\texttt{model}(\mu)}.
```

The omitted Gaussian constant $-\tfrac{50}{2}\log(2\pi)$ is independent of
`μ`, so subtracting two `model` values cancels it. That is the same reason the
evidence `Z` can be omitted; §5 proves the general statement.

> [!TIP]
> **Change the prior.** Replace `25.0` with `1.0`. The posterior should tighten
> toward zero. The solver and runner do not change — only `Model` did, which is
> exactly the model/solver separation the workflow relies on.

---

## 3. The three structural definitions

Before the step itself, read the small interface that makes samplers
swappable.

> [!NOTE]
> **Definition (`StepResult`).** One move returns the new state, the advanced
> generator, and whether the proposal was accepted:
>
> ```lean
> structure StepResult where
>   params   : Array Float
>   gen      : StdGen
>   accepted : Bool
> ```

> [!NOTE]
> **Definition (`StepFn`).** A step consumes a model, a state and a generator:
>
> ```lean
> abbrev StepFn := Model → Array Float → StdGen → StepResult
> ```

> [!NOTE]
> **Definition (`Solver`).** A solver is a name and a step:
>
> ```lean
> structure Solver where
>   name : String
>   step : StepFn
> ```
>
> `metropolis`, `Brane.Langevin.mala` and `Brane.Langevin.hmc` are all values
> of this one structure. This is why computation diagnosis can swap the
> sampler without touching the model or the chain runner.

---

## 4. One Metropolis step, line by line

Here is the definition from `MetropolisSolver.lean`:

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

```mermaid
flowchart TD
    A["current θ"] --> B["pick coordinate i uniformly"]
    B --> C["propose θ' = θ with θᵢ + N(0, σ²)"]
    C --> D["Δ = model θ' − model θ"]
    D --> E["draw u ∈ (0,1)"]
    E --> F{"log u < Δ ?"}
    F -- yes --> G["accept θ'"]
    F -- no --> H["keep θ"]
    G --> I["return StepResult"]
    H --> I
```

### 4.1 The proposal

`randNat gen 0 (n - 1)` picks a coordinate. `randNormal gen` supplies one
standard normal `eps`, and `θ.set! iNat (θ[iNat]! + eps * σ)` perturbs only
that coordinate. For the one-dimensional model, "pick a coordinate" is of
course trivial.

The proposal density is symmetric: the chance of proposing `θ'` from `θ`
equals the chance of proposing `θ` from `θ'`. This is what lets the Hastings
ratio disappear in §6.

> [!NOTE]
> **Definition (`randFloat`, `randNormal`).** The RNG helpers are pure:
>
> ```lean
> def randFloat (g : StdGen) : Float × StdGen :=
>   let (n, g) := randNat g 0 1000000
>   (Float.ofNat n / 1000000.0, g)
>
> def randNormal (g : StdGen) : Float × StdGen :=
>   let (u1, g) := randFloat g
>   let (u2, g) := randFloat g
>   let u1 := if u1 == 0.0 then 0.000001 else u1
>   let r := Float.sqrt (-2.0 * Float.log u1)
>   let θ := 2.0 * 3.141592653589793 * u2
>   (r * Float.cos θ, g)
> ```
>
> `randNormal` is Box–Muller. There is no global random state: each helper
> returns the next generator, and `step` threads it through.

### 4.2 The decision

The mathematical acceptance rule is

```math
\alpha(\theta\to\theta') = \min\bigl(1, \exp(\Delta)\bigr),
\qquad \Delta = \log U(\theta') - \log U(\theta).
```

The code never evaluates `exp Δ`. For $u\sim\operatorname{Uniform}(0,1)$,

```math
u < e^\Delta \quad\Longleftrightarrow\quad \log u < \Delta
```

because `log` is strictly increasing. Avoiding `exp` matters: for a bad
proposal $\Delta=-700`, `exp Δ` underflows to zero in `Float`, while
`log u` and `Δ` remain representable.

The line

```lean
let u := if u == 0.0 then 0.000001 else u
```

bans the zero draw, whose log would be $-\infty$ in IEEE floating point.

### 4.3 Sign intuition

Since $u\in(0,1)$, `log u` is negative.

| Case | Test | Meaning |
|---|---|---|
| `Δ > 0` (uphill) | always true | accept every improving move |
| `Δ < 0` (downhill) | true with probability `exp Δ` | accept worse moves occasionally, to explore |

For example, `Δ = -2.3` is accepted with probability about `0.1`, because
$\log u < -2.3$ is the same event as $u < e^{-2.3}$.

---

## 5. Why log space, and why `Z` never appears

Two facts do all the work.

### 5.1 Products become sums

For 50 observations,

```math
p(x\mid\mu) = \prod_{i=1}^{50} \mathcal N(x_i\mid\mu,1)
           = (2\pi)^{-25}\exp\!\Bigl(-\tfrac12\sum_i(x_i-\mu)^2\Bigr).
```

The product is around $10^{-40}$; for a large dataset it underflows to exactly
`0.0`. In log space it is a sum of modest negative numbers:

```math
\log p(x\mid\mu) = -25\log(2\pi) - \tfrac12\sum_i(x_i-\mu)^2.
```

That is why `model` uses `prior + ll` with `ll` produced by a `foldl`, rather
than multiplying likelihood terms.

### 5.2 The normalizing constant cancels

The true posterior is $U(\theta)/Z$ with
$Z=\int U(\theta')\,d\theta'$, independent of `θ`. Hence

```math
\Delta = \bigl(\log U(\theta') - \log Z\bigr)
       - \bigl(\log U(\theta) - \log Z\bigr)
       = \log U(\theta') - \log U(\theta).
```

`MetropolisProofs.lean` proves this over `Rat`:

```lean
theorem diff_shift_rat (f : Rat → Rat) (c x y : Rat) :
    (f y + c) - (f x + c) = f y - f x

theorem posterior_diff_rat (logU : Rat → Rat) (logZ x y : Rat) :
    (logU y - logZ) - (logU x - logZ) = logU y - logU x

theorem accept_prob_shift_rat (f : Rat → Rat) (c x y : Rat)
    (acceptProb : Rat → Rat) :
    acceptProb ((f y + c) - (f x + c)) = acceptProb (f y - f x)

theorem decision_shift_rat (f : Rat → Rat) (c x y : Rat)
    (decide : Rat → Bool) :
    decide ((f y + c) - (f x + c)) = decide (f y - f x)

theorem ratio_rat (p : Rat → Rat) (x y Z : Rat) (hZ : Z ≠ 0) :
    (p y / Z) / (p x / Z) = p y / p x
```

The dependency chain is

```text
diff_shift_rat → posterior_diff_rat → accept_prob_shift_rat
                                    → decision_shift_rat
ratio_rat  (the same cancellation for ratios, not logs)
```

`Rat` is used because core Lean has exact rational arithmetic and no `ℝ`;
`Float` equalities would be approximate. The algebra is identical over `ℝ`.

At the bottom of the file, `#print axioms` shows only `propext`,
`Classical.choice` and `Quot.sound` — Lean's ordinary kernel axioms, with no
`sorry` or `admit`.

### 5.3 Mapping the proof to the sampler

| Idea | Mathematics | Lean |
|---|---|---|
| unnormalized log posterior | $\log U(\theta)$ | `model θ` |
| log evidence | `log Z` | never computed |
| log acceptance ratio | $\log U(\theta')-\log U(\theta)$ | `logp' - logp` |
| coin flip | `log u < Δ` | `Float.log u < (logp' - logp)` |

---

## 6. Why the rule is valid (the mathematical step, not a Lean theorem)

For a symmetric proposal, the transition density from `θ` to `θ'` is
$q(\theta,\theta')\,\alpha(\theta,\theta')$ with $q$ symmetric and

```math
\alpha(\theta,\theta') = \min\!\left(1, \frac{\pi(\theta')}{\pi(\theta)}\right).
```

Then

```math
\pi(\theta)\,\alpha(\theta,\theta')
= \min\bigl(\pi(\theta),\pi(\theta')\bigr)
= \pi(\theta')\,\alpha(\theta',\theta).
```

This is detailed balance: probability flowing from `θ` to `θ'` is matched by
the reverse flow. With irreducibility and aperiodicity, `π` is the stationary
distribution of the chain. The code in §4 implements this rule; the proof of
stationarity is not in `MetropolisProofs.lean`, which only handles the
normalizing-constant algebra.

---

## 7. From one step to a chain

> [!NOTE]
> **Definition (`runChain`).** The runner is solver-agnostic:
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

Three structural points:

1. **The state is `(θ, StdGen)` only.** There is no hidden current position.
   The accepted/rejected history is not stored; even diagnostics are an
   additional accumulator in a *different* runner.
2. **Burn-in happens at collection, not in the dynamics.** Every one of the
   `nBurn + nSamples` iterations runs the same step. The line
   `if k ≤ nSamples then acc.push r.params else acc` drops the first `nBurn`
   outputs, when the chain still remembers `init = #[0.0]`.
3. **`termination_by k` proves termination.** `loop (k - 1) ...` decreases a
   natural number, so Lean compiles the recursion to an honest loop.

> [!NOTE]
> **Definition (`runChainDetailed`).** The diagnostic variant adds one count:
>
> ```lean
> let accA := if r.accepted then accA + 1 else accA
> ```
>
> It returns `(samples, acceptedCount, totalSteps, generator)`. The transition
> loop is otherwise the same, which is the point: collecting metadata must not
> change inference. `MetropolisMain.lean` reports `acceptedCount / totalSteps`
> over all 7000 iterations; for the seeded run the printed rate is `0.473`.

`MetropolisMain.lean` then folds the collected samples to compute mean and
standard deviation. Those numbers are estimates of $E[\mu\mid x]$ and
$\sqrt{\operatorname{Var}(\mu\mid x)}$, not proofs that the chain converged.

---

## 8. Proven vs. declared

| Fact | Status | Where |
|---|---|---|
| `Model` is an unnormalized log density, executable at `Float` | implemented | `MetropolisSolver.lean`, `BayesDensity.lean` |
| Bayes equation `p(μ|x) = exp(logU(μ))/Z` with grid `Z` | implemented | `BayesDensity.lean`, `bayes-density` executable |
| `metropolis.step` proposes and accepts as described | implemented | `MetropolisSolver.lean` |
| `runChain` burns in and collects; `runChainDetailed` counts acceptances | implemented | `MetropolisSolver.lean` |
| subtracting `log Z` does not change the decision | **proved**, no `sorry` | `MetropolisProofs.lean` |
| multiplying densities by `1/Z` does not change their ratio | **proved**, no `sorry` | `ratio_rat` |
| proposal is symmetric, so Hastings ratio is 1 | mathematical argument in §6 | not formalized |
| chain has the posterior as stationary distribution | explained | not formalized |
| convergence / mixing diagnostics | acceptance count only | R̂ and ESS planned |
| Burn-in is long enough | assumed by a fixed `nBurn` | no detector |

---

## 9. Exercises

Run each from `cd lean && lake build && lake exe metropolis`.

1. **Tune `σ`.** Change `metropolis 0.3` to `metropolis 1.0` in
   `MetropolisMain.lean`. Watch the acceptance rate drop and the posterior
   estimate get noisier. Find a value near `0.44`.
2. **Change the prior.** Replace `25.0` with `1.0`, rebuild, and explain the
   change in posterior standard deviation.
3. **Two parameters.** Make the state `#[μ, logσ]` and extend `model` so
   `σ = Float.exp logσ`. The sampler already picks a coordinate at random.
4. **Thin the chain.** Add a counter to `runChain` and keep every fifth sample.
   Compare the posterior mean with the unthinned run.
5. **Swap the solver.** Replace `metropolis 0.3` with
   `Brane.Langevin.mala 0.1 grad` or `Brane.Langevin.hmc 0.1 20 grad`. The
   runner must not change. See [`langevin-dynamics.md`](langevin-dynamics.md).
6. **Prove the finite-state version.** State detailed balance for a finite
   type and prove that a symmetric proposal with `min 1 (π y / π x)` satisfies
   it. This is the missing theorem in §8.

---

## 10. Cheat sheet: concept ↔ Lean name

| Concept | Lean name | File |
|---|---|---|
| unnormalized log posterior | `Model`, `logU`, `model` | `MetropolisSolver.lean`, `BayesDensity.lean` |
| posterior density `exp(logU)/Z` | `unnormalizedPosterior`, `evidenceGrid`, `posteriorGrid` | `BayesDensity.lean` |
| one move | `StepFn`, `Solver.step` | `MetropolisSolver.lean` |
| random-walk proposal | `randNat`, `randNormal`, `set!` | `MetropolisSolver.lean` |
| log-space coin flip | `Float.log u < (logp' - logp)` | `metropolis` |
| accepted flag / generator threading | `StepResult` | `MetropolisSolver.lean` |
| inference loop | `runChain` | `MetropolisSolver.lean` |
| acceptance diagnostic | `runChainDetailed` | `MetropolisSolver.lean` |
| `Z` cancellation | `posterior_diff_rat`, `ratio_rat` | `MetropolisProofs.lean` |

---

## References

* The workflow frame: [`bayesian-workflow.md`](bayesian-workflow.md).
* The sampler landscape: [`metropolis-samplers.md`](metropolis-samplers.md).
* The implemented gradient samplers: [`langevin-dynamics.md`](langevin-dynamics.md).
* A. Gelman, A. Vehtari et al.,
  [*Bayesian Workflow*](https://avehtari.github.io/Bayesian-Workflow/).

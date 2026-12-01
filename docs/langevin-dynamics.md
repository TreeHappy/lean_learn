# Langevin dynamics, MALA, and HMC

Chapter 1 of the Metropolis track built a sampler that proposes a random step
and accepts it with a carefully chosen probability. Chapter 2 asked why any
other sampler exists. This chapter answers that question with the two most
common "informed" proposals, both of which come from continuous-time processes:

- **Langevin dynamics** is an ODE plus noise. One discretised step gives the
  MALA proposal; a Metropolis correction repairs the discretisation error.
- **Hamiltonian dynamics** is the symplectic flow of
  [`hamiltonian-mechanics.md`](hamiltonian-mechanics.md). Several leapfrog
  steps give the HMC proposal; again a Metropolis correction repairs the
  integration error.

The Lean companion is
[`lean/Brane/Langevin.lean`](../lean/Brane/Langevin.lean), namespace
`Brane.Langevin`. It reuses the `Solver` interface from
[`MetropolisSolver.lean`](../lean/Brane/MetropolisSolver.lean), so `mala` and
`hmc` plug into the same `runChain` as `metropolis`. This is the computation
branch of [`bayesian-workflow.md`](bayesian-workflow.md): it is what you reach
for when the sampled chain mixes too slowly, not when the model itself is wrong.

> [!NOTE]
> **The one-sentence version.** Diffusion and Hamiltonian flow are two ways
> to turn "which way is uphill?" into a proposal that moves further per
> accepted step than a blind random walk.

---

## 1. From an ODE to an SDE

The numerical chapter wrote an ODE as `dX/dt = b(X)`. A **stochastic
differential equation** adds a noise term:

$$
dX_t = b(X_t)\,dt + \sigma(X_t)\,dW_t.
$$

Here `W_t` is Brownian motion, and `dW_t` has standard deviation `√dt`. An
**Euler–Maruyama** step is the direct analogue of explicit Euler:

$$
X_{n+1} = X_n + b(X_n)\,\Delta t
          + \sigma(X_n)\,\sqrt{\Delta t}\,\xi_n,
\qquad \xi_n \sim N(0,1).
$$

In Lean this is `Brane.Langevin.emStep`. The existing `randNormal` helper
supplies `ξ`; no new probability theory is needed to *run* it.

| Object | ODE | SDE |
|---|---|---|
| rule | `ẋ = b(x)` | `dX = b(X)dt + σ(X)dW` |
| one step | `x + h·b(x)` | `x + h·b(x) + √h·σ(x)·ξ` |
| deterministic? | yes | no |
| stationary behaviour | equilibrium point | stationary *distribution* |

---

## 2. The Langevin equation and its invariant density

For a target density `π(θ) ∝ exp(-U(θ))` at inverse temperature `β`, the
**Langevin SDE** is

$$
d\theta_t = -\frac{1}{\beta}\nabla U(\theta_t)\,dt
            + \sqrt{\frac{2}{\beta}}\,dW_t.
$$

Equivalently, with the log-density `log π = -U + const`,

$$
d\theta_t = \nabla\log\pi(\theta_t)\,dt + \sqrt{2}\,dW_t
\quad(\beta=1).
$$

The drift pulls toward high probability; the noise explores. Their balance
makes `π` the invariant density. This is the continuous-time reason MALA is
correct; in the code we still need a Metropolis correction because we take a
finite Euler step.

The two pieces are `Brane.Langevin.langevinDrift` and
`Brane.Langevin.langevinDiffusion`.

### The Ornstein–Uhlenbeck process

The simplest example is quadratic `U(x) = κx²/2`, giving the linear SDE

$$
dX = -κX\,dt + σ\,dW.
$$

Its exact transition is an AR(1) update:

```lean
noncomputable def ouStep (κ σ dt x ξ : ℝ) : ℝ :=
  let decay := Real.exp (-κ * dt)
  decay * x + σ * Real.sqrt ((1 - decay * decay) / (2 * κ)) * ξ
```

If `X` has variance `v` and `ξ` has variance `1`, the next variance is

```lean
def ouVarianceStep (a b v : ℝ) : ℝ := a * a * v + b * b
```

and the module proves its fixed point:

```lean
theorem ouVariance_fixed (a b v : ℝ) (ha : a * a ≠ 1) :
    ouVarianceStep a b v = v ↔ v = b * b / (1 - a * a)
```

For the OU step, `a = exp(-κdt)` and `b² = σ²(1-a²)/(2κ)`, so the stationary
variance is `σ²/(2κ)` — exactly the variance of the Gibbs density
`∝ exp(-κx²/σ²)`.

---

## 3. MALA: one Langevin step plus a correction

The proposal is the Euler–Maruyama step at `β=1` with step size `h`:

$$
\theta' = \theta + h\nabla\log\pi(\theta) + \sqrt{2h}\,\xi,
\qquad \xi\sim N(0,I).
$$

In Lean:

```lean
def malaProposal (h : Float) (grad : GradModel) (θ ξ : Array Float) : Array Float :=
  addVec (addVec θ (scale h (grad θ))) (scale (Float.sqrt (2 * h)) ξ)
```

Because the proposal is a shifted Gaussian, its density is

$$
q(\theta' \mid \theta) = N\bigl(\theta + h\nabla\log\pi(\theta),\; 2h\bigr),
$$

which is **not symmetric**. The Metropolis acceptance ratio therefore needs
the Hastings correction from Chapter 2:

$$
\log q(\theta\mid\theta') - \log q(\theta'\mid\theta)
= \frac{\|\theta' - \theta - h\nabla\log\pi(\theta)\|²
      - \|\theta - \theta' - h\nabla\log\pi(\theta')\|²}{4h}.
$$

The constants of the Gaussian cancel; that is `Brane.Langevin.logProposalRatio`.
The solver is

```lean
def mala (h : Float) (grad : GradModel) : Solver
```

with the same `step` signature as `metropolis`. The only new input the user
must supply is the gradient of the log-posterior.

**Why the correction matters.** Without it, the chain has the wrong invariant
distribution: the Euler step biases the drift. With it, detailed balance is
restored and MALA targets exactly `π`, for any `h` for which the proposal is
well-defined. Small `h` still means a higher acceptance rate.

---

## 4. HMC: the Hamiltonian proposal

MALA takes one short drift step. HMC instead runs the Hamiltonian flow for a
while before making one decision. The energy is

$$
H(\theta,p) = -\log\pi(\theta) + \tfrac12\|p\|²,
$$

with `p ~ N(0,I)` refreshed at every iteration. The force is `∇logπ`, so the
leapfrog step is

$$
\begin{aligned}
p_{1/2} &= p + \tfrac h2 \nabla\log\pi(\theta),\\
\theta' &= \theta + h\,p_{1/2},\\
p' &= p_{1/2} + \tfrac h2 \nabla\log\pi(\theta').
\end{aligned}
$$

This is `Brane.Langevin.leapfrog` — the array version of
`Brane.Ham.stormerVerlet`. After `L` such steps, accept with

$$
\alpha = \min\bigl(1,\ \exp(H_{\text{old}} - H_{\text{new}})\bigr).
$$

The solver is `Brane.Langevin.hmc h L grad`. The acceptance test is the same
shape as Metropolis, but the proposal is a long, nearly energy-preserving
trajectory rather than a short random jump.

| Sampler | Proposal | Gradient? | Typical move |
|---|---|---|---|
| random-walk Metropolis | `θ + N(0,σ²)` | no | short, isotropic |
| MALA | one drifted Gaussian step | yes | short, uphill-informed |
| HMC | `L` leapfrog steps + fresh momentum | yes | long, along energy level sets |

The two tracks meet here: the symplectic determinant-one calculation in
[`hamiltonian-mechanics.md`](hamiltonian-mechanics.md) is the reason HMC's
acceptance stays high as `L` grows.

---

## Exercises

1. Implement `grad` for the normal-mean model from Chapter 1:
   `log π(μ) = -μ²/(2·25) - Σ(x_i-μ)²/2`, and run both `mala` and `hmc`
   through `runChain` on the same data.
2. For `h` large, MALA's proposal can drift into regions where `log π` is tiny.
   Observe how the acceptance rate falls and compare with HMC at the same `h`.
3. Check `ouVariance_fixed` numerically: take `a = exp(-κdt)` and
   `b = sqrt(σ²(1-a²)/(2κ))`, then iterate `ouVarianceStep` from `v=0` and
   watch it converge to `σ²/(2κ)`.
4. Show that setting `L=1` in `hmc` is not the same as `mala`: the momentum is
   discarded after the leapfrog step in HMC, and the acceptance ratios differ.

## Deliberate gaps

- Stationarity and ergodicity are *explained*, not proved. Mathlib's measure
  theory could host a detailed-balance proof; the finite-array code here is
  executable first.
- The `Float` samplers inherit the generator limitations of `MetropolisSolver`
  (deterministic seeding, Box–Muller normals). There is no `ℝ` or measure
  version of the SDE yet.
- Adaptive step size, U-turn criteria (NUTS), and preconditioning matrices are
  not implemented.
- The continuous-time invariant-density theorem for the Langevin SDE is the
  main statement left for a future measure-theoretic companion.

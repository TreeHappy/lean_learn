# Hamiltonian mechanics and symplectic integrators

The variational chapter derived the Euler–Lagrange equation from a stationary
action. This chapter changes coordinates on the same problem. Instead of a
path `q(t)` and a velocity `q̇(t)`, we track a **phase point** `(q, p)` — a
position and a momentum. The reward is that the flow becomes a geometry
preserving flow, and the numerical schemes that respect that geometry behave
much better over long runs than Euler or RK4.

The Lean companion is
[`lean/Brane/Hamiltonian.lean`](../lean/Brane/Hamiltonian.lean), namespace
`Brane.Ham`. Read [`ode-numerics.md`](ode-numerics.md) for the one-step methods
this chapter improves on, and
[`calculus-of-variations.md`](calculus-of-variations.md) for the Lagrangian
starting point. The payoff for sampling is in
[`langevin-dynamics.md`](langevin-dynamics.md), and its place in the wider
inference loop is in [`bayesian-workflow.md`](bayesian-workflow.md).

> [!NOTE]
> **The one-sentence version.** Hamiltonian mechanics puts position and
> momentum on equal footing; symplectic integrators take steps that preserve
> the area form on that phase plane, so a nearby energy stays nearly constant
> forever instead of drifting.

---

## 1. From a Lagrangian to a Hamiltonian

A Lagrangian is a function `L(q, q̇)`; the action `∫ L dt` is stationary on
physical paths. Define the **conjugate momentum**

$$
p = \frac{\partial L}{\partial \dot q},
$$

and the **Hamiltonian** by the Legendre transform

$$
H(q,p) = p\,\dot q - L(q,\dot q),
$$

where `q̇` is solved for in terms of `p`. For the mechanical Lagrangians in
the variational notes, `L = T(q̇) - V(q)` with `T = m q̇²/2`, so `p = m q̇` and

$$
H(q,p) = \frac{p^2}{2m} + V(q).
$$

That separable form is the one used everywhere below: `T(p)` is kinetic
energy, `V(q)` is potential energy, and the force is `f(q) = -V'(q)`.

| Object | Lagrangian view | Hamiltonian view |
|---|---|---|
| state | `(q, q̇)` | `(q, p)` |
| law | `d/dt (∂L/∂q̇) = ∂L/∂q` | `q̇ = ∂H/∂p`, `ṗ = -∂H/∂q` |
| energy | `q̇·∂L/∂q̇ - L` | `H` |
| numerical method | Euler / RK4 on `(q, q̇)` | symplectic Euler / Verlet on `(q, p)` |

---

## 2. The symplectic form and Hamilton's equation

For one canonical pair, the phase plane is `ℝ × ℝ`. The **symplectic form** is
the oriented area of two tangent vectors:

```lean
def omega (u v : Phase) : ℝ := u.1 * v.2 - u.2 * v.1
```

It is skew (`ω(v,u) = -ω(u,v)`), bilinear, and zero on a vector with itself.
Hamilton's vector field is

$$
X_H(q,p) = \bigl(\partial_p H,\; -\partial_q H\bigr).
$$

In Lean this is `Brane.Ham.hamiltonianField`, with partial derivatives read
off from `fderiv`. The **Poisson bracket** of two observables is

$$
\{F, G\} = \omega(X_F, X_G)
         = \partial_q F\,\partial_p G - \partial_p F\,\partial_q G,
$$

implemented as `Brane.Ham.poisson`. Two facts are proved there:

```lean
theorem poisson_skew (F G : Phase → ℝ) (z : Phase) :
    poisson G F z = -poisson F G z

theorem energy_conserved (H : Phase → ℝ) (z : Phase) :
    alongFlow H H z = 0
```

The second is `{H, H} = 0`: the derivative of energy along Hamilton's own
flow vanishes. This is the continuous reason a good integrator should respect
energy.

**Liouville's theorem** says the flow also preserves `ω`, hence area in the
plane. For a linear map `M = [[a,b],[c,d]]` this reduces to a familiar test:

```lean
theorem LinMap.preserves_omega_iff_det (M : LinMap) :
    (∀ u v : Phase, omega (M.apply u) (M.apply v) = omega u v) ↔ M.det = 1
```

Thus "symplectic" in two dimensions means "determinant one". The proof evaluates the identity on the
basis vectors `(1,0)` and `(0,1)` and expands with `ring`.

---

## 3. Why RK4 is not enough

[RK4](ode-numerics.md) has local error `O(h⁵)`, so over a fixed time interval
it is very accurate. But over *very long* intervals a small per-step energy
error accumulates. For a harmonic oscillator, RK4 slowly spirals inward;
explicit Euler spirals outward. A symplectic method instead makes the point
move on a closed curve — the level set of a **modified energy** `H̃ = H + O(h²)`.

The distinction is not about accuracy at one step. It is about the qualitative
shape of the error after a million steps. This is what matters for a planet
orbit, a marble rolling for a long time, or a Hamiltonian proposal in MCMC.

---

## 4. Two symplectic one-step methods

Write `τ(p) = T'(p)` and `f(q) = -V'(q)`. Both methods are *splittings*: they
solve the kinetic and potential flows alternately instead of approximating the
whole vector field at once.

### 4.1 Symplectic Euler

Update momentum using the old position, then position using the new momentum:

$$
p' = p + h f(q), \qquad q' = q + h\,\tau(p').
$$

```lean
def symplecticEuler (τ f : ℝ → ℝ) (z : Phase) (h : ℝ) : Phase :=
  let p' := z.2 + h * f z.1
  (z.1 + h * τ p', p')
```

For the harmonic oscillator `H = p²/2 + kq²/2`, we have `τ(p)=p` and
`f(q)=-kq`, so the update is linear:

$$
\begin{pmatrix}q'\\p'\end{pmatrix}
=
\begin{pmatrix}1-h²k & h\\ -hk & 1\end{pmatrix}
\begin{pmatrix}q\\p\end{pmatrix}.
$$

Its determinant is `1`, proved as `harmonicSymplecticEuler_det`.

### 4.2 Störmer–Verlet (leapfrog)

Kick, drift, kick:

$$
p_{1/2} = p + \tfrac h2 f(q), \qquad
q' = q + h\,\tau(p_{1/2}), \qquad
p' = p_{1/2} + \tfrac h2 f(q').
$$

For the harmonic oscillator the matrix has `a = 1 - h²k/2` in both diagonal
slots and off-diagonals `h` and `-hk(1+a)/2`:

```lean
def harmonicVerlet (k h : ℝ) : LinMap :=
  let a := 1 - h * h * k / 2
  ⟨a, h, -h * k * (1 + a) / 2, a⟩
```

Two exact statements are proved in the module:

```lean
theorem harmonicVerlet_det (k h : ℝ) : (harmonicVerlet k h).det = 1

theorem harmonicVerlet_energy (k h q p : ℝ) :
    verletEnergy k h ((harmonicVerlet k h).apply (q, p)).1
      ((harmonicVerlet k h).apply (q, p)).2 = verletEnergy k h q p
```

The conserved quantity is

$$
\tilde H(q,p) = \frac{k(1-h²k/4)\,q² + p²}{2(1-h²k/4)}
             = \frac{p²}{2} + \frac{kq²}{2}
               + \frac{h²k}{8(1-h²k/4)}\,p².
$$

So Verlet conserves the true energy plus a computable `O(h²)` correction.
That is the precise version of the usual slogan "symplectic methods conserve
energy" — they conserve a *nearby* Hamiltonian exactly.

---

## 5. Back to the sampler zoo

Hamiltonian Monte Carlo uses exactly this leapfrog step, with

$$
q = \theta,\qquad p \sim N(0,I),\qquad
V(\theta) = -\log \pi(\theta),\qquad T(p) = \tfrac12\|p\|².
$$

The proposal is `L` leapfrog steps starting from a fresh momentum. Because
the integrator nearly preserves `H`, the Metropolis acceptance probability is
usually close to one. The sampler itself is in
[`Brane.Langevin`](../lean/Brane/Langevin.lean) and the story is told in
[`langevin-dynamics.md`](langevin-dynamics.md).

---

## Exercises

1. Compute the symplectic Euler matrix for a particle of mass `m`:
   `τ(p) = p/m`. Show its determinant is still `1`.
2. Verify `harmonicVerlet_energy` numerically for `k=1`, `h=0.1`, starting
   from `(q,p)=(1,0)` and iterating a few steps.
3. Show that explicit Euler on the harmonic oscillator has determinant
   `1 + h²k`, so it expands phase-space area. Relate this to the outward
   spiral observed in the numerical chapter.
4. Why does a symplectic method need a *separable* Hamiltonian for the cheap
   splitting used here? What goes wrong if `T` depends on `q`?

## Deliberate gaps

- Only one canonical pair is formalised. The `d`-dimensional symplectic form
  and general symplectic maps are not in Mathlib as a ready-made API here.
- The Jacobian proof of symplecticness for nonlinear `τ, f` needs `fderiv`
  chain rules; we prove the determinant-one statement for linear maps and
  leave the general computation as an exercise.
- Backward error analysis (`H̃` as a formal power series in `h`) is stated, not
  formalised.

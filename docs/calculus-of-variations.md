# Calculus of variations, Lagrange multipliers, and Euler–Lagrange

Ordinary optimization asks for a point $p$ that minimises a function $f(p)$.
The **calculus of variations** asks for a *function* $q(t)$ that minimises a
**functional**, usually an integral such as

```math
S[q] = \int_a^b L(t, q(t), \dot q(t))\, dt .
```

The function $L$ is called the **Lagrangian**. The same idea appears twice in
this repository:

* **Lagrange multipliers** handle a finite-dimensional optimum with
  constraints — for example, the shortest distance from a point to a curve.
* **The Euler–Lagrange equation** is what "derivative equals zero" becomes
  when the variable is a whole path.

The Lean companion is
[`lean/Brane/VariationalCalculus.lean`](../lean/Brane/VariationalCalculus.lean),
namespace `Brane.VarCalc`. It proves a coordinate version of the Lagrange
multiplier theorem and the **discrete** Euler–Lagrange equation for a sampled
path. The continuous derivation below is the paper version of that code.

> [!NOTE]
> **Where to go next.** For geodesics computed on a graph surface, see
> [`shooting-method.md`](shooting-method.md). For the connection-theoretic
> reading of the same paths, see [`connections.md`](connections.md). For the
> ODE integrators used to march the resulting equations forward, see
> [`ode-numerics.md`](ode-numerics.md). For the Hamiltonian rewriting of the
> same variational problem and integrators that respect its geometry, see
> [`hamiltonian-mechanics.md`](hamiltonian-mechanics.md).

---

## 1. Finite-dimensional optimization: Fermat and Lagrange

### Fermat's theorem

If $f : \mathbb{R} \to \mathbb{R}$ is differentiable and has a local extremum
at an *interior* point $x_0$, then

```math
f'(x_0) = 0 .
```

This is `IsLocalMin.hasDerivAt_eq_zero` / `IsLocalMax.hasDerivAt_eq_zero` in
Mathlib, and it is the engine behind everything in this note. The word
**interior** matters: at an endpoint of the allowed domain the derivative need
not vanish.

### Adding one equality constraint

Suppose we want to extremise $\phi(p)$ subject to $\psi(p) = c$, with
$\nabla\psi(p) \neq 0$. The level set $\psi^{-1}(c)$ is a curve, and any
velocity $v$ tangent to it satisfies

```math
\nabla\psi(p) \cdot v = 0 .
```

If $p$ is a constrained extremum, then $\phi$ restricted to that curve also
has zero derivative, so $\nabla\phi(p) \cdot v = 0$ for every such $v$. In the
plane, the vectors orthogonal to $\nabla\psi(p)$ form a line, and
$\nabla\phi(p)$ must lie on it. Hence there is a number $\lambda$ with

```math
\nabla\phi(p) = \lambda\, \nabla\psi(p) .
```

The scalar $\lambda$ is the **Lagrange multiplier**. For several constraints
$\psi_1(p) = c_1, \ldots, \psi_m(p) = c_m$ the same picture gives

```math
\nabla\phi(p) = \sum_{i=1}^m \lambda_i\, \nabla\psi_i(p) .
```

The clean hypothesis is a *constraint qualification*: the constraint
gradients must be independent at the optimum. Without it, the multipliers
may fail to exist or may not be unique. Mathlib's general statement
(`IsLocalExtrOn.exists_multipliers_of_hasStrictFDerivAt`) says that the
derivatives are linearly dependent; our plane version assumes
$\nabla\psi(p) \neq 0$ to turn that into an explicit $\lambda$.

### Worked example: a rectangle with fixed perimeter

Let the side lengths be $x, y > 0$ and fix their sum $x + y = s$ (that is,
perimeter $2s$). Maximise the area $\phi(x,y) = xy$. Here $\nabla\phi = (y, x)$
and $\nabla\psi = (1,1)$, so the multiplier condition is

```math
(y, x) = \lambda (1, 1) \quad\Longrightarrow\quad x = y = \lambda .
```

The constraint then gives $x = y = s/2$ and $\lambda = s/2$. Along the
constraint the area is $x(s-x)$, whose second derivative is $-2 < 0$, so this
stationary point really is the maximum. The same algebra solves the
quadratic problem: minimise $x^2 + 2y^2$ subject to $x + y = 3$; the
conditions $2x = \lambda$, $4y = \lambda$ give $x = 2y$, hence $(x,y) = (2,1)$.

> [!IMPORTANT]
> **Stationary is not automatically optimal.** Lagrange's condition is
> *necessary*, not sufficient. After finding candidates you still need a
> second-derivative test, a convexity argument, or a comparison of boundary
> cases. The rectangle example uses the second derivative of $x(s-x)$.

---

## 2. From points to paths: the first variation

Replace the finite vector $p$ by a path $q : [a,b] \to \mathbb{R}$ with fixed
endpoints $q(a) = q_a$ and $q(b) = q_b$. Consider the **action functional**

```math
S[q] = \int_a^b L(t, q(t), \dot q(t))\, dt .
```

Perturb the path by a small amount in a direction $\eta$ that vanishes at the
endpoints:

```math
q_\varepsilon(t) = q(t) + \varepsilon \eta(t), \qquad \eta(a) = \eta(b) = 0 .
```

The function $\eta$ is a **variation**. Differentiate $S[q_\varepsilon]$ with
respect to $\varepsilon$ at $\varepsilon = 0$:

```math
\delta S[\eta]
  = \int_a^b \left( \frac{\partial L}{\partial q}\,\eta
                    + \frac{\partial L}{\partial \dot q}\,\dot\eta \right) dt .
```

Now integrate the second term by parts. The boundary term vanishes because
$\eta(a) = \eta(b) = 0$:

```math
\int_a^b \frac{\partial L}{\partial \dot q}\,\dot\eta\, dt
  = \Big[ \frac{\partial L}{\partial \dot q}\,\eta \Big]_a^b
    - \int_a^b \frac{d}{dt}\!\left(\frac{\partial L}{\partial \dot q}\right)\eta\, dt
  = - \int_a^b \frac{d}{dt}\!\left(\frac{\partial L}{\partial \dot q}\right)\eta\, dt .
```

Therefore

```math
\delta S[\eta]
  = \int_a^b \left(
      \frac{\partial L}{\partial q}
      - \frac{d}{dt}\frac{\partial L}{\partial \dot q}
    \right) \eta(t)\, dt .
```

If $q$ is a local minimum of $S$, this must be zero for every admissible
$\eta$. The fundamental lemma of the calculus of variations then forces the
bracket to vanish point by point:

```math
\boxed{\;
  \frac{\partial L}{\partial q}
  - \frac{d}{dt}\frac{\partial L}{\partial \dot q} = 0
\;}
```

This is the **Euler–Lagrange equation**. It is the exact analogue of
$f'(x_0) = 0$: the derivative of the action vanishes in every allowed
direction.

---

## 3. Three Lagrangians worth knowing

### 3.1 Shortest path in the plane

For a graph $y(x)$, arc length is

```math
S[y] = \int_a^b \sqrt{1 + (y')^2}\, dx,
\qquad L(y, y') = \sqrt{1 + (y')^2} .
```

Here $\partial L/\partial y = 0$ and
$\partial L/\partial y' = y'/\sqrt{1+(y')^2}$. The Euler–Lagrange equation
says this quantity is constant, which forces $y'$ to be constant. The
shortest path between two planar points is a straight line — as expected.

### 3.2 Harmonic oscillator

For mass $m$ and spring constant $k$,

```math
L(q, \dot q) = \tfrac12 m \dot q^{\,2} - \tfrac12 k q^2 .
```

Then $\partial L/\partial q = -kq$, $\partial L/\partial \dot q = m\dot q$,
and the Euler–Lagrange equation becomes

```math
m\ddot q + kq = 0 .
```

In the discretisation used by the code, with step $h$ and Lagrangian
$L(a,b) = \frac{(b-a)^2}{2h^2} - \frac{a^2}{2}$, the two partial derivatives
at an interior vertex $q_j$ are

```math
\partial_2 L(q_{j-1}, q_j) = \frac{q_j - q_{j-1}}{h^2}, \qquad
\partial_1 L(q_j, q_{j+1}) = -\frac{q_{j+1} - q_j}{h^2} - q_j .
```

Setting their sum to zero gives the familiar recurrence

```math
q_{j+1} - 2q_j + q_{j-1} + h^2 q_j = 0 ,
```

which is the centred-difference form of $\ddot q + q = 0$.

### 3.3 Geodesics on a graph surface

Let the surface be the graph of a height function $h(x,y)$ and parametrise a
curve by $p(t) = (x(t), y(t))$. Minimising kinetic energy

```math
S[p] = \tfrac12 \int \bigl( \|\dot p\|^2 + (\nabla h(p)\cdot \dot p)^2 \bigr)\, dt
```

produces the same unparametrised curves as minimising length (energy removes
the freedom to change speed along the path). Carrying out the Euler–Lagrange
computation yields

```math
g\,\ddot p + (\dot p^{\mathsf T} H \dot p)\, \nabla h = 0 ,
```

where $g = J^{\mathsf T}J$ is the Gram matrix and $H$ the Hessian. This is
precisely the geodesic equation solved by `Brane.Shoot.geoAccel` in
[`shooting-method.md`](shooting-method.md). The connection interpretation —
$\ddot p^k + \Gamma^k{}_{ij}\dot p^i\dot p^j = 0$ — is in
[`connections.md`](connections.md).

---

## 4. Constraints inside the variational problem

A variational problem can itself be constrained. Given a pointwise condition
$g(t, q(t)) = 0$, introduce one multiplier **function** $\lambda(t)$ and
extremise the augmented action

```math
\tilde S[q, \lambda]
  = \int_a^b \bigl( L(t,q,\dot q) + \lambda(t)\, g(t,q) \bigr)\, dt .
```

Varying $\lambda$ recovers the constraint $g(t,q) = 0$. Varying $q$ gives

```math
\frac{\partial L}{\partial q} + \lambda \frac{\partial g}{\partial q}
  - \frac{d}{dt}\frac{\partial L}{\partial \dot q} = 0 .
```

So $\lambda(t)$ is a continuum of Lagrange multipliers, one for each time.
This is the same geometry as §1: the admissible variations are those tangent
to the constraint, and the multiplier measures the force needed to keep the
path on the constraint surface.

For the graph surface, take the ambient constraint
$G(x,y,z) = z - h(x,y) = 0$. Eliminating its multiplier leaves exactly the
normal-acceleration condition used in `shooting-method.md`: the lifted
acceleration has no tangential component. That is why geodesics can be
described in three equivalent ways — as stationary paths of the energy, as
solutions of the Christoffel geodesic equation, or as constrained
optimisation in $\mathbb{R}^3$.

---

## 5. What the Lean code proves

The code stays finite-dimensional, where derivatives are ordinary `deriv`
facts rather than integrals. A path is a function `q : ℕ → ℝ` with vertices
`q 0, ..., q N`. Varying the interior vertex `q j` means replacing it by `x`:

```lean
noncomputable def vary (q : ℕ → ℝ) (j : ℕ) (x : ℝ) : ℕ → ℝ :=
  fun k => if k = j then x else q k

noncomputable def action (L : ℝ → ℝ → ℝ) (dt : ℝ) (N : ℕ) (q : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, L (q k) (q (k + 1)) * dt
```

Only the edges $k = j-1$ and $k = j$ change. The theorem differentiates the
sum term by term (`HasDerivAt.sum`), applies Fermat's theorem
(`IsLocalMin.hasDerivAt_eq_zero`), and divides out the nonzero step `dt`:

```lean
theorem discreteEulerLagrange
    (L : ℝ → ℝ → ℝ) (dt : ℝ) (N j : ℕ) (q : ℕ → ℝ)
    (hj0 : 0 < j) (hjN : j < N) (hdt : dt ≠ 0)
    (hprev : DifferentiableAt ℝ (fun y => L (q (j - 1)) y) (q j))
    (hnext : DifferentiableAt ℝ (fun x => L x (q (j + 1))) (q j))
    (hmin : IsLocalMin (fun x => action L dt N (vary q j x)) (q j)) :
    deriv (fun y => L (q (j - 1)) y) (q j) +
      deriv (fun x => L x (q (j + 1))) (q j) = 0
```

This is the discrete statement

```math
\partial_2 L(q_{j-1}, q_j) + \partial_1 L(q_j, q_{j+1}) = 0 .
```

The multiplier side is the other theorem in the module:

```lean
theorem lagrange_multiplier_plane
    (φ ψ : Point → ℝ) (p : Point)
    (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ)
    (hextr : IsLocalExtrOn φ {q | ψ q = ψ p} p)
    (hψ' : fderiv ℝ ψ p ≠ 0) :
    ∃ lam : ℝ, gradient φ p = (lam * (gradient ψ p).1, lam * (gradient ψ p).2)
```

`Point` is `ℝ × ℝ` and `gradient φ p` is the pair of directional derivatives
of the Fréchet derivative in the coordinate directions. The proof invokes
Mathlib's Lagrange multiplier theorem and specialises its two multipliers to
one ratio. Both theorems are proved: no new `sorry`s are introduced.

```console
cd lean
lake env lean Brane/VariationalCalculus.lean   # check this file alone
lake build                                     # or the whole package
```

---

## 6. Exercises

1. **Catenary.** A hanging chain minimises
   $S[y] = \int y\sqrt{1+(y')^2}\, dx$ with fixed endpoints. Derive its
   Euler–Lagrange equation and check that $y = a\cosh((x-b)/a)$ solves it.
2. **Brachistochrone.** The travel time of a bead sliding under gravity is
   $\int \sqrt{(1+(y')^2)/(2gy)}\, dx$. Since $L$ has no explicit $x$, derive
   the first integral $L - y'\partial L/\partial y' = \text{const}$ and show
   the minimiser is a cycloid.
3. **Several constraints.** Repeat the rectangle example with the additional
   constraint that the rectangle is a square. What happens to the multiplier
   when the constraints are dependent?
4. **From discrete to continuous.** Apply `discreteEulerLagrange` to the
   harmonic Lagrangian in §3.2 and derive the recurrence. Then show that the
   recurrence converges to $\ddot q + q = 0$ as $h \to 0$.
5. **Second variation.** For the rectangle example, compute the second
   derivative of $x(s-x)$ at $x = s/2$ and explain why it rules out a maximum
   being merely stationary.

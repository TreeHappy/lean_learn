# Chapter 4 — Wasserstein distance: the cost of moving dirt

> Chapter 3 compared distributions by **information**: how many extra nats of
> surprise does model $q$ cost when the truth is $p$? That question produced
> KL divergence, which is asymmetric, unbounded, and blind to geometry.
>
> This chapter compares distributions by **transport**: how much work does it
> take to turn one pile of probability mass into the other? The answer is the
> **Wasserstein distance**, the mathematics behind earth-mover distances,
> optimal transport, and Wasserstein GANs.
>
> **Spoiler, because this is a common misconception:** Wasserstein distance is
> **not** a special case of KL divergence, and KL is not a special case of
> Wasserstein. They are different constructions that happen to be linked by
> inequalities. §4.6 makes this precise.

This chapter is the geometric lens of
[`bayesian-workflow.md`](bayesian-workflow.md): after fitting a model, KL and
Wasserstein answer different questions about how the fitted distribution
disagrees with another one.

---

## §4.1 The picture: two piles of dirt

Imagine two piles of sand on a line. Pile $p$ has $p_i$ kilograms at position
$x_i$; pile $q$ has $q_j$ kilograms at position $x_j$. You want to move sand
from $p$ to $q$. Moving one kilogram by distance $d$ costs $d$.

A **transport plan** $\gamma_{ij}$ says how much sand moves from position $i$
to position $j$. It must respect both piles:

```math
\sum_j \gamma_{ij} = p_i,
\qquad
\sum_i \gamma_{ij} = q_j,
\qquad
\gamma_{ij} \ge 0.
```

The total cost of the plan is

```math
\mathrm{cost}(\gamma) = \sum_{i,j} \gamma_{ij}\, d(x_i,x_j).
```

The **Wasserstein-1 distance** is the cheapest possible cost:

```math
W_1(p,q) = \inf_{\gamma} \sum_{i,j} \gamma_{ij}\, d(x_i,x_j).
```

For general $p \ge 1$,

```math
W_p(p,q) = \left(\inf_{\gamma} \sum_{i,j} \gamma_{ij}\, d(x_i,x_j)^p\right)^{1/p}.
```

The infimum is over all **couplings** $\gamma$ with marginals $p$ and $q$. A
coupling is a joint distribution whose two marginals are the two piles.

> **Why "dirt"?** The classical nickname is the **earth mover's distance**:
> the minimum cost of shovelling dirt from one pile to another. It is also the
> cost of transporting supplies from factories to warehouses, which is where
> the name "optimal transport" comes from.

---

## §4.2 Why not just use KL?

KL is a wonderful *information* measure, but it is a poor *geometric* one.
Three concrete failures:

### Failure 1: KL cannot tell near from far

Let $p = \delta_0$ be a point mass at $0$. Compare it with $q = \delta_1$ and
with $q' = \delta_{100}$:

| pair | $D(p \Vert q)$ | $W_1$ |
|---|---:|---:|
| $\delta_0$ vs $\delta_1$ | $+\infty$ | $1$ |
| $\delta_0$ vs $\delta_{100}$ | $+\infty$ | $100$ |

KL says both pairs are infinitely different; it refuses to compare disjoint
supports. Wasserstein says one move is one unit and the other is one hundred
units. Geometry is visible in $W_1$ and invisible in KL.

### Failure 2: KL ignores how the outcomes are arranged

Put three outcomes at positions $0,1,2$ and take

```math
p = (0.5,0.5,0), \qquad q = (1,0,0), \qquad r = (0,0,1).
```

Both $D(p \Vert q)$ and $D(p \Vert r)$ are $+\infty$ (because $q$ and $r$ have
zeros where $p$ has mass), so KL cannot rank them. But

```math
W_1(p,q) = 0.5,
\qquad
W_1(p,r) = 1.5.
```

Moving half the mass one step is cheaper than moving half the mass two steps
and half one step. The ground metric $d$ carries the geometry that KL lacks.

### Failure 3: KL is not even a metric

Chapter 3 showed asymmetry and a triangle-inequality failure. Wasserstein is a
genuine metric: symmetric, zero only on equal distributions, and obeying the
triangle inequality.

---

## §4.3 Wasserstein is a metric

For probability measures with finite $p$-th moments, $W_p$ satisfies:

| axiom | statement |
|---|---|
| nonnegativity | $W_p(p,q) \ge 0$ |
| identity | $W_p(p,q) = 0 \iff p = q$ |
| symmetry | $W_p(p,q) = W_p(q,p)$ |
| triangle | $W_p(p,r) \le W_p(p,q) + W_p(q,r)$ |

So $W_p$ is a true distance on the space of distributions. This is not a
technicality: it means you can use it for clustering, nearest neighbours,
barycentres, and gradient flows without the pathologies of a divergence.

### The dual view (Kantorovich–Rubinstein)

For $W_1$ there is a beautiful alternative formula:

```math
W_1(p,q)
= \sup_{\mathrm{Lip}(f) \le 1} \left(\sum_i f(x_i)p_i - \sum_i f(x_i)q_i\right),
```

where the supremum is over all $1$-Lipschitz functions $f$. In words: the best
way to tell the two distributions apart using a ruler whose slope is at most
one. This "integral probability metric" view is the one used in Wasserstein
GANs: a neural network plays the role of $f$, and the training objective
estimates $W_1$.

---

## §4.4 The one-dimensional formula

On the real line, optimal transport has a closed form. Sort the outcomes and
let $F_p$ and $F_q$ be the cumulative distribution functions. Then

```math
W_1(p,q) = \int_{-\infty}^{\infty} \left|F_p(t) - F_q(t)\right|\,dt.
```

Equivalently, in terms of quantile functions $F^{-1}$,

```math
W_1(p,q) = \int_0^1 \left|F_p^{-1}(u) - F_q^{-1}(u)\right|\,du.
```

The intuition: match the smallest $u$-fraction of $p$ with the smallest
$u$-fraction of $q$, and integrate the horizontal gaps. No optimization is
needed; sorting is enough.

For atoms at $0,1,\dots,n-1$ with unit spacing this becomes

```math
W_1(p,q)
= \sum_{k=0}^{n-2} \left|F_p(k) - F_q(k)\right|.
```

That is exactly the formula formalised as `wasserstein1` in
[`InformationTheory.lean`](../lean/Brane/InformationTheory.lean):

```lean
noncomputable def wasserstein1 (p q : Fin n → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n - 1), |cdf p k - cdf q k|
```

### Worked example

Take $p=(0.1,0.2,0.7)$ and $q=(0.6,0.3,0.1)$ on positions $0,1,2$. The CDFs are

| position | $F_p$ | $F_q$ | gap |
|---:|---:|---:|---:|
| $0$ | $0.1$ | $0.6$ | $0.5$ |
| $1$ | $0.3$ | $0.9$ | $0.6$ |
| $2$ | $1.0$ | $1.0$ | $0$ |

so

```math
W_1(p,q) = 0.5 + 0.6 = 1.1.
```

The transport plan is equally readable: $p$ has too little mass at $0$ and
$1$, and too much at $2$. Move $0.5$ from $2$ to $0$ (cost $1.0$) and $0.1$
from $2$ to $1$ (cost $0.1$), total $1.1$.

For comparison, the executable prints

```text
W₁(p3, q3) = 1.100000
D(p3 ‖ q3) = 1.101868
D(q3 ‖ p3) = 1.002104
```

The numbers happen to be close here, but they measure different things. For
the two-point coin example Chapter 3 used,

```text
W₁(p, q) = 0.400000
```

which equals the total variation distance on two points (see §4.6).

---

## §4.5 Gaussians: a closed form for $W_2$

For one-dimensional Gaussians $p = \mathcal N(\mu_1,\sigma_1^2)$ and
$q = \mathcal N(\mu_2,\sigma_2^2)$,

```math
W_2(p,q) = \sqrt{(\mu_1-\mu_2)^2 + (\sigma_1-\sigma_2)^2}.
```

In higher dimensions, for $p = \mathcal N(\mu_1,\Sigma_1)$ and
$q = \mathcal N(\mu_2,\Sigma_2)$,

```math
W_2^2(p,q)
= \lVert\mu_1-\mu_2\rVert^2
+ \mathrm{tr}\!\left(\Sigma_1+\Sigma_2
-2\left(\Sigma_1^{1/2}\Sigma_2\Sigma_1^{1/2}\right)^{1/2}\right).
```

This is a genuine special case of **Wasserstein**, not of KL. The corresponding
KL formula is

```math
D(p \Vert q)
= \log\frac{\sigma_2}{\sigma_1}
+ \frac{\sigma_1^2+(\mu_1-\mu_2)^2}{2\sigma_2^2}
- \frac12.
```

The executable prints both for three pairs:

| pair | $D(p \Vert q)$ | $D(q \Vert p)$ | $W_2(p,q)$ |
|---|---:|---:|---:|
| $\mathcal N(0,1)$ vs $\mathcal N(1,1)$ | $0.500000$ | $0.500000$ | $1.000000$ |
| $\mathcal N(0,1)$ vs $\mathcal N(0,2)$ | $0.318147$ | $0.806853$ | $1.000000$ |
| $\mathcal N(0,1)$ vs $\mathcal N(0,0.1)$ | $47.197415$ | $1.807585$ | $0.900000$ |

Three lessons:

1. **A shift costs quadratically in KL, linearly in $W_2$.** For a unit shift,
   $D = 0.5$ but $W_2 = 1$. If you move the mean by $t$, then
   $D = t^2/2$ and $W_2 = \lvert t\rvert$.
2. **Widening the model is cheap in forward KL but not in reverse KL.**
   $q = \mathcal N(0,2)$ covers $p = \mathcal N(0,1)$, so
   $D(p \Vert q) = 0.318$ is small; the reverse direction
   $D(q \Vert p) = 0.807$ is larger because $q$ puts mass in the tails where
   $p$ has little.
3. **Narrowing the model is catastrophic in forward KL.** With
   $q = \mathcal N(0,0.1)$, the forward KL is $47.197$ because $q$ assigns
   almost no mass to the body of $p$; the reverse KL is only $1.808$ because
   $p$ still covers $q$. $W_2$, meanwhile, is a modest $0.9$.

This is the same forward/reverse story as Chapter 3, now with explicit numbers.

---

## §4.6 Is Wasserstein a special case of KL?

**No.** Neither divergence contains the other.

| | KL divergence | Wasserstein distance |
|---|---|---|
| construction | information / log-likelihood ratio | optimal transport |
| family | $f$-divergence | optimal-transport cost |
| symmetric | no | yes |
| triangle inequality | no | yes |
| zero iff equal | yes (under positivity) | yes |
| needs overlapping supports | yes (else $+\infty$) | no |
| depends on a ground metric | no | yes |
| invariant under relabelling outcomes | yes | no (unless the metric is) |
| typical units | nats / bits | units of the ground distance |

The confusion is understandable: both answer "how different are these two
distributions?", and both are nonnegative and zero on equality. But they are
different mathematical objects.

### What *is* true: inequalities, not containment

Several sharp inequalities connect them. None says "one is a special case".

**Pinsker's inequality.** Total variation is controlled by KL:

```math
D(p \Vert q) \ge 2\,\mathrm{TV}(p,q)^2,
\qquad
\mathrm{TV}(p,q) = \frac12\sum_i |p_i-q_i|.
```

Equivalently, $\mathrm{TV}(p,q) \le \sqrt{D(p \Vert q)/2}$. Check the worked
example: $\mathrm{TV}(p_3,q_3) = 0.6$, so Pinsker predicts
$D \ge 2(0.6)^2 = 0.72$; the actual values are $1.101868$ and $1.002104$, both
above the bound.

**Wasserstein and total variation are comparable only when the ground metric
is bounded.** If the ground metric is bounded by $D_{\max}$, then

```math
W_1(p,q) \le D_{\max}\,\mathrm{TV}(p,q).
```

Combining with Pinsker gives
$W_1 \le D_{\max}\sqrt{D(p \Vert q)/2}$.

**A genuine special case: the discrete metric.** If the ground metric is the
$0/1$ metric ($d(x,y)=0$ when $x=y$ and $1$ otherwise), then

```math
W_1(p,q) = \mathrm{TV}(p,q).
```

This is the one place where the two worlds touch cleanly. But the object that
equals $W_1$ is **total variation**, not KL. Total variation is an
$f$-divergence, and KL bounds it by Pinsker; that is an inequality between two
different divergences, not a special case of one by the other.

**Talagrand's transport inequality.** For the standard Gaussian
$\gamma = \mathcal N(0,I)$ and any $\mu$,

```math
W_2^2(\mu,\gamma) \le 2\,D(\mu \Vert \gamma).
```

Again an inequality, and the direction matters: it compares $\mu$ to the
*standard* Gaussian. It is not a definition of $W_2$ in terms of KL.

> **The short version.** KL is an *information* divergence; Wasserstein is a
> *transport* metric. Use KL when you care about nats, likelihood, and
> compression. Use Wasserstein when you care about geometry, support mismatch,
> and true metric axioms. The inequalities are bridges, not containment.

---

## §4.7 Which one should you use?

| you want to... | use | why |
|---|---|---|
| train a classifier / language model | cross-entropy, hence KL | it is the log-likelihood objective |
| do variational inference | reverse KL | gives the ELBO gap and mode-seeking behaviour |
| compare a distribution to a standard normal | KL or $W_2$ | both have closed forms for Gaussians |
| compare point clouds / images / shapes | Wasserstein | uses the geometry, works on disjoint supports |
| get a true metric for clustering | Wasserstein | triangle inequality and symmetry |
| estimate a distribution from samples | Wasserstein (with care) | empirical $W_p$ converges; KL between empirical and model is often infinite |
| measure information / code length | KL | its units are nats or bits |
| regularise a generative model | Wasserstein (WGAN) | the dual Lipschitz objective gives useful gradients |

A useful diagnostic: **if the answer should not change when you relabel the
outcomes, KL is natural; if it should change when you move the outcomes in
space, Wasserstein is natural.**

---

## §4.8 Lean and executable

### Lean

The formal file [`InformationTheory.lean`](../lean/Brane/InformationTheory.lean)
defines the one-dimensional CDF formula and proves its first metric
properties:

| declaration | statement |
|---|---|
| `cdf p k` | empirical CDF at $k$ |
| `wasserstein1 p q` | area between the CDFs on unit-spaced points |
| `wasserstein1_nonneg` | $0 \le W_1(p,q)$ |
| `wasserstein1_self` | $W_1(p,p) = 0$ |
| `wasserstein1_comm` | $W_1(p,q) = W_1(q,p)$ |

The general infimum-over-couplings definition and the triangle inequality are
not formalised here; the file gives the exact 1-D formula and the properties
needed to compare it with KL. This is deliberate: the honest formal statement
of the full optimal-transport problem needs measure theory and a minimisation
argument, which is a larger project than this chapter.

### Executable

[`Brane/MetropolisDivergence.lean`](../lean/Brane/MetropolisDivergence.lean) computes $W_1$ from the CDF formula.
The relevant functions are small enough to read in one sitting:

```lean
def cdf (p : Array Float) (k : Nat) : Float :=
  sumRange p.size fun i => if i ≤ k then p[i]! else 0.0

def wasserstein1 (p q : Array Float) : Float :=
  sumRange (p.size - 1) fun k => Float.abs (cdf p k - cdf q k)
```

Run it from `lean`:

```console
lake exe divergence
```

and look at blocks 4–6 of the output.

---

## §4.9 Exercises

1. **Two points.** On positions $0$ and $1$, show that
   $W_1(p,q) = \lvert p_0-q_0\rvert$. Confirm with $p=(0.5,0.5)$ and
   $q=(0.9,0.1)$.
2. **Three points.** Compute by hand $W_1$ for $p=(1,0,0)$ and $q=(0,0,1)$ on
   positions $0,1,2$. You should get $2$.
3. **Geometry matters.** Keep $p=(0.5,0.5,0)$ and compare with $q=(1,0,0)$
   versus $r=(0,0,1)$. Explain why $W_1(p,q)=0.5$ but $W_1(p,r)=1.5$, even
   though both $q$ and $r$ have disjoint support from $p$.
4. **KL versus $W_1$.** Show that $D(p \Vert q)$ is infinite in both cases of
   Exercise 3, while $W_1$ is finite.
5. **Pinsker.** For the $p_3,q_3$ example, verify
   $\mathrm{TV}=0.6$ and $D \ge 0.72$ for both directions.
6. **Gaussians.** Starting from the closed forms, show that for
   $p=\mathcal N(0,1)$ and $q=\mathcal N(t,1)$,
   $D(p \Vert q)=t^2/2$ while $W_2(p,q)=\lvert t\rvert$.
7. **Code.** Modify `MetropolisDivergence.lean` to use positions with spacing $2$ instead
   of $1$. Which distances change, and by how much? (Hint: the CDF formula
   needs a gap factor; KL does not.)
8. **Prove the easy metric axiom.** Extend `wasserstein1` with a proof of the
   triangle inequality for the two-point case, using the ordinary triangle
   inequality for `|·|` on `ℝ`.

---

## 📚 Sources

* L. V. Kantorovich, "On the translocation of masses" (1942) — the original
  optimal-transport formulation.
* C. Villani, *Optimal Transport: Old and New* — the standard reference for
  $W_p$, couplings, and the dual formula.
* G. Peyré and M. Cuturi, *Computational Optimal Transport* (free online) —
  algorithms, entropic regularisation, and the Sinkhorn method.
* Y. Rubner, C. Tomasi, and L. J. Guibas, "The Earth Mover's Distance as a
  Metric for Image Retrieval" (2000) — the computer-vision use case.
* M. Arjovsky, S. Chintala, and L. Bottou, "Wasserstein GAN" (2017) — the
  dual Lipschitz objective in practice.
* M. S. Pinsker, *Information and Information Stability of Random Variables
  and Processes* (1964) — Pinsker's inequality.
* M. Talagrand, "Transportation cost for Gaussian and other product measures"
  (1996) — the $T_2$ inequality.

These notes are an independent explanation written for this repository; the
Lean declarations are the precise version of the 1-D claims, and the
executable is the numerical check.

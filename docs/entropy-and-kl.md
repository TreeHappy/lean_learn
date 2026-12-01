# Entropy and KL Divergence for Dummies

Imagine you have to describe the same uncertain situation twice: once with the
probabilities you believe are true, and once with the probabilities a model
gives you. How much does the model cost you, on average, every time you use it?
That question has a precise answer, and it is built from two quantities:

* **entropy** — the average surprise of the truth;
* **KL divergence** — the *extra* average surprise you pay for using the model.

Chapter 1 built a sampler that only ever looks at differences of log densities.
This chapter explains what those log densities are secretly measuring. It is
also the "why" behind cross-entropy loss in machine learning, the evidence lower
bound in variational inference, and the information-theoretic way to say "these
two distributions disagree".

The only background you need is: sums, logarithms, and the idea that
probabilities are nonnegative numbers that add to one.

Everything below cites the actual Lean code. All definitions live in the
namespace `Brane.Info` (file
[`lean/Brane/InformationTheory.lean`](../lean/Brane/InformationTheory.lean)),
and the numbers are produced by the executable
[`lean/Brane/MetropolisDivergence.lean`](../lean/Brane/MetropolisDivergence.lean).
The geometric counterpart — optimal transport — is in
[`wasserstein.md`](wasserstein.md); the sampler itself is in
[`metropolis-tutorial.md`](metropolis-tutorial.md), and the reason a workflow
needs both information and geometry is in
[`bayesian-workflow.md`](bayesian-workflow.md).

> [!IMPORTANT]
> **The one-paragraph version.** Entropy
> $H(p) = -\sum_i p_i \log p_i$ is the average surprise of a distribution $p$.
> Cross-entropy $H(p,q) = -\sum_i p_i \log q_i$ is the average surprise you get
> when the truth is $p$ but you use the model $q$. Their difference is the
> Kullback–Leibler divergence
> $D(p \Vert q) = H(p,q) - H(p) \ge 0$. KL is nonnegative, zero exactly when
> $p=q$, but it is **not** a metric: it is asymmetric, can violate the triangle
> inequality, and can be infinite. Entropy is the "information" half of the
> story; Wasserstein distance, in Chapter 4, is the "geometry" half, and it is
> not a special case of KL.

---

## 1. The objects: probability distributions

> [!NOTE]
> **Definition (distribution).** A **distribution** on a finite set of outcomes
> $\{1,\dots,n\}$ is a list of nonnegative weights that sum to one:
>
> ```math
> p = (p_1,\dots,p_n),
> \qquad p_i \ge 0,
> \qquad \sum_{i=1}^n p_i = 1.
> ```
>
> $p_i$ is the probability (or mass) assigned to outcome $i$.

We will compare two distributions $p$ and $q$ on the *same* set of outcomes.
Think of them as two answers to the same question:

| symbol | story |
|---|---|
| $p$ | the truth, the data-generating process, or the empirical distribution |
| $q$ | a model, a guess, an approximation, or a proposal |
| $n$ | the number of possible outcomes |
| $p_i$ | the mass that $p$ puts on outcome $i$ |

A coin has $n=2$; a die has $n=6$; a classifier over ten classes has $n=10$; a
language model over a vocabulary of $50{,}000$ tokens has $n=50{,}000$. The
finite picture is where the intuition is cleanest and where the Lean theorems
are proved.

> [!NOTE]
> **Continuous distributions.** A density $p(x)$ replaces the sum by an
> integral. Everything below has a continuous analogue, but two things change:
> continuous entropy can be negative (it depends on units), and KL between
> densities requires care about supports. The finite case is enough to learn the
> ideas; Mathlib's measure-theoretic version handles the general case.

### 1.1 How Lean stores a distribution

In Lean, a distribution is just a function from a finite index type to the real
numbers:

```lean
p : Fin n → ℝ
```

`Fin n` is the type with exactly `n` elements, which Lean indexes as
`0, 1, ..., n-1`. The hypothesis "$p$ is a distribution" is written out
explicitly wherever it is needed:

```lean
(hp : ∀ i, 0 < p i)          -- every outcome has positive probability
(hp1 : ∑ i, p i = 1)         -- the masses sum to one
```

The Lean code uses strict positivity rather than nonnegativity in most
theorems, because it needs to divide by `p i` and `q i`. Allowing zeros is
possible, but then some logarithms and quotients need limit arguments. The
executable handles zeros separately.

> [!TIP]
> **Reading `∑ i, f i`.** This is Lean's notation for the finite sum
> $f_0 + f_1 + \cdots + f_{n-1}$. It is the same as
> `Finset.univ.sum (fun i => f i)`. The `open scoped BigOperators` line at the
> top of the file is what enables the `∑` notation.

### 1.2 Notation used in this chapter

The following conventions are fixed here and used without further remark.

| notation | Lean name | meaning |
|---|---|---|
| $p_i$ | `p i` | mass of outcome $i$ |
| $\sum_i$ | `∑ i, ...` | sum over all $n$ outcomes |
| $\mathbb{E}_{i \sim p}[f_i]$ | `∑ i, p i * f i` | expectation of $f$ under $p$ |
| $\log$ | `Real.log` | natural logarithm (base $e$) |
| $H(p)$ | `entropy p` | Shannon entropy, in nats |
| $H(p,q)$ | `crossEntropy p q` | cross-entropy, in nats |
| $D(p \Vert q)$ | `klDiv p q` | Kullback–Leibler divergence, in nats |
| $\mathrm{JS}(p,q)$ | `jsDiv p q` | Jensen–Shannon divergence |
| $0 \log 0$ | convention | taken to be $0$ |

> [!NOTE]
> **Units.** Base $2$ gives **bits**; base $e$ gives **nats**. The Lean code and
> the executable use natural log, so every number in this chapter is in nats.
> One nat is $1/\log 2 \approx 1.4427$ bits.

> [!NOTE]
> **The convention $0 \log 0 = 0$.** An outcome that never happens should
> contribute no surprise. This is also the limit
> $\lim_{x \to 0^+} x \log x = 0$, and it agrees with Lean's total definition of
> `Real.log`, which sets `Real.log 0 = 0`. The executable makes the convention
> explicit with `if x == 0.0 then 0.0 else x * Float.log x`.

---

## 2. Surprise, and why entropy is an average

### 2.1 What should "surprise" be?

If an event has probability $p_i$, how surprised should you be when it happens?

* A certain event ($p_i = 1$) is not surprising: surprise $0$.
* A rare event ($p_i$ tiny) is very surprising: surprise large.
* Two independent surprises should add.

The function that does this is

```math
\text{surprise}(i) = -\log p_i.
```

Why is this forced? Suppose $f(p)$ is a continuous, decreasing function of
probability with $f(1)=0$ and the property that independent events add:

```math
f(ab) = f(a) + f(b).
```

The only continuous solutions of that functional equation are
$f(p) = -c \log p$ for some constant $c > 0$. Choosing the base of the logarithm
is exactly choosing the unit: base $2$ gives bits, base $e$ gives nats. So
"surprise" is not an arbitrary modelling choice; it is the unique reasonable
one, up to units.

> [!TIP]
> **Check the independence rule.** If two events are independent, their joint
> probability is $a b$. The surprise is
> $-\log(ab) = -\log a - \log b$: the two surprises add. That is exactly the
> property we wanted.

### 2.2 Entropy is the average surprise

> [!NOTE]
> **Definition (Shannon entropy).** The **entropy** of a distribution $p$ is the
> average surprise under $p$:
>
> ```math
> H(p)
> = \mathbb{E}_{i \sim p}\bigl[-\log p_i\bigr]
> = -\sum_{i=1}^n p_i \log p_i.
> ```
>
> In Lean this is `entropy p`:
>
> ```lean
> noncomputable def entropy (p : Fin n → ℝ) : ℝ :=
>   -∑ i, p i * Real.log (p i)
> ```

The word "average" is important: each surprise $-\log p_i$ is weighted by how
often outcome $i$ actually occurs, namely $p_i$. A rare outcome is very
surprising, but it happens rarely; a common outcome is barely surprising, but
it happens often. Entropy is the balance of those two effects.

### 2.3 A coin, by hand

Take a fair coin $p = (0.5, 0.5)$ and a biased coin $q = (0.9, 0.1)$.

| quantity | value | what it means |
|---|---:|---|
| $H(p)$ | $0.693147$ | one fair coin flip is $0.693$ nats of uncertainty |
| $H(q)$ | $0.325083$ | a biased coin is more predictable, so less uncertain |
| $-\log 0.9$ | $0.105361$ | the likely outcome is barely surprising |
| $-\log 0.1$ | $2.302585$ | the unlikely outcome is very surprising |

The average of the last two, weighted by $q$, is

```math
0.9(0.105361) + 0.1(2.302585) = 0.325083 = H(q).
```

So entropy is literally the average surprise you feel when sampling from the
distribution. The fair coin has the larger entropy because it is harder to
predict.

### 2.4 What entropy is trying to tell you

Entropy shows up wherever "average uncertainty" or "average information" is the
right idea:

* **Compression.** A source with entropy $H$ bits per symbol cannot be
  compressed below $H$ bits per symbol on average (Shannon's source-coding
  theorem). A biased coin is easier to compress than a fair one.
* **Twenty questions.** If you can ask yes/no questions to identify an outcome
  and measure $H$ in bits, the best possible average number of questions is
  between $H$ and $H+1$. High entropy means many distinctions are needed.
* **Prediction.** A distribution with low entropy is concentrated, so predicting
  its most likely outcome is usually right. A high-entropy distribution spreads
  its mass, so prediction is harder.
* **Physics.** The same formula, with a different constant, is the Gibbs entropy
  of statistical mechanics.

> [!WARNING]
> **Entropy is not the number of outcomes.** A distribution on a million
> outcomes can have zero entropy if all the mass is on one outcome. Entropy
> measures how the mass is *spread*, not how many labels exist. A distribution
> on two outcomes can have at most $\log 2$ nats, while a uniform distribution
> on a million outcomes has $\log(10^6) \approx 13.8$ nats.

### 2.5 The maximum-entropy principle

Among all distributions on $n$ outcomes, the **uniform** distribution
$u = (1/n,\dots,1/n)$ has the largest entropy:

```math
0 \le H(p) \le \log n.
```

The left inequality says surprise is never negative on average. The right
inequality is the formal statement that "knowing less means higher entropy": if
you have no reason to prefer any outcome, the uniform distribution is the most
honest description.

Both facts are machine-checked in
[`InformationTheory.lean`](../lean/Brane/InformationTheory.lean):

```lean
theorem entropy_nonneg (p : Fin n → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) :
    0 ≤ entropy p

theorem entropy_le_log_card (p : Fin n → ℝ) (hn : 0 < n)
    (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) :
    entropy p ≤ Real.log n
```

The proof of the upper bound is a beautiful one-line application of KL
divergence. Let $u$ be uniform. Then

```math
D(p \Vert u)
= \sum_i p_i \log \frac{p_i}{1/n}
= \sum_i p_i \log p_i + \log n
= -H(p) + \log n.
```

So $H(p) = \log n - D(p \Vert u)$. Once we know $D \ge 0$ (Gibbs' inequality,
§4.1), the bound follows immediately. We will meet that proof in §4.

> [!TIP]
> **Edge cases.** A point mass $p=(1,0,\dots,0)$ has $H(p)=0$: there is no
> uncertainty. The uniform distribution has $H=\log n$: maximum uncertainty.
> Everything else lies in between.

---

## 3. Cross-entropy: paying for the wrong model

Suppose the truth is $p$, but you encode, predict, or compress using the model
$q$. Your average surprise is now computed **under the truth $p$** but using the
**model's probabilities $q$**:

> [!NOTE]
> **Definition (cross-entropy).** The **cross-entropy** of $p$ and $q$ is
>
> ```math
> H(p,q) = -\sum_{i=1}^n p_i \log q_i.
> ```
>
> In Lean this is `crossEntropy p q`:
>
> ```lean
> noncomputable def crossEntropy (p q : Fin n → ℝ) : ℝ :=
>   -∑ i, p i * Real.log (q i)
> ```

The crucial detail is *which distribution appears where*:

* the weights $p_i$ are still the truth — they say how often each outcome
  actually occurs;
* the logarithms $-\log q_i$ are the model's surprises — they say how surprised
  the model would be.

You are averaging the model's surprise over the truth's frequencies. That is
why cross-entropy is not symmetric: swapping $p$ and $q$ changes both roles.

### 3.1 A worked number

For $p=(0.5,0.5)$ and $q=(0.9,0.1)$:

```math
H(p,q)
= -0.5\log 0.9 - 0.5\log 0.1
= 0.5(0.105361) + 0.5(2.302585)
= 1.203973.
```

Compare that with $H(p)=0.693147$. The model $q$ costs an extra

```math
H(p,q) - H(p) = 1.203973 - 0.693147 = 0.510826
```

nats. That extra amount is exactly the KL divergence $D(p \Vert q)$, as we will
prove in §4.

### 3.2 Cross-entropy loss in machine learning

In classification, the truth is a one-hot distribution $p$ (the label), and the
model outputs a softmax distribution $q = \mathrm{softmax}(z)$. If the true
class is $k$, then $p_k = 1$ and all other $p_i = 0$, so

```math
H(p,q) = -\log q_k.
```

Minimising cross-entropy is therefore "maximise the log-probability the model
assigns to the right answer". The same formula appears in language modelling,
where $p$ is the empirical next-token distribution and $q$ is the model's
next-token prediction.

> [!TIP]
> **Why not just use accuracy?** Accuracy is a step function: small changes to
> the model's probabilities usually do not change which class is largest, so the
> gradient is zero almost everywhere. Cross-entropy is smooth and strongly
> penalises confident wrong answers: if $q_k$ is tiny, $-\log q_k$ is huge. That
> is exactly the signal a gradient-based optimiser needs.

### 3.3 Cross-entropy is never better than the truth

Once we prove Gibbs' inequality, we get a satisfying sanity check:

```math
H(p,q) = H(p) + D(p \Vert q) \ge H(p).
```

On average, no model can beat the truth. The best possible cross-entropy is
$H(p)$, achieved exactly when $q=p$. The gap is the price of using $q$ instead
of the truth.

---

## 4. KL divergence: the extra cost

> [!NOTE]
> **Definition (Kullback–Leibler divergence).** The **KL divergence** from $p$
> to $q$ is
>
> ```math
> D(p \Vert q) = \sum_{i=1}^n p_i \log \frac{p_i}{q_i}.
> ```
>
> In Lean this is `klDiv p q`:
>
> ```lean
> noncomputable def klDiv (p q : Fin n → ℝ) : ℝ :=
>   ∑ i, p i * Real.log (p i / q i)
> ```

It measures the extra average surprise incurred by using $q$ when the truth is
$p$. The algebra is immediate:

```math
D(p \Vert q)
= \sum_i p_i \log p_i - \sum_i p_i \log q_i
= -H(p) + H(p,q)
= H(p,q) - H(p).
```

Equivalently,

```math
H(p,q) = H(p) + D(p \Vert q).
```

This is the **entropy bridge**: cross-entropy is entropy plus divergence. When
$p$ is fixed (the data), the term $H(p)$ is a constant, so minimising
cross-entropy over the model $q$ is exactly minimising $D(p \Vert q)$. This is
why "KL loss" and "cross-entropy loss" are the same training objective.

The Lean theorem is `klDiv_eq_crossEntropy_sub_entropy`:

```lean
theorem klDiv_eq_crossEntropy_sub_entropy (p q : Fin n → ℝ)
    (hp : ∀ i, p i ≠ 0) (hq : ∀ i, q i ≠ 0) :
    klDiv p q = crossEntropy p q - entropy p
```

### 4.1 Gibbs' inequality: KL is never negative

```math
D(p \Vert q) \ge 0,
\qquad\text{with equality iff } p = q.
```

The proof is a term-by-term use of the inequality $\log x \le x - 1$ for
$x > 0$, with equality only at $x=1$. Put $x = q_i/p_i$:

```math
\log \frac{q_i}{p_i}
\le \frac{q_i}{p_i} - 1.
```

Multiply by $-p_i < 0$; the inequality flips:

```math
p_i \log \frac{p_i}{q_i}
\ge p_i - q_i.
```

Sum over $i$ and use $\sum_i p_i = \sum_i q_i = 1$:

```math
D(p \Vert q)
= \sum_i p_i \log \frac{p_i}{q_i}
\ge \sum_i (p_i - q_i)
= 1 - 1
= 0.
```

That is **Gibbs' inequality**. It is the single most useful fact about KL: it
turns "extra surprise" into a nonnegative quantity, and it makes the entropy
bridge useful for optimisation.

> [!NOTE]
> **Equality.** The inequality $\log x \le x-1$ is strict unless $x=1$. Every
> term is therefore nonnegative, and the sum can be zero only if
> $q_i/p_i = 1$ for every $i$ with $p_i > 0$. Under the positivity hypotheses
> used in Lean, that says $p=q$.

The Lean proof follows exactly this route. The termwise estimate is
`kl_term_lower`, and the sum is `klDiv_nonneg`:

```lean
theorem kl_term_lower (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a - b ≤ a * Real.log (a / b)

theorem klDiv_nonneg (p q : Fin n → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1) :
    0 ≤ klDiv p q
```

> [!WARNING]
> **The formal definition needs nonzero denominators.** The real-valued Lean
> definition `klDiv` uses `Real.log (p i / q i)`. If $q_i = 0$ while $p_i > 0$,
> the mathematical value is $+\infty$, but Lean's total `Real.log` assigns
> `Real.log 0 = 0`, so the bare definition would silently give the wrong finite
> answer. That is why every theorem about `klDiv` assumes `q i ≠ 0` (usually
> `0 < q i`). The executable checks for zero denominators explicitly and returns
> `Float.inf` when the honest value is infinite.

### 4.2 KL is not a metric

KL is called a *divergence*, not a distance, because it fails several metric
axioms. This is not pedantry: the failures are exactly the behaviours that make
KL useful in some places and unsuitable in others.

**1. It is not symmetric.** For $p=(0.5,0.5)$ and $q=(0.9,0.1)$ the executable
prints

```text
D(p ‖ q) = 0.510826
D(q ‖ p) = 0.368064
```

The two numbers answer different questions:

| direction | question | behaviour |
|---|---|---|
| $D(p \Vert q)$ | "how surprised is the truth $p$ by model $q$?" | **mass-covering**: $q$ is punished for putting too little mass where $p$ has mass |
| $D(q \Vert p)$ | "how surprised is model $q$ by the truth $p$?" | **mode-seeking**: $q$ is punished for putting mass where $p$ has almost none |

This forward/reverse asymmetry is the reason variational inference (which
minimises $D(q \Vert p)$) tends to be mode-seeking, while maximum likelihood
(which minimises $D(\hat p \Vert q)$) tends to cover all the data. We will see
both uses in §5.

**2. It does not obey the triangle inequality.** Take

```math
a = (0.9,0.1), \qquad b = (0.5,0.5), \qquad c = (0.1,0.9).
```

The executable prints

```text
D(a ‖ c)             = 1.757780
D(a ‖ b) + D(b ‖ c)  = 0.878890
```

So $D(a \Vert c) > D(a \Vert b) + D(b \Vert c)$: going through $b$ is
*shorter* than going directly. A metric cannot do that. Intuitively, KL is a
*directed cost*, not a length: the cost of using the wrong model does not have
to compose along a path.

**3. It can be infinite.** If $p_i > 0$ but $q_i = 0$, then
$\log(p_i/q_i) = +\infty$. The executable shows

```text
D(d0 ‖ d1) = inf
W₁(d0, d1) = 1.000000
```

with $d_0=(1,0)$ and $d_1=(0,1)$. KL refuses to compare distributions with
disjoint supports; Wasserstein does not (Chapter 4).

> [!WARNING]
> **"Divergence" is not a synonym for "distance".** A divergence is allowed to
> be asymmetric and to violate the triangle inequality. A distance is not. KL
> is a divergence; total variation and Wasserstein are distances. Mixing up the
> two leads to wrong claims such as "Wasserstein is a special case of KL" — it
> is not, and Chapter 4 explains the actual inequalities that connect them.

**4. It is zero only at equality.** Under the positivity hypotheses,
$D(p \Vert q) = 0$ if and only if $p=q$. In Lean, the easy direction is
`klDiv_self`:

```lean
theorem klDiv_self (p : Fin n → ℝ) (hp : ∀ i, p i ≠ 0) :
    klDiv p p = 0
```

The reverse direction is the equality case of Gibbs' inequality; it is not
formalised as a separate theorem in the file, but it follows from the strictness
of $\log x \le x-1$.

### 4.3 Local picture: KL is a curved squared distance

Globally KL is asymmetric and unbounded, but **locally** it looks like a
squared distance. That is why it is used to define a geometry on the space of
distributions.

Suppose $q$ is close to $p$. Write

```math
q_i = p_i(1+\varepsilon_i),
\qquad \sum_i p_i \varepsilon_i = 0.
```

The second condition says the perturbation preserves total mass. Then

```math
D(p \Vert q)
= -\sum_i p_i \log(1+\varepsilon_i).
```

Taylor-expand $\log(1+\varepsilon) = \varepsilon - \varepsilon^2/2 +
O(\varepsilon^3)$:

```math
D(p \Vert q)
\approx -\sum_i p_i\left(\varepsilon_i - \frac{\varepsilon_i^2}{2}\right)
= -\sum_i p_i \varepsilon_i + \frac{1}{2} \sum_i p_i \varepsilon_i^2.
```

The first sum is zero by the mass-preservation condition, and
$p_i \varepsilon_i = q_i - p_i$, so

```math
D(p \Vert q)
\approx \frac{1}{2} \sum_{i=1}^n \frac{(p_i-q_i)^2}{p_i}.
```

This is a weighted squared distance — the **chi-square** approximation, with
weights $1/p_i$. It explains why KL looks like a distance locally (positive,
zero at $p=q$, quadratic) even though globally it is asymmetric and unbounded.
The matrix of second derivatives is the **Fisher information metric**, which is
the reason KL defines a Riemannian geometry on the space of distributions and
why natural-gradient methods exist.

> [!TIP]
> **Sanity check with a fair coin.** Perturb $p=(0.5,0.5)$ to
> $q=(0.5+\varepsilon, 0.5-\varepsilon)$. The local formula gives
>
> ```math
> D \approx \frac{1}{2}\left(\frac{\varepsilon^2}{0.5}
> + \frac{\varepsilon^2}{0.5}\right) = 2\varepsilon^2.
> ```
>
> The exact KL is
> $0.5\log(0.5/(0.5-\varepsilon)) + 0.5\log(0.5/(0.5+\varepsilon))$, which
> starts at $0$ with the same curvature.

---

## 5. Where KL shows up (and where Metropolis fits)

### 5.1 Maximum likelihood is KL minimisation

Given data $x_1,\dots,x_N$, let $\hat p$ be the empirical distribution: the
fraction of observations equal to each outcome. The average log-likelihood of a
model $q_\theta$ is

```math
\frac1N \sum_{j=1}^N \log q_\theta(x_j)
= \sum_i \hat p_i \log q_\theta(i)
= -H(\hat p, q_\theta).
```

Maximising likelihood is minimising cross-entropy, which — because
$H(\hat p)$ does not depend on $\theta$ — is minimising
$D(\hat p \Vert q_\theta)$. This is why "KL loss" and "cross-entropy loss"
are the same training objective.

> [!TIP]
> **The data entropy is a constant.** $H(\hat p)$ depends only on the data, not
> on the model parameters. Adding or subtracting a constant does not change
> where a function is minimised. That is the entire reason the entropy bridge is
> useful in optimisation.

### 5.2 Variational inference: the ELBO gap

For a Bayesian model with posterior $\pi(\theta \mid D)$, variational inference
picks a tractable family $q$ and minimises $D(q \Vert \pi)$. The identity

```math
\log p(D) = \mathrm{ELBO}(q) + D(q \Vert \pi(\cdot \mid D))
```

says: maximising the evidence lower bound is exactly minimising the reverse
KL. Since $\log p(D)$ is fixed, the gap between the evidence and the ELBO is
precisely the divergence.

The direction matters. Because the reverse KL penalises $q$ for putting mass
where $\pi$ has almost none, variational inference tends to concentrate on a
single mode. Maximum likelihood uses the forward direction and tends to cover
all the data. Same formula, different direction, different behaviour.

### 5.3 Metropolis does not minimise KL — it samples the target

Chapter 1's sampler produces samples from the posterior $\pi$; it does not
optimise a divergence. But KL is still the right language for *why* the
normalizing constant can be ignored:

* the target is $\pi(\theta) = U(\theta)/Z$;
* the chain only uses $\log \pi(\theta') - \log \pi(\theta)$;
* that difference is a log-density ratio, and $Z$ cancels because it is the
  same constant in numerator and denominator.

Chapter 1 proved the cancellation over exact rationals in
[`MetropolisProofs.lean`](../lean/Brane/MetropolisProofs.lean). The present
chapter explains the information quantity that the ratio is measuring.

> [!IMPORTANT]
> **Do not overclaim the connection.** Metropolis does not compute a KL
> divergence, and it does not minimise one. What it uses is the same
> log-likelihood comparison that appears inside KL: "how much more surprising
> is the proposal than the current state?" The normalizing constant cancels
> from that comparison, and that is the fact Chapter 1 proves.

### 5.4 Jensen–Shannon: a symmetric patch

If you want a symmetric, bounded divergence built from KL, use the mixture
$m = (p+q)/2$:

```math
\mathrm{JS}(p,q)
= \frac{1}{2} D(p \Vert m) + \frac{1}{2} D(q \Vert m).
```

It is symmetric, nonnegative, and bounded by $\log 2$; $\sqrt{\mathrm{JS}}$ is
a genuine metric. The Lean file proves nonnegativity and symmetry
(`jsDiv_nonneg`, `jsDiv_comm`); the executable prints
$\mathrm{JS}(p,q) = 0.101749$ for the coin example.

The function `jsDiv` is defined exactly as the mixture formula:

```lean
noncomputable def jsDiv (p q : Fin n → ℝ) : ℝ :=
  1 / 2 * klDiv p (fun i => (p i + q i) / 2) +
    1 / 2 * klDiv q (fun i => (p i + q i) / 2)
```

| divergence | symmetric? | triangle? | bounded? | finite on disjoint supports? |
|---|---|---|---|---|
| KL $D(p \Vert q)$ | no | no | no | no |
| JS | yes | $\sqrt{\mathrm{JS}}$ is a metric | yes, by $\log 2$ | yes |
| TV | yes | yes | yes, by $1$ | yes |
| Wasserstein $W_1$ | yes | yes | depends on the ground metric | yes |

The last row is the subject of Chapter 4 — and it is **not** a special case of
KL.

---

## 6. The Lean file

The formal companion lives in the main Mathlib package under `lean/Brane/`,
because it needs `Real.log` and Mathlib's big-operator library:

[`lean/Brane/InformationTheory.lean`](../lean/Brane/InformationTheory.lean)

It is a single namespace, `Brane.Info`, with the following declarations.

| declaration | statement | plain-language meaning |
|---|---|---|
| `entropy p` | $H(p) = -\sum_i p_i \log p_i$ | average surprise |
| `crossEntropy p q` | $H(p,q) = -\sum_i p_i \log q_i$ | average surprise of $q$ under $p$ |
| `klDiv p q` | $D(p \Vert q) = \sum_i p_i \log(p_i/q_i)$ | extra cost of using $q$ |
| `klDiv_eq_crossEntropy_sub_entropy` | $D(p \Vert q) = H(p,q) - H(p)$ | the entropy bridge |
| `klDiv_self` | $D(p \Vert p) = 0$ | using the truth costs nothing |
| `kl_term_lower` | $p_i - q_i \le p_i \log(p_i/q_i)$ | one term of Gibbs' inequality |
| `klDiv_nonneg` | $0 \le D(p \Vert q)$ | Gibbs' inequality |
| `entropy_nonneg` | $0 \le H(p)$ | surprise is nonnegative on average |
| `entropy_le_log_card` | $H(p) \le \log n$ | uniform is maximum entropy |
| `jsDiv_nonneg` | $0 \le \mathrm{JS}(p,q)$ | JS is nonnegative |
| `jsDiv_comm` | $\mathrm{JS}(p,q) = \mathrm{JS}(q,p)$ | JS is symmetric |
| `cdf p k` | $F_p(k)$ | empirical CDF (Chapter 4) |
| `wasserstein1 p q` | $\sum_k \lvert F_p(k)-F_q(k) \rvert$ | 1-D transport distance (Chapter 4) |

### 6.1 The definitions

The three core definitions are short enough to read in one sitting:

```lean
noncomputable def entropy (p : Fin n → ℝ) : ℝ :=
  -∑ i, p i * Real.log (p i)

noncomputable def crossEntropy (p q : Fin n → ℝ) : ℝ :=
  -∑ i, p i * Real.log (q i)

noncomputable def klDiv (p q : Fin n → ℝ) : ℝ :=
  ∑ i, p i * Real.log (p i / q i)
```

> [!NOTE]
> **Why `noncomputable`?** `Real.log` is a real-analytic function defined using
> Mathlib's classical machinery; it is not a finite computation. Marking the
> definitions `noncomputable` tells Lean that they are mathematical objects, not
> executable code. The executable in `MetropolisDivergence.lean` has its own
> `Float`-based versions for actual computation.

### 6.2 How the proofs are organised

The proof of Gibbs' inequality is split into two pieces:

1. `kl_term_lower` proves the one-term estimate
   $a-b \le a\log(a/b)$ from `Real.log_le_sub_one_of_pos`.
2. `klDiv_nonneg` sums that estimate over all outcomes and uses
   $\sum p_i = \sum q_i = 1$ to conclude $0 \le D(p \Vert q)$.

The maximum-entropy theorem then reuses Gibbs' inequality with $u=(1/n,\dots,1/n)$:

```lean
theorem entropy_le_log_card (p : Fin n → ℝ) (hn : 0 < n)
    (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) :
    entropy p ≤ Real.log n
```

The proof computes $D(p \Vert u) = \log n - H(p)$ and applies
`klDiv_nonneg`. This is a nice example of a theorem that is easy *because* the
right abstraction (KL) was introduced first.

### 6.3 Proven vs. declared

Here is the honest ledger. The finite, real-valued core is proved; the
continuous and metric-space extensions are not formalised in this file.

| fact | status | where |
|---|---|---|
| entropy, cross-entropy, KL definitions | defined | `InformationTheory.lean` |
| entropy bridge $D = H(p,q)-H(p)$ | **proved** | `klDiv_eq_crossEntropy_sub_entropy` |
| Gibbs' inequality $D \ge 0$ | **proved** | `klDiv_nonneg` |
| equality case of Gibbs | follows from strictness of $\log x \le x-1$; not a separate theorem | `klDiv_nonneg` proof |
| $H(p) \ge 0$ | **proved** (under $0 \le p_i \le 1$) | `entropy_nonneg` |
| $H(p) \le \log n$ | **proved** | `entropy_le_log_card` |
| JS nonnegative and symmetric | **proved** | `jsDiv_nonneg`, `jsDiv_comm` |
| JS bounded by $\log 2$ and $\sqrt{\mathrm{JS}}$ is a metric | classical result, not formalised | — |
| KL asymmetry and triangle failure | demonstrated by the executable, not general theorems | `MetropolisDivergence.lean` |
| KL is infinite on disjoint supports | demonstrated by the executable; formal version needs extended reals | `MetropolisDivergence.lean` |
| continuous/discrete KL bridge | not in this file; Mathlib has a measure-theoretic KL | `Mathlib/InformationTheory/KullbackLeibler/` |
| 1-D Wasserstein properties | **proved** | Chapter 4, `wasserstein1_*` |
| general $W_p$ and triangle inequality | not formalised | future work |

> [!NOTE]
> **Why not use extended reals?** The cleanest finite statement is
> real-valued, with hypotheses that keep every logarithm finite. The
> extended-real version is more faithful but heavier: you need to handle
> $0 \cdot \infty$, define KL on measures, and prove the limit conventions.
> The executable shows the honest infinite values; the Lean file proves the
> finite core.

### 6.4 Checking it yourself

From the repository root:

```console
cd lean
lake env lean Brane/InformationTheory.lean
```

There is no `sorry` in the file. To be extra sure, ask Lean for the axioms of
the main theorems:

```lean
#print axioms Brane.Info.klDiv_nonneg
#print axioms Brane.Info.entropy_le_log_card
```

Each should depend only on `propext`, `Classical.choice`, and `Quot.sound` —
Lean's standard kernel axioms.

---

## 7. Run the numbers yourself

From the repository root:

```console
cd lean
lake build
lake exe divergence
```

The full output is deterministic. The first block is the one this chapter has
been quoting:

```text
== 1. entropy, cross-entropy, KL (nats) ==
p = [0.500000, 0.500000]
q = [0.900000, 0.100000]
H(p)          = 0.693147
H(q)          = 0.325083
H(p, q)       = 1.203973
D(p ‖ q)      = 0.510826
D(q ‖ p)      = 0.368064
H(p, q) - H(p) = 0.510826
JS(p, q)      = 0.101749
```

Read the block as a sequence of checks:

* $H(p)$ and $H(q)$ are the entropies of the fair and biased coins.
* $H(p,q)$ is the cross-entropy of the biased model under the fair truth.
* $D(p \Vert q)$ and $D(q \Vert p)$ are the two directions of KL; they differ.
* $H(p,q) - H(p)$ reproduces $D(p \Vert q)$: the entropy bridge in numbers.
* $\mathrm{JS}(p,q)$ is the symmetric version.

The next blocks demonstrate the two failures of KL as a distance:

```text
== 2. KL is not symmetric ==
D(p ‖ q) = 0.510826
D(q ‖ p) = 0.368064

== 3. KL does not obey the triangle inequality ==
D(a ‖ c)             = 1.757780
D(a ‖ b) + D(b ‖ c)  = 0.878890

== 4. disjoint support: KL can be infinite, W₁ cannot ==
D(d0 ‖ d1) = inf
W₁(d0, d1) = 1.000000
```

The remaining blocks are the Wasserstein lab of Chapter 4.

### Exercises

1. **By hand.** Compute $H(q)$ for $q=(0.9,0.1)$ from the two surprises
   $-\log 0.9$ and $-\log 0.1$. Confirm you get $0.325083$.
2. **Change the model.** In
   [`Brane/MetropolisDivergence.lean`](../lean/Brane/MetropolisDivergence.lean),
   change `q` to `#[0.75, 0.25]`. Predict whether $D(p \Vert q)$ goes up or
   down, then run it. (Hint: $q$ moved closer to $p$.)
3. **Asymmetry.** Swap `p` and `q` in the executable and confirm that
   $D(p \Vert q)$ and $D(q \Vert p)$ exchange values.
4. **Maximum entropy.** For $n=3$, compute $H$ of the uniform distribution.
   It should be $\log 3 = 1.098612$. Then try a skewed distribution and check
   it is smaller.
5. **The bridge.** Pick any two distributions and verify numerically that
   $D(p \Vert q) = H(p,q) - H(p)$. Then verify it again after changing the
   model.
6. **Lean.** Prove `klDiv_self` is a one-liner after unfolding. Then try to
   prove that `klDiv` is not symmetric by exhibiting the concrete two-point
   counterexample (this is harder: you need to compare two logarithms).
7. **Read the proof.** Follow `kl_term_lower` → `klDiv_nonneg` and explain to
   a friend why the proof is just "$\log x \le x-1$, summed".
8. **Jensen–Shannon.** Compute $\mathrm{JS}(p,q)$ by hand for the two-point
   example, using $m=(0.7,0.3)$. Confirm you get approximately $0.1017$.

---

## 8. Cheat sheet: file ↔ concept

| `lean/Brane/InformationTheory.lean` | Plain-language description | Formula |
|---|---|---|
| `entropy p` | average surprise of the truth | $-\sum_i p_i \log p_i$ |
| `crossEntropy p q` | average surprise of the model under the truth | $-\sum_i p_i \log q_i$ |
| `klDiv p q` | extra cost of using $q$ instead of $p$ | $\sum_i p_i \log(p_i/q_i)$ |
| `klDiv_eq_crossEntropy_sub_entropy` | cross-entropy is entropy plus extra cost | $H(p,q) = H(p) + D(p \Vert q)$ |
| `kl_term_lower` | termwise Gibbs estimate | $p_i-q_i \le p_i\log(p_i/q_i)$ |
| `klDiv_nonneg` | no model beats the truth on average | $D(p \Vert q) \ge 0$ |
| `entropy_le_log_card` | uniform is the most uncertain distribution | $H(p) \le \log n$ |
| `jsDiv` | symmetric, bounded cousin of KL | $\frac{1}{2}D(p\Vert m)+\frac{1}{2}D(q\Vert m)$ |
| `cdf`, `wasserstein1` | 1-D optimal transport (Chapter 4) | area between CDFs |

---

## References

### Primary encyclopedia articles

* Wikipedia, [Entropy (information theory)](https://en.wikipedia.org/wiki/Entropy_(information_theory))
* Wikipedia, [Cross-entropy](https://en.wikipedia.org/wiki/Cross-entropy)
* Wikipedia, [Kullback–Leibler divergence](https://en.wikipedia.org/wiki/Kullback%E2%80%93Leibler_divergence)
* Wikipedia, [Gibbs' inequality](https://en.wikipedia.org/wiki/Gibbs%27_inequality)
* Wikipedia, [Jensen–Shannon divergence](https://en.wikipedia.org/wiki/Jensen%E2%80%93Shannon_divergence)
* Wikipedia, [Principle of maximum entropy](https://en.wikipedia.org/wiki/Principle_of_maximum_entropy)
* Wikipedia, [Fisher information](https://en.wikipedia.org/wiki/Fisher_information)

### Wolfram MathWorld and nLab

* [Entropy](https://mathworld.wolfram.com/Entropy.html)
* [Relative Entropy](https://mathworld.wolfram.com/RelativeEntropy.html)
* nLab, [entropy](https://ncatlab.org/nlab/show/entropy)
* nLab, [Kullback-Leibler divergence](https://ncatlab.org/nlab/show/Kullback-Leibler+divergence)

### Books and papers

* C. E. Shannon, "A Mathematical Theory of Communication", *Bell System
  Technical Journal* (1948) — the original definition of entropy.
* S. Kullback and R. A. Leibler, "On Information and Sufficiency", *Annals of
  Mathematical Statistics* (1951) — the original divergence.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory* — the
  standard textbook; Chapters 2 and 8 cover entropy, KL, and the maximum
  entropy principle.
* D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*
  (free online) — especially the chapters on cross-entropy and variational
  inference.
* S. Amari, *Information Geometry and Its Applications* — the Fisher-metric
  view of KL and natural gradient.
* Mathlib's own Kullback–Leibler development:
  `Mathlib/InformationTheory/KullbackLeibler/` — the measure-theoretic
  generalisation of the finite definitions used here.

These notes are an independent explanation written for this repository; the
Lean declarations are the precise version of every claim.

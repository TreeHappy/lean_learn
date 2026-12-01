# Chapter 3 — Entropy and KL divergence

> Chapter 1 built a sampler that only ever looks at **differences of log
> densities**, and proved that the normalizing constant cancels. This chapter
> explains the quantity those log densities are secretly measuring: **entropy**,
> and the distance between distributions built on top of it, **KL divergence**.
>
> This is the "why" behind the cross-entropy loss in machine learning, the
> evidence lower bound in variational inference, and the information-theoretic
> way to say "these two distributions disagree".

---

## §3.1 The objects: probability distributions

A **distribution** on a finite set of outcomes $\{1,\dots,n\}$ is a list of
nonnegative weights that sum to one:

```math
p = (p_1,\dots,p_n),
\qquad p_i \ge 0,
\qquad \sum_{i=1}^n p_i = 1.
```

$p_i$ is the probability (or mass) assigned to outcome $i$. We will compare
two distributions $p$ and $q$ on the *same* set of outcomes. Think:

| symbol | story |
|---|---|
| $p$ | the truth, or the data-generating process |
| $q$ | a model, a guess, or an approximation |
| $n$ | the number of possible outcomes |

> **Continuous distributions.** A density $p(x)$ replaces the sum by an
> integral. Everything below has a continuous analogue, but the finite case is
> where the intuition is cleanest and where the Lean file proves the theorems.
> Continuous entropy can be negative; discrete entropy cannot.

The code in [`Brane.InformationTheory`](../lean/Brane/InformationTheory.lean)
takes exactly this finite picture: a distribution is a function
`p : Fin n → ℝ`, and the hypotheses `∀ i, 0 < p i` and `∑ i, p i = 1` are
written out explicitly.

---

## §3.2 Surprise, and why entropy is an average

If an event has probability $p_i$, how surprised should you be when it happens?

* A certain event ($p_i = 1$) is not surprising: surprise $0$.
* A rare event ($p_i$ tiny) is very surprising: surprise large.
* Two independent surprises should add.

The function that does this is

```math
\text{surprise}(i) = -\log p_i.
```

The minus sign makes surprise nonnegative, and $\log(ab) = \log a + \log b$
makes independent surprises add. The base of the logarithm only changes the
unit: base $2$ gives **bits**, base $e$ gives **nats**. The Lean code and the
executable use natural log, so all numbers below are in nats.

**Entropy** is the *average* surprise under $p$:

```math
H(p) = \mathbb{E}_{i \sim p}\bigl[-\log p_i\bigr]
     = -\sum_{i=1}^n p_i \log p_i.
```

By convention $0 \log 0 = 0$: an outcome that never happens contributes no
surprise. This is consistent with the limit $x \log x \to 0$ as $x \to 0^+$.

### Two distributions, side by side

Take a fair coin $p = (0.5, 0.5)$ and a biased coin $q = (0.9, 0.1)$:

| quantity | value | what it means |
|---|---:|---|
| $H(p)$ | $0.693147$ | one fair bit is $0.693$ nats |
| $H(q)$ | $0.325083$ | a biased coin is more predictable |
| $-\log 0.9$ | $0.105361$ | the likely outcome is barely surprising |
| $-\log 0.1$ | $2.302585$ | the unlikely outcome is very surprising |

The average of the last two, weighted by $q$, is
$0.9(0.105361) + 0.1(2.302585) = 0.325083 = H(q)$. So entropy is literally the
average surprise you feel when sampling from the distribution.

### The maximum-entropy principle

Among all distributions on $n$ outcomes, the **uniform** distribution
$u = (1/n,\dots,1/n)$ has the largest entropy:

```math
H(p) \le \log n.
```

This is the formal statement that "knowing less means higher entropy". The
proof is a beautiful one-line application of KL divergence, and it is
machine-checked as `entropy_le_log_card` in
[`InformationTheory.lean`](../lean/Brane/InformationTheory.lean):

```lean
theorem entropy_le_log_card (p : Fin n → ℝ) (hn : 0 < n)
    (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) :
    entropy p ≤ Real.log n
```

We will see the proof idea in §3.4: $H(p) = \log n - D(p \Vert u)$, and
$D \ge 0$.

---

## §3.3 Cross-entropy: paying for the wrong model

Suppose the truth is $p$, but you encode or predict with $q$. Your average
surprise is now computed under the *truth* but using the *model's* probabilities:

```math
H(p,q) = -\sum_{i=1}^n p_i \log q_i.
```

This is the **cross-entropy**. It is not symmetric: $H(p,q) \ne H(q,p)$ in
general.

For $p=(0.5,0.5)$ and $q=(0.9,0.1)$:

```math
H(p,q) = -0.5\log 0.9 - 0.5\log 0.1 = 1.203973.
```

Compare with $H(p) = 0.693147$. The extra $0.510826$ nats is the price of
believing $q$ when the truth is $p$. That extra price is exactly the KL
divergence.

### Cross-entropy loss in one sentence

In classification, the truth is a one-hot distribution $p$ (the label), and
the model outputs $q = \mathrm{softmax}(z)$. Only the true class has $p_i = 1$,
so

```math
H(p,q) = -\log q_{\text{true class}}.
```

Minimising cross-entropy is therefore "maximise the log-probability the model
assigns to the right answer". The same formula appears in language modelling,
where $p$ is the empirical next-token distribution.

---

## §3.4 KL divergence: the extra cost

The **Kullback–Leibler divergence** from $p$ to $q$ is

```math
D(p \Vert q) = \sum_{i=1}^n p_i \log \frac{p_i}{q_i}.
```

It measures the extra average surprise incurred by using $q$ when the truth is
$p$. The algebra is immediate:

```math
D(p \Vert q)
= \sum_i p_i \log p_i - \sum_i p_i \log q_i
= H(p,q) - H(p).
```

Equivalently,

```math
H(p,q) = H(p) + D(p \Vert q).
```

This is the **entropy bridge**: cross-entropy is entropy plus divergence.
When $p$ is fixed (the data), minimising cross-entropy over the model $q$ is
the same as minimising $D(p \Vert q)$.

The Lean theorem is `klDiv_eq_crossEntropy_sub_entropy`:

```lean
theorem klDiv_eq_crossEntropy_sub_entropy (p q : Fin n → ℝ)
    (hp : ∀ i, p i ≠ 0) (hq : ∀ i, q i ≠ 0) :
    klDiv p q = crossEntropy p q - entropy p
```

### Gibbs' inequality: KL is never negative

```math
D(p \Vert q) \ge 0,
\qquad\text{with equality iff } p = q.
```

The proof is a term-by-term use of the inequality $\log x \le x - 1$:

```math
\log \frac{p_i}{q_i}
= -\log \frac{q_i}{p_i}
\ge -\left(\frac{q_i}{p_i} - 1\right)
= 1 - \frac{q_i}{p_i}.
```

Multiplying by $p_i > 0$ gives

```math
p_i \log \frac{p_i}{q_i} \ge p_i - q_i.
```

Summing over $i$ and using $\sum p_i = \sum q_i = 1$ gives

```math
D(p \Vert q) \ge \sum_i (p_i - q_i) = 0.
```

This is **Gibbs' inequality**, machine-checked as `klDiv_nonneg` in
[`InformationTheory.lean`](../lean/Brane/InformationTheory.lean). The
termwise lemma is `kl_term_lower`.

> **Why equality only when $p=q$.** The inequality $\log x \le x-1$ is strict
> unless $x=1$. Every term is therefore nonnegative, and the sum can only be
> zero if $p_i/q_i = 1$ for every $i$ with $p_i > 0$.

### KL is not a metric

KL is called a *divergence*, not a distance, because it fails two of the
metric axioms.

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
(which minimises $D(\hat p \Vert q)$) tends to cover all the data.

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
*shorter* than going directly. A metric cannot do that.

**3. It can be infinite.** If $p_i > 0$ but $q_i = 0$, then
$\log(p_i/q_i) = +\infty$. The executable shows

```text
D(d0 ‖ d1) = inf
W₁(d0, d1) = 1.000000
```

with $d_0=(1,0)$ and $d_1=(0,1)$. KL refuses to compare distributions with
disjoint supports; Wasserstein does not (Chapter 4).

### Local picture: KL is a curved squared distance

For $q$ close to $p$, write $q_i = p_i(1+\varepsilon_i)$ with
$\sum_i p_i \varepsilon_i = 0$. Taylor-expanding
$\log(1+\varepsilon) = \varepsilon - \varepsilon^2/2 + O(\varepsilon^3)$ gives

```math
D(p \Vert q)
\approx \frac12 \sum_{i=1}^n \frac{(p_i-q_i)^2}{p_i}.
```

This is a weighted squared distance — the **chi-square** approximation, with
weights $1/p_i$. It explains why KL looks like a distance locally (it is
positive, zero at $p=q$, and quadratic) even though globally it is asymmetric
and unbounded. It is also the reason KL defines a Riemannian geometry on the
space of distributions: the Fisher information metric.

> **A useful sanity check.** If you perturb a fair coin by $\pm\varepsilon$,
> the local formula gives $D \approx \frac12(\varepsilon^2/0.5 +
> \varepsilon^2/0.5) = 2\varepsilon^2$. The exact KL is
> $0.5\log(0.5/(0.5-\varepsilon)) + 0.5\log(0.5/(0.5+\varepsilon))$, which
> starts at $0$ with the same curvature.

---

## §3.5 Where KL shows up (and where Metropolis fits)

### Maximum likelihood is KL minimisation

Given data $x_1,\dots,x_N$, let $\hat p$ be the empirical distribution. The
log-likelihood of a model $q_\theta$ is

```math
\frac1N \sum_{j=1}^N \log q_\theta(x_j)
= \sum_i \hat p_i \log q_\theta(i)
= -H(\hat p, q_\theta).
```

Maximising likelihood is minimising cross-entropy, which (because
$H(\hat p)$ does not depend on $\theta$) is minimising
$D(\hat p \Vert q_\theta)$. This is why "KL loss" and "cross-entropy loss"
are the same training objective.

### Variational inference: the ELBO gap

For a Bayesian model with posterior $\pi(\theta \mid D)$, variational
inference picks a tractable family $q$ and minimises $D(q \Vert \pi)$. The
identity

```math
\log p(D) = \mathrm{ELBO}(q) + D(q \Vert \pi(\cdot \mid D))
```

says: maximising the evidence lower bound is exactly minimising the reverse
KL. Since $\log p(D)$ is fixed, the gap is the divergence.

### Metropolis does not minimise KL — it samples the target

Chapter 1's sampler produces samples from the posterior $\pi$; it does not
optimise a divergence. But KL is still the right language for *why* the
normalizing constant can be ignored:

* the target is $\pi(\theta) = U(\theta)/Z$;
* the chain only uses $\log \pi(\theta') - \log \pi(\theta)$;
* that difference is a KL-flavoured log ratio, and $Z$ cancels because it is
  the same constant in numerator and denominator.

Chapter 1 proved the cancellation over exact rationals in
[`MetropolisProofs.lean`](../lean/Brane/MetropolisProofs.lean). The present chapter explains the information
quantity that the ratio is measuring.

### Jensen–Shannon: a symmetric patch

If you want a symmetric, bounded divergence built from KL, use the mixture
$m = (p+q)/2$:

```math
\mathrm{JS}(p,q)
= \frac12 D(p \Vert m) + \frac12 D(q \Vert m).
```

It is symmetric, nonnegative, and bounded by $\log 2$; $\sqrt{\mathrm{JS}}$ is
a genuine metric. The Lean file proves nonnegativity and symmetry
(`jsDiv_nonneg`, `jsDiv_comm`); the executable prints
$\mathrm{JS}(p,q) = 0.101749$ for the coin example.

| divergence | symmetric? | triangle? | bounded? | finite on disjoint supports? |
|---|---|---|---|---|
| KL $D(p \Vert q)$ | no | no | no | no |
| JS | yes | $\sqrt{\mathrm{JS}}$ is a metric | yes, by $\log 2$ | yes |
| TV | yes | yes | yes, by $1$ | yes |
| Wasserstein $W_1$ | yes | yes | depends on the ground metric | yes |

The last row is the subject of Chapter 4 — and it is **not** a special case of
KL.

---

## §3.6 The Lean file

The formal companion lives in the main Mathlib package under `lean/Brane/`,
because it needs `Real.log` and Mathlib's big-operator library:

[`lean/Brane/InformationTheory.lean`](../lean/Brane/InformationTheory.lean)

| declaration | statement |
|---|---|
| `entropy p` | $H(p) = -\sum_i p_i \log p_i$ |
| `crossEntropy p q` | $H(p,q) = -\sum_i p_i \log q_i$ |
| `klDiv p q` | $D(p \Vert q) = \sum_i p_i \log(p_i/q_i)$ |
| `klDiv_eq_crossEntropy_sub_entropy` | $D(p \Vert q) = H(p,q) - H(p)$ |
| `klDiv_self` | $D(p \Vert p) = 0$ |
| `kl_term_lower` | $p_i - q_i \le p_i \log(p_i/q_i)$ |
| `klDiv_nonneg` | Gibbs' inequality: $0 \le D(p \Vert q)$ |
| `entropy_nonneg` | $0 \le H(p)$ for a distribution |
| `entropy_le_log_card` | $H(p) \le \log n$ (uniform is maximum entropy) |
| `jsDiv_nonneg`, `jsDiv_comm` | Jensen–Shannon is nonnegative and symmetric |

Check it from the repository root:

```console
cd lean
lake env lean Brane/InformationTheory.lean
```

There is no `sorry` in the file. The definitions are real numbers, with
positivity hypotheses where finiteness matters; the honest extended-real
statements (including $+\infty$ on disjoint supports) are demonstrated by the
executable instead.

---

## §3.7 Run the numbers yourself

From the repository root:

```console
cd lean
lake build
lake exe divergence
```

The full output is deterministic. The first block should read:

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

### Exercises

1. **By hand.** Compute $H(q)$ for $q=(0.9,0.1)$ from the two surprises
   $-\log 0.9$ and $-\log 0.1$. Confirm you get $0.325083$.
2. **Change the model.** In [`Brane/MetropolisDivergence.lean`](../lean/Brane/MetropolisDivergence.lean), change
   `q` to `#[0.75, 0.25]`. Predict whether $D(p \Vert q)$ goes up or down, then
   run it. (Hint: $q$ moved closer to $p$.)
3. **Asymmetry.** Swap `p` and `q` in the executable and confirm that
   $D(p \Vert q)$ and $D(q \Vert p)$ exchange values.
4. **Maximum entropy.** For $n=3$, compute $H$ of the uniform distribution.
   It should be $\log 3 = 1.098612$. Then try a skewed distribution and check
   it is smaller.
5. **Lean.** Prove `klDiv_self` is a one-liner after unfolding. Then try to
   prove that `klDiv` is not symmetric by exhibiting the concrete two-point
   counterexample (this is harder: you need to compare two logarithms).
6. **Read the proof.** Follow `kl_term_lower` → `klDiv_nonneg` and explain to
   a friend why the proof is just "$\log x \le x-1$, summed".

---

## 📚 Sources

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
* Mathlib's own Kullback–Leibler development:
  `Mathlib/InformationTheory/KullbackLeibler/` — the measure-theoretic
  generalisation of the finite definitions used here.

These notes are an independent explanation written for this repository; the
Lean declarations are the precise version of every claim.

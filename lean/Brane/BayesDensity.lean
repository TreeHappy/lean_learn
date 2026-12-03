import Brane.MetropolisSolver

/-!
## Bayes' theorem, in code

This module is the executable companion to `docs/bayesian-workflow.md` §2. The
concrete pieces of

    p(μ | x) = p(x | μ) p(μ) / Z = exp(logU(μ)) / Z,
    Z = ∫ exp(logU(μ')) dμ'

are `logPrior`, `logLikelihood` and `logU`. `Float.exp` is the exponential
function (the inverse of `Float.log`); it turns the log posterior back into a
density. `evidenceGrid` approximates the integral `Z` by the midpoint rule on a
finite grid. It exists only to display the whole equation: the sampler in
`MetropolisSolver.lean` never computes `Z`.
-/

def data : Array Float := #[
  2.8, 3.4, 2.9, 3.1, 3.6, 2.7, 3.2, 3.0, 3.5, 2.6,
  3.3, 3.1, 2.8, 3.4, 3.0, 3.2, 2.9, 3.6, 3.1, 2.7,
  3.4, 3.0, 3.3, 2.8, 3.2, 3.5, 2.9, 3.1, 3.0, 3.4,
  2.7, 3.3, 3.2, 2.9, 3.1, 3.0, 3.4, 2.8, 3.2, 3.1,
  3.0, 3.3, 2.9, 3.2, 3.1, 3.0, 2.8, 3.4, 3.2, 2.9
]

/-- `log p(μ)` for the `N(0, 25)` prior, without the constant `-log √(50π)`. -/
def logPrior (μ : Float) : Float :=
  -(μ * μ) / (2.0 * 25.0)

/-- `log p(x | μ)` for 50 conditionally independent `N(μ, 1)` observations,
without the constant `-25 log(2π)`. Both omitted constants are independent of
`μ`, so they cancel from every posterior ratio. -/
def logLikelihood (μ : Float) : Float :=
  data.foldl (fun acc x => acc - 0.5 * (x - μ) * (x - μ)) 0.0

/-- `logU(μ) = log p(x | μ) + log p(μ)`: the unnormalized log posterior. -/
def logU (μ : Float) : Float :=
  logPrior μ + logLikelihood μ

/-- The sampler's `Model` is exactly the `logU` above. -/
def model : Model := fun θ => logU θ[0]!

/-- `U(μ) = exp(model #[μ]) = p(x | μ) p(μ)`: the unnormalized posterior
density, written with the sampler's `Model` so the code matches the equation
`p(μ | x) = exp(model(μ)) / Z`. -/
def unnormalizedPosterior (μ : Float) : Float :=
  Float.exp (model #[μ])

/-- Midpoint-rule approximation of `Z = ∫ U(μ') dμ'` over `n` equal intervals
of `[lo, hi]`. This is a finite sum, not Mathlib's Lebesgue integral. -/
def evidenceGrid (lo hi : Float) (n : Nat) : Float :=
  if n = 0 then 0.0 else
    let h := (hi - lo) / Float.ofNat n
    (List.range n).foldl (fun acc k =>
      let μ := lo + (Float.ofNat k + 0.5) * h
      acc + unnormalizedPosterior μ * h) 0.0

/-- `p(μ | x) = U(μ) / Z`, with `Z` replaced by `evidenceGrid`. -/
def posteriorGrid (lo hi : Float) (n : Nat) (μ : Float) : Float :=
  let Z := evidenceGrid lo hi n
  if Z == 0.0 then 0.0 else unnormalizedPosterior μ / Z

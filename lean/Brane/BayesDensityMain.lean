import Brane.BayesDensity

/-!
Prints every term of the Bayes equation in `docs/bayesian-workflow.md` §2:
`exp`, `logU = model`, `U = exp(logU)`, `Z` (midpoint grid), and `U/Z`.

Run with `lake exe bayes-density` from `lean/`.
-/

namespace BayesDensity

def main : IO Unit := do
  let lo : Float := -2.0
  let hi : Float := 8.0
  let n := 20000
  let h := (hi - lo) / Float.ofNat n
  let Z := evidenceGrid lo hi n
  let mass := (List.range n).foldl (fun acc k =>
    let μ := lo + (Float.ofNat k + 0.5) * h
    acc + (unnormalizedPosterior μ / Z) * h) 0.0
  IO.println s!"exp(1.0) = {Float.exp 1.0}"
  IO.println s!"logU(3.0) = model(#[3.0]) = {logU 3.0}"
  IO.println s!"U(3.0) = exp(model(#[3.0])) = {unnormalizedPosterior 3.0}"
  IO.println s!"Z (midpoint, [-2,8], 20000 intervals) = {Z}"
  IO.println s!"p(3.0 | x) = U(3.0)/Z = {posteriorGrid lo hi n 3.0}"
  IO.println s!"p(3.5 | x) = U(3.5)/Z = {posteriorGrid lo hi n 3.5}"
  IO.println s!"grid mass check: sum_k p(μ_k|x) Δμ = {mass}"

end BayesDensity

def main : IO Unit := BayesDensity.main

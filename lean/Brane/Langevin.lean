/-
Copyright (c) 2026 Brane contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brane contributors
-/

import Std
import Mathlib.Tactic
import Brane.MetropolisSolver

/-!
# Langevin dynamics, MALA, and HMC

This file is the Lean companion of `docs/langevin-dynamics.md`. It uses the
same `Model`/`Solver` interface as `Brane.MetropolisSolver`, so the gradient
samplers here drop straight into `runChain`.

Two views of the same idea:

1. **Stochastic differential equations.** The Langevin SDE
   `dθ = ∇ log π(θ) dt + sqrt(2) dW` has invariant density `π`. A single
   Euler–Maruyama step is the MALA proposal, with a Hastings correction
   because the drift makes the proposal asymmetric.
2. **Hamiltonian mechanics.** Add a momentum `p ~ N(0, I)` and simulate
   `H(θ,p) = -log π(θ) + ‖p‖²/2` with the leapfrog scheme from
   `Brane.Ham.stormerVerlet`. The symplectic integrator nearly conserves `H`,
   so the Metropolis acceptance test `log u < H_old - H_new` accepts almost
   every move.

The file is executable (`Float` + `StdGen`) like `MetropolisSolver`. The small
formal results are algebraic shadows of the probabilistic statements: the
discrete OU variance recursion and its fixed point.

Namespace: `Brane.Langevin`.
-/

namespace Brane

namespace Langevin

/-! ## 1. Small array helpers -/

/-- The gradient of a log-posterior, in the same coordinates as `Model`. -/
abbrev GradModel := Array Float → Array Float

/-- Squared Euclidean norm of a parameter vector. -/
def sqNorm (v : Array Float) : Float :=
  v.foldl (fun acc x => acc + x * x) 0

/-- Zip two arrays with a pointwise operation. -/
def zipWith (f : Float → Float → Float) (a b : Array Float) : Array Float :=
  Array.ofFn (fun i : Fin a.size => f a[i]! b[i]!)

/-- Multiply every coordinate by a scalar. -/
def scale (c : Float) (v : Array Float) : Array Float :=
  v.map (fun x => c * x)

/-- Pointwise addition. -/
def addVec (a b : Array Float) : Array Float := zipWith (fun x y => x + y) a b

/-- Pointwise subtraction. -/
def subVec (a b : Array Float) : Array Float := zipWith (fun x y => x - y) a b

/-- Draw one standard normal per coordinate, threading the generator. -/
def randNormalVec : Nat → StdGen → Array Float × StdGen
  | 0, g => (#[], g)
  | n + 1, g =>
      let (z, g') := randNormal g
      let (v, g'') := randNormalVec n g'
      (v.push z, g'')

/-! ## 2. Euler–Maruyama and the Ornstein–Uhlenbeck process -/

/-- One Euler–Maruyama step of `dX = b(X)dt + σ(X)dW`. -/
noncomputable def emStep (b σ : ℝ → ℝ) (x dt ξ : ℝ) : ℝ :=
  x + b x * dt + σ x * Real.sqrt dt * ξ

/-- Langevin drift for potential `U` at inverse temperature `β`. -/
noncomputable def langevinDrift (β : ℝ) (U' : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(1 / β) * U' x

/-- Langevin diffusion coefficient at inverse temperature `β`. -/
noncomputable def langevinDiffusion (β : ℝ) (_x : ℝ) : ℝ :=
  Real.sqrt (2 / β)

/-- The exact update of the OU process `dX = -κX dt + σ dW`. Euler–Maruyama
approximates this by `x - κx·dt + σ√dt·ξ`; the exact step uses the decaying
variance instead. -/
noncomputable def ouStep (κ σ dt x ξ : ℝ) : ℝ :=
  let decay := Real.exp (-κ * dt)
  decay * x + σ * Real.sqrt ((1 - decay * decay) / (2 * κ)) * ξ

/-- Variance recursion of an AR(1) step `X' = aX + bξ` with `Var ξ = 1`. -/
def ouVarianceStep (a b v : ℝ) : ℝ := a * a * v + b * b

/-- The stationary variance of that recursion is `b²/(1-a²)`. -/
theorem ouVariance_fixed (a b v : ℝ) (ha : a * a ≠ 1) :
    ouVarianceStep a b v = v ↔ v = b * b / (1 - a * a) := by
  have hden : 1 - a * a ≠ 0 := by
    intro h0
    apply ha
    nlinarith
  have hden2 : 1 - a ^ 2 ≠ 0 := by simpa [pow_two] using hden
  unfold ouVarianceStep
  constructor
  · intro h
    have hv : (1 - a * a) * v = b * b := by nlinarith
    rw [← hv]
    field_simp [hden2]
  · intro h
    have hv : v * (1 - a * a) = b * b := by
      rw [h]
      field_simp [hden2]
    nlinarith

/-! ## 3. MALA — one Euler–Maruyama step plus Metropolis -/

/-- MALA proposal `θ' = θ + h∇logπ(θ) + √(2h)·ξ`. -/
def malaProposal (h : Float) (grad : GradModel) (θ ξ : Array Float) : Array Float :=
  addVec (addVec θ (scale h (grad θ))) (scale (Float.sqrt (2 * h)) ξ)

/-- The Hastings log-correction for the drifted Gaussian proposal:
`log q(θ | θ') - log q(θ' | θ)`. Constants cancel, leaving the difference of
the two squared residual norms divided by `4h`. -/
def logProposalRatio (h : Float) (grad : GradModel)
    (θ θ' : Array Float) : Float :=
  let fwd := subVec (subVec θ' θ) (scale h (grad θ))
  let rev := subVec (subVec θ θ') (scale h (grad θ'))
  (sqNorm fwd - sqNorm rev) / (4 * h)

/-- Metropolis-adjusted Langevin sampler. Same `Solver` shape as Ch. 1; only
`step` changes. Requires `h > 0` and a gradient of the *log* posterior. -/
def mala (h : Float) (grad : GradModel) : Solver where
  name := "mala"
  step := fun model θ gen =>
    if θ.size == 0 || h <= 0 then
      { params := θ, gen, accepted := false }
    else
      let (ξ, gen') := randNormalVec θ.size gen
      let θ' := malaProposal h grad θ ξ
      let logAccept := (model θ' - model θ) + logProposalRatio h grad θ θ'
      let (u, gen'') := randFloat gen'
      let u := if u == 0.0 then 0.000001 else u
      let accept := Float.log u < logAccept
      if accept then { params := θ', gen := gen'', accepted := true }
      else            { params := θ,  gen := gen'', accepted := false }

/-! ## 4. HMC — the Hamiltonian step behind the sampler zoo -/

/-- Hamiltonian energy `H(θ,p) = -log π(θ) + ‖p‖²/2`. This is exactly the
`Brane.Ham` splitting with kinetic energy `T(p) = ‖p‖²/2` and potential
`V(θ) = -log π(θ)`. -/
def hamiltonianEnergy (model : Model) (θ p : Array Float) : Float :=
  -model θ + 0.5 * sqNorm p

/-- Leapfrog / Störmer–Verlet step for the same splitting. The force is
`∇logπ`, i.e. `-∇V`. -/
def leapfrog (h : Float) (grad : GradModel) (θ p : Array Float) :
    Array Float × Array Float :=
  let p₁ := addVec p (scale (h / 2) (grad θ))
  let θ' := addVec θ (scale h p₁)
  let p' := addVec p₁ (scale (h / 2) (grad θ'))
  (θ', p')

/-- Hamiltonian Monte Carlo: refresh momentum, run `L` leapfrog steps, then
accept with `min(1, exp(H_old - H_new))`. -/
def hmc (h : Float) (L : Nat) (grad : GradModel) : Solver where
  name := "hmc"
  step := fun model θ gen =>
    if θ.size == 0 || h <= 0 then
      { params := θ, gen, accepted := false }
    else
      let (p, gen₁) := randNormalVec θ.size gen
      let e₀ := hamiltonianEnergy model θ p
      let rec loop (k : Nat) (θₖ pₖ : Array Float) :
          Array Float × Array Float :=
        if k = 0 then (θₖ, pₖ)
        else
          let (θₙ, pₙ) := leapfrog h grad θₖ pₖ
          loop (k - 1) θₙ pₙ
        termination_by k
      let (θ', p') := loop L θ p
      let e₁ := hamiltonianEnergy model θ' p'
      let (u, gen₂) := randFloat gen₁
      let u := if u == 0.0 then 0.000001 else u
      let accept := Float.log u < e₀ - e₁
      if accept then { params := θ', gen := gen₂, accepted := true }
      else            { params := θ,  gen := gen₂, accepted := false }

end Langevin

end Brane

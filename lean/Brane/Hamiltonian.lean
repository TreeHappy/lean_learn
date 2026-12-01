/-
Copyright (c) 2026 Brane contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brane contributors
-/

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Tactic

/-!
# Hamiltonian mechanics and symplectic integrators

This file is the Lean companion of `docs/hamiltonian-mechanics.md`. It is the
Hamiltonian shadow of the Lagrangian story in `Brane.VarCalc` and the numerical
story in `docs/ode-numerics.md`.

For one canonical pair `(q, p)` the phase space is `ℝ × ℝ`. The symplectic
form `ω(u, v) = u₁v₂ - u₂v₁` measures oriented area; Hamilton's equation is

    q̇ = ∂H/∂p,     ṗ = -∂H/∂q.

The Poisson bracket `{F, G} = ω(X_F, X_G)` is the derivative of `F` along the
flow of `G`. The first group of theorems below is algebraic: energy
conservation and skew-symmetry of the bracket need no differentiability
hypotheses once the partial derivatives are written as `fderiv` values.

The second group replaces calculus by linear algebra. A linear map preserves
`ω` exactly when its determinant is `1`. For the harmonic oscillator
`H = p²/2 + k·q²/2` we prove that symplectic Euler and Störmer–Verlet both
have determinant `1`, and that Verlet preserves an exact modified energy
`k(1 - h²k/4)q² + p²`. That is the precise sense in which a symplectic method
"conserves energy": it conserves a nearby Hamiltonian, not the original one.

Namespace: `Brane.Ham`.
-/

namespace Brane

namespace Ham

/-! ## 1. The canonical phase plane -/

/-- A point of the one-dimensional phase plane: position `q`, momentum `p`. -/
abbrev Phase := ℝ × ℝ

/-- The canonical symplectic form: oriented area of the parallelogram spanned
by `u` and `v`. -/
def omega (u v : Phase) : ℝ := u.1 * v.2 - u.2 * v.1

theorem omega_self (u : Phase) : omega u u = 0 := by
  simp [omega]
  ring

theorem omega_skew (u v : Phase) : omega v u = -omega u v := by
  simp [omega]
  ring

theorem omega_add_left (u v w : Phase) : omega (u + v) w = omega u w + omega v w := by
  rcases u with ⟨u₁, u₂⟩
  rcases v with ⟨v₁, v₂⟩
  rcases w with ⟨w₁, w₂⟩
  simp [omega]
  ring

theorem omega_smul_left (a : ℝ) (u v : Phase) : omega (a • u) v = a * omega u v := by
  rcases u with ⟨u₁, u₂⟩
  rcases v with ⟨v₁, v₂⟩
  simp [omega]
  ring

/-! ## 2. Hamilton's equation and the Poisson bracket -/

/-- Partial derivative of `H` in the position direction. -/
noncomputable def dq (H : Phase → ℝ) (z : Phase) : ℝ := (fderiv ℝ H z) (1, 0)

/-- Partial derivative of `H` in the momentum direction. -/
noncomputable def dp (H : Phase → ℝ) (z : Phase) : ℝ := (fderiv ℝ H z) (0, 1)

/-- Hamilton's vector field `X_H = (∂H/∂p, -∂H/∂q)`. -/
noncomputable def hamiltonianField (H : Phase → ℝ) (z : Phase) : Phase :=
  (dp H z, -dq H z)

/-- The Poisson bracket `{F, G} = ω(X_F, X_G)`. In coordinates it is
`∂F/∂q · ∂G/∂p - ∂F/∂p · ∂G/∂q`. -/
noncomputable def poisson (F G : Phase → ℝ) (z : Phase) : ℝ :=
  dq F z * dp G z - dp F z * dq G z

theorem poisson_skew (F G : Phase → ℝ) (z : Phase) :
    poisson G F z = -poisson F G z := by
  simp [poisson]
  ring

theorem poisson_self (F : Phase → ℝ) (z : Phase) : poisson F F z = 0 := by
  simp [poisson]
  ring

/-- The derivative of `F` along the flow of `H`, written with the bracket. -/
noncomputable def alongFlow (F H : Phase → ℝ) (z : Phase) : ℝ :=
  dq F z * dp H z + dp F z * (-dq H z)

/-- Every Hamiltonian is constant along its own flow: `{H, H} = 0`. -/
theorem energy_conserved (H : Phase → ℝ) (z : Phase) : alongFlow H H z = 0 := by
  simp [alongFlow]
  ring

/-! ## 3. Linear symplectic maps -/

/-- A linear map of the phase plane, with matrix `[[a, b], [c, d]]`. -/
structure LinMap where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

namespace LinMap

/-- Apply a linear map to a phase point. -/
def apply (M : LinMap) (z : Phase) : Phase :=
  (M.a * z.1 + M.b * z.2, M.c * z.1 + M.d * z.2)

/-- Its determinant. -/
def det (M : LinMap) : ℝ := M.a * M.d - M.b * M.c

/-- Composition `M ∘ N`, matching `M.apply (N.apply z)`. -/
def comp (M N : LinMap) : LinMap :=
  ⟨M.a * N.a + M.b * N.c, M.a * N.b + M.b * N.d,
   M.c * N.a + M.d * N.c, M.c * N.b + M.d * N.d⟩

theorem det_comp (M N : LinMap) : (comp M N).det = M.det * N.det := by
  simp [det, comp]
  ring

/-- In two dimensions, preserving the symplectic form is the same as having
determinant one. -/
theorem preserves_omega_iff_det (M : LinMap) :
    (∀ u v : Phase, omega (apply M u) (apply M v) = omega u v) ↔ M.det = 1 := by
  constructor
  · intro h
    have h' := h (1, 0) (0, 1)
    simp [omega, apply] at h'
    simpa [det, mul_comm] using h'
  · intro hdet u v
    have hdet0 : M.a * M.d - M.b * M.c = 1 := by simpa [det] using hdet
    rcases u with ⟨x, y⟩
    rcases v with ⟨s, t⟩
    simp only [omega, apply]
    ring_nf
    linear_combination (x * t - y * s) * hdet0

end LinMap

/-! ## 4. One-step integrators -/

/-- Symplectic Euler for a separable Hamiltonian `H(q,p) = T(p) + V(q)`.
`τ = T'` and `f = -V'` (the force). Momentum is updated first, then position
uses the *new* momentum. -/
def symplecticEuler (τ f : ℝ → ℝ) (z : Phase) (h : ℝ) : Phase :=
  let p' := z.2 + h * f z.1
  (z.1 + h * τ p', p')

/-- Störmer–Verlet (kick–drift–kick), the same leapfrog pattern used by HMC. -/
noncomputable def stormerVerlet (τ f : ℝ → ℝ) (z : Phase) (h : ℝ) : Phase :=
  let p₁ := z.2 + (h / 2) * f z.1
  let q' := z.1 + h * τ p₁
  let p' := p₁ + (h / 2) * f q'
  (q', p')

/-- The harmonic oscillator `H = p²/2 + k·q²/2` has force `q ↦ -kq` and
`τ(p) = p`. Its symplectic Euler step is a linear map. -/
def harmonicSymplecticEuler (k h : ℝ) : LinMap :=
  ⟨1 - h * h * k, h, -h * k, 1⟩

theorem symplecticEuler_harmonic (k h : ℝ) (z : Phase) :
    symplecticEuler (fun p : ℝ => p) (fun q : ℝ => -k * q) z h =
      (harmonicSymplecticEuler k h).apply z := by
  ext <;> simp [symplecticEuler, harmonicSymplecticEuler, LinMap.apply] <;> ring

theorem harmonicSymplecticEuler_det (k h : ℝ) :
    (harmonicSymplecticEuler k h).det = 1 := by
  simp [harmonicSymplecticEuler, LinMap.det]
  ring

/-- The Verlet step for the harmonic oscillator, as a linear map. -/
noncomputable def harmonicVerlet (k h : ℝ) : LinMap :=
  let a := 1 - h * h * k / 2
  ⟨a, h, -h * k * (1 + a) / 2, a⟩

theorem stormerVerlet_harmonic (k h : ℝ) (z : Phase) :
    stormerVerlet (fun p : ℝ => p) (fun q : ℝ => -k * q) z h =
      (harmonicVerlet k h).apply z := by
  ext <;> simp [stormerVerlet, harmonicVerlet, LinMap.apply] <;> ring

theorem harmonicVerlet_det (k h : ℝ) : (harmonicVerlet k h).det = 1 := by
  simp [harmonicVerlet, LinMap.det]
  ring_nf

/-- The modified energy that Verlet preserves exactly for the harmonic
oscillator. It is the true energy plus an `O(h²)` correction. -/
noncomputable def verletEnergy (k h : ℝ) (q p : ℝ) : ℝ :=
  k * (1 - h * h * k / 4) * q * q + p * p

theorem harmonicVerlet_energy (k h q p : ℝ) :
    verletEnergy k h ((harmonicVerlet k h).apply (q, p)).1
      ((harmonicVerlet k h).apply (q, p)).2 = verletEnergy k h q p := by
  simp [verletEnergy, harmonicVerlet, LinMap.apply]
  ring_nf

end Ham

end Brane

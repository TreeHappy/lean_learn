/-
Copyright (c) 2026 Brane contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brane contributors
-/

import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic

/-!
# Constrained optimization and the discrete Euler–Lagrange equation

This file is the Lean companion of `docs/calculus-of-variations.md`. It
formalises the two finite-dimensional shadows of the calculus of variations:

1. **Lagrange multipliers.** `lagrange_multiplier_plane` is a coordinate
   version of Mathlib's `IsLocalExtrOn.exists_multipliers_of_hasStrictFDerivAt_1d`.
   If `φ` has a local extremum on the level set `ψ q = ψ p` and `ψ` really has
   a nonzero derivative there, then the gradient of `φ` is a scalar multiple
   of the gradient of `ψ`.

2. **The discrete Euler–Lagrange equation.** A path is a function
   `q : ℕ → ℝ`; its action is the sum of `L (q k) (q (k+1)) * dt` over the
   edges. `discreteEulerLagrange` varies one interior vertex `q j` and uses
   Fermat's theorem (`IsLocalMin.hasDerivAt_eq_zero`) to show that the two
   adjacent partial derivatives add to zero. This is the exact statement that
   turns "the action is stationary" into a recurrence for a minimising path.

The continuous theory is derived in the notes: `S[q] = ∫ L(t, q, q̇) dt`,
the first variation `δS`, and integration by parts give
`∂L/∂q - d/dt (∂L/∂q̇) = 0`. The theorem here is what that equation becomes
when the path is replaced by finitely many samples.

Namespace: `Brane.VarCalc`.
-/

namespace Brane.VarCalc

/-! ## Lagrange multipliers in the plane -/

/-- A point of the plane. -/
abbrev Point := ℝ × ℝ

/-- The gradient of `φ` at `p`, read off from its Fréchet derivative in the
two coordinate directions. -/
noncomputable def gradient (φ : Point → ℝ) (p : Point) : Point :=
  ((fderiv ℝ φ p) (1, 0), (fderiv ℝ φ p) (0, 1))

/-- **Lagrange multiplier theorem, one constraint in the plane.**

If `φ` has a local extremum at `p` on the level set `{q | ψ q = ψ p}`, both
`φ` and `ψ` are `C¹`, and `ψ` has a nonzero derivative at `p`, then there is a
real number `lam` with `gradient φ p = lam • gradient ψ p` (written out
coordinatewise).

Mathlib's theorem gives multipliers `(a, b) ≠ 0` with
`a • ψ' + b • φ' = 0`; the nondegeneracy hypothesis `hψ'` forces `b ≠ 0`,
so `lam = -a / b`. -/
theorem lagrange_multiplier_plane
    (φ ψ : Point → ℝ) (p : Point)
    (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ)
    (hextr : IsLocalExtrOn φ {q | ψ q = ψ p} p)
    (hψ' : fderiv ℝ ψ p ≠ 0) :
    ∃ lam : ℝ, gradient φ p = (lam * (gradient ψ p).1, lam * (gradient ψ p).2) := by
  let φ' : Point →L[ℝ] ℝ := fderiv ℝ φ p
  let ψ' : Point →L[ℝ] ℝ := fderiv ℝ ψ p
  have hφs : HasStrictFDerivAt φ φ' p := by
    simpa [φ'] using hφ.hasStrictFDerivAt (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  have hψs : HasStrictFDerivAt ψ ψ' p := by
    simpa [ψ'] using hψ.hasStrictFDerivAt (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  rcases hextr.exists_multipliers_of_hasStrictFDerivAt_1d hψs hφs with ⟨a, b, hab, hlin⟩
  have hb : b ≠ 0 := by
    intro hb
    have ha : a ≠ 0 := by
      intro ha
      apply hab
      ext <;> simp [ha, hb]
    have hzero : ψ' = 0 := by
      have hz := hlin
      rw [hb] at hz
      simp at hz
      exact hz.resolve_left ha
    exact hψ' (by simpa [ψ'] using hzero)
  refine ⟨-a / b, ?_⟩
  have hclm : φ' = (-a / b) • ψ' := by
    apply ContinuousLinearMap.ext
    intro v
    have hv := congrArg (fun (L : Point →L[ℝ] ℝ) => L v) hlin
    simp only [add_apply, smul_apply, zero_apply, smul_eq_mul] at hv
    simp only [smul_apply, smul_eq_mul]
    field_simp [hb]
    linarith
  ext <;> simp [gradient, φ', ψ', hclm]

/-! ## The discrete variational principle

A path has `N + 1` vertices `q 0, ..., q N` joined by `N` edges. A local
variation moves one interior vertex `q j` (`0 < j < N`); every other vertex is
held fixed. Only the two edges touching `q j` depend on the variation, which
is why the derivative of the whole action collapses to two terms. -/

/-- Replace the vertex `q j` by `x`, leaving all other vertices fixed. -/
noncomputable def vary (q : ℕ → ℝ) (j : ℕ) (x : ℝ) : ℕ → ℝ :=
  fun k => if k = j then x else q k

/-- The discrete action: a sum over the `N` edges of the path. The factor
`dt` is the time step; it does not affect which paths are stationary as long
as `dt ≠ 0`. -/
noncomputable def action (L : ℝ → ℝ → ℝ) (dt : ℝ) (N : ℕ) (q : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, L (q k) (q (k + 1)) * dt

/-- **The discrete Euler–Lagrange equation.**

Suppose `q` locally minimises the action when only the interior vertex `q j`
is varied (`0 < j`). Let the two slices

* `y ↦ L (q (j-1)) y` (the incoming edge), and
* `x ↦ L x (q (j+1))` (the outgoing edge)

be differentiable at `q j`. Then their derivatives sum to zero:

```text
∂₂L(q(j-1), q(j)) + ∂₁L(q(j), q(j+1)) = 0.
```

This is the finite-dimensional version of `∂L/∂q - d/dt (∂L/∂q̇) = 0`.
Endpoints are fixed because the variation never changes `q 0` or `q N`. -/
theorem discreteEulerLagrange
    (L : ℝ → ℝ → ℝ) (dt : ℝ) (N j : ℕ) (q : ℕ → ℝ)
    (hj0 : 0 < j) (hjN : j < N) (hdt : dt ≠ 0)
    (hprev : DifferentiableAt ℝ (fun y => L (q (j - 1)) y) (q j))
    (hnext : DifferentiableAt ℝ (fun x => L x (q (j + 1))) (q j))
    (hmin : IsLocalMin (fun x => action L dt N (vary q j x)) (q j)) :
    deriv (fun y => L (q (j - 1)) y) (q j) +
      deriv (fun x => L x (q (j + 1))) (q j) = 0 := by
  let prev : ℝ := deriv (fun y => L (q (j - 1)) y) (q j)
  let next : ℝ := deriv (fun x => L x (q (j + 1))) (q j)
  have hterm : ∀ k ∈ Finset.range N,
      HasDerivAt (fun x : ℝ => L (vary q j x k) (vary q j x (k + 1)) * dt)
        (if k = j - 1 then dt * prev else if k = j then dt * next else 0) (q j) := by
    intro k hk
    by_cases hkp : k = j - 1
    · subst k
      have hk_ne_j : j - 1 ≠ j := by omega
      have hkp1 : (j - 1) + 1 = j := by omega
      have hd := hprev.hasDerivAt.mul_const dt
      simpa [vary, hkp1, hk_ne_j, prev, mul_comm] using hd
    · by_cases hkcur : k = j
      · subst k
        have hj_ne : j ≠ j + 1 := by omega
        have hj_ne_prev : j ≠ j - 1 := by omega
        have hd := hnext.hasDerivAt.mul_const dt
        simpa [vary, hj_ne, hj_ne_prev, next, mul_comm] using hd
      · have hk1_ne : k + 1 ≠ j := by
          intro h
          apply hkp
          omega
        have hd : HasDerivAt (fun _ : ℝ => L (q k) (q (k + 1)) * dt) 0 (q j) :=
          hasDerivAt_const (q j) (L (q k) (q (k + 1)) * dt)
        simpa [vary, hkcur, hkp, hk1_ne] using hd
  have hsum : HasDerivAt (fun x : ℝ => action L dt N (vary q j x))
      (∑ k ∈ Finset.range N,
        if k = j - 1 then dt * prev else if k = j then dt * next else 0) (q j) := by
    simpa only [action, Finset.sum_fn] using
      (HasDerivAt.sum (u := Finset.range N) (x := q j)
        (fun k hk => hterm k hk))
  have hjm1_lt : j - 1 < N := by omega
  have hne_idx : j - 1 ≠ j := by omega
  have hsplit :
      (∑ k ∈ Finset.range N,
        if k = j - 1 then dt * prev else if k = j then dt * next else 0) =
        (∑ k ∈ Finset.range N, if k = j - 1 then dt * prev else 0) +
          (∑ k ∈ Finset.range N, if k = j then dt * next else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases h1 : k = j - 1 <;> by_cases h2 : k = j <;>
      simp [h1, h2, hne_idx, Ne.symm hne_idx]
  have hsum_simpl :
      (∑ k ∈ Finset.range N,
        if k = j - 1 then dt * prev else if k = j then dt * next else 0) =
        dt * (prev + next) := by
    rw [hsplit]
    simp [hjm1_lt, hjN, mul_add]
  have hzero := IsLocalMin.hasDerivAt_eq_zero hmin hsum
  rw [hsum_simpl] at hzero
  have hp : prev + next = 0 := (mul_eq_zero.mp hzero).resolve_left hdt
  simpa [prev, next] using hp

end Brane.VarCalc

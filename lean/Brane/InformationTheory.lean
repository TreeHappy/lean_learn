/-
Copyright (c) 2026 Brane contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brane contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Finite information theory: entropy, KL divergence, Wasserstein-1

This file formalises the finite-outcome core of the divergence chapters
`docs/entropy-and-kl.md` and `docs/wasserstein.md`.  For a distribution
`p : Fin n → ℝ` (nonnegative, summing to one):

* `entropy p`        = `-∑ i, p i * log (p i)`  (Shannon entropy, nats);
* `crossEntropy p q` = `-∑ i, p i * log (q i)`;
* `klDiv p q`        =  `∑ i, p i * log (p i / q i)`.

The main results are:

* `klDiv_eq_crossEntropy_sub_entropy` — the bridge that makes
  "minimise cross-entropy" and "minimise KL" the same task;
* `klDiv_nonneg` — Gibbs' inequality `0 ≤ D(p ‖ q)`;
* `entropy_le_log_card` — the uniform distribution maximises entropy;
* `jsDiv_nonneg` and `jsDiv_comm` — the Jensen–Shannon symmetrisation;
* `wasserstein1_nonneg`, `wasserstein1_self`, `wasserstein1_comm` — the
  first properties of the one-dimensional optimal-transport distance.

`klDiv` is a real number here, not an extended one.  The hypotheses
`∀ i, 0 < q i` keep every logarithm finite; without them the honest value is
often `+∞` (as the executable `Divergence.lean` demonstrates with disjoint
supports).
-/

namespace Brane.Info

open Finset Real
open scoped BigOperators

variable {n : ℕ}

/-- Shannon entropy in nats. -/
noncomputable def entropy (p : Fin n → ℝ) : ℝ :=
  -∑ i, p i * Real.log (p i)

/-- Cross-entropy in nats: the average surprise of `q` under data `p`. -/
noncomputable def crossEntropy (p q : Fin n → ℝ) : ℝ :=
  -∑ i, p i * Real.log (q i)

/-- Kullback–Leibler divergence `D(p ‖ q)` in nats. -/
noncomputable def klDiv (p q : Fin n → ℝ) : ℝ :=
  ∑ i, p i * Real.log (p i / q i)

/-- **The entropy bridge.** KL divergence is cross-entropy minus entropy.

This is the reason "minimise cross-entropy" and "minimise KL" are the same
optimisation whenever the data entropy `H(p)` does not depend on the model. -/
theorem klDiv_eq_crossEntropy_sub_entropy (p q : Fin n → ℝ)
    (hp : ∀ i, p i ≠ 0) (hq : ∀ i, q i ≠ 0) :
    klDiv p q = crossEntropy p q - entropy p := by
  unfold klDiv crossEntropy entropy
  have h : -∑ i, p i * Real.log (q i) - -∑ i, p i * Real.log (p i)
      = ∑ i, (p i * Real.log (p i) - p i * Real.log (q i)) := by
    calc
      -∑ i, p i * Real.log (q i) - -∑ i, p i * Real.log (p i)
          = (∑ i, p i * Real.log (p i)) - (∑ i, p i * Real.log (q i)) := by
              ring
      _ = ∑ i, (p i * Real.log (p i) - p i * Real.log (q i)) := by
              rw [← Finset.sum_sub_distrib]
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.log_div (hp i) (hq i)]
  ring

/-- KL divergence of a distribution from itself is zero. -/
theorem klDiv_self (p : Fin n → ℝ) (hp : ∀ i, p i ≠ 0) :
    klDiv p p = 0 := by
  unfold klDiv
  simp [hp]

/-- A single KL term is bounded below by the mass difference `a - b`.

This is the termwise form of `log x ≤ x - 1`, applied to `x = b / a`. -/
theorem kl_term_lower (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a - b ≤ a * Real.log (a / b) := by
  have hbpa : 0 < b / a := div_pos hb ha
  have hlog := Real.log_le_sub_one_of_pos hbpa
  rw [Real.log_div (ne_of_gt hb) (ne_of_gt ha)] at hlog
  have h : 1 - b / a ≤ Real.log a - Real.log b := by linarith
  have hm := mul_le_mul_of_nonneg_left h (le_of_lt ha)
  have hsimp : a * (1 - b / a) = a - b := by
    field_simp [ne_of_gt ha]
  rw [Real.log_div (ne_of_gt ha) (ne_of_gt hb)]
  linarith

/-- **Gibbs' inequality**: KL divergence is nonnegative. -/
theorem klDiv_nonneg (p q : Fin n → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1) :
    0 ≤ klDiv p q := by
  have hterm : ∀ i, p i - q i ≤ p i * Real.log (p i / q i) := fun i =>
    kl_term_lower (p i) (q i) (hp i) (hq i)
  have hsum : ∑ i, (p i - q i) ≤ klDiv p q := by
    unfold klDiv
    exact Finset.sum_le_sum fun i _ => hterm i
  have hzero : ∑ i, (p i - q i) = 0 := by
    rw [Finset.sum_sub_distrib, hp1, hq1, sub_self]
  linarith

/-- Shannon entropy is nonnegative for a distribution on a finite set. -/
theorem entropy_nonneg (p : Fin n → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) :
    0 ≤ entropy p := by
  unfold entropy
  rw [neg_nonneg]
  apply Finset.sum_nonpos
  intro i _
  have hlog : Real.log (p i) ≤ 0 := Real.log_nonpos (hp0 i) (hp1 i)
  have hmul : p i * Real.log (p i) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hp0 i) hlog
  simpa using hmul

/-- **Maximum entropy.** Among all distributions on `n` outcomes, the uniform
distribution has the largest entropy: `entropy p ≤ log n`. -/
theorem entropy_le_log_card (p : Fin n → ℝ) (hn : 0 < n)
    (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) :
    entropy p ≤ Real.log n := by
  let u : Fin n → ℝ := fun _ => (n : ℝ)⁻¹
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hu : ∀ i, 0 < u i := fun _ => inv_pos.mpr hnpos
  have hu1 : ∑ i : Fin n, u i = 1 := by
    simp [u, hn.ne']
  have hkl := klDiv_nonneg p u hp hu hp1 hu1
  have hkl_eq : klDiv p u = Real.log n - entropy p := by
    unfold klDiv entropy
    have hterm : ∀ i, p i * Real.log (p i / u i)
        = p i * Real.log (p i) + p i * Real.log n := by
      intro i
      rw [Real.log_div (ne_of_gt (hp i)) (ne_of_gt (hu i))]
      simp only [u, Real.log_inv]
      ring
    calc
      ∑ i, p i * Real.log (p i / u i)
          = ∑ i, (p i * Real.log (p i) + p i * Real.log n) := by
              exact Finset.sum_congr rfl fun i _ => hterm i
      _ = (∑ i, p i * Real.log (p i)) + (∑ i, p i) * Real.log n := by
              rw [Finset.sum_add_distrib, Finset.sum_mul]
      _ = -(-∑ i, p i * Real.log (p i)) + Real.log n := by
              rw [hp1, one_mul]
              ring
      _ = Real.log n - -∑ i, p i * Real.log (p i) := by ring
  linarith

/-- The empirical CDF of `p` on the ordered points `0, 1, ..., n-1`. -/
noncomputable def cdf (p : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i : Fin n, if (i : ℕ) ≤ k then p i else 0

/-- **One-dimensional Wasserstein-1 distance** on the ordered points
`0, 1, ..., n-1`: the area between the two CDFs.  This is the exact `W₁`
formula for distributions on a line with unit spacing.

Unlike `klDiv`, this is defined even when the supports are disjoint. -/
noncomputable def wasserstein1 (p q : Fin n → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n - 1), |cdf p k - cdf q k|

theorem wasserstein1_nonneg (p q : Fin n → ℝ) : 0 ≤ wasserstein1 p q := by
  unfold wasserstein1
  exact Finset.sum_nonneg fun k _ => abs_nonneg _

theorem wasserstein1_self (p : Fin n → ℝ) : wasserstein1 p p = 0 := by
  unfold wasserstein1
  simp

theorem wasserstein1_comm (p q : Fin n → ℝ) :
    wasserstein1 p q = wasserstein1 q p := by
  unfold wasserstein1
  exact Finset.sum_congr rfl fun k _ => abs_sub_comm _ _

/-- **Jensen–Shannon divergence**: the symmetric, bounded cousin of KL. -/
noncomputable def jsDiv (p q : Fin n → ℝ) : ℝ :=
  1 / 2 * klDiv p (fun i => (p i + q i) / 2) +
    1 / 2 * klDiv q (fun i => (p i + q i) / 2)

theorem jsDiv_nonneg (p q : Fin n → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1) :
    0 ≤ jsDiv p q := by
  have hm : ∀ i, 0 < (p i + q i) / 2 := fun i => by linarith [hp i, hq i]
  have hm1 : ∑ i, (p i + q i) / 2 = 1 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, hp1, hq1]
    norm_num
  have h1 := klDiv_nonneg p (fun i => (p i + q i) / 2) hp hm hp1 hm1
  have h2 := klDiv_nonneg q (fun i => (p i + q i) / 2) hq hm hq1 hm1
  unfold jsDiv
  nlinarith

theorem jsDiv_comm (p q : Fin n → ℝ) : jsDiv p q = jsDiv q p := by
  unfold jsDiv
  have hm : (fun i => (p i + q i) / 2) = fun i => (q i + p i) / 2 := by
    ext i
    ring
  rw [hm]
  ring

end Brane.Info

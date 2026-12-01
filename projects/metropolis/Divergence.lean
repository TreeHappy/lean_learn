import Std

/-!
# A numerical lab: entropy, KL divergence, and Wasserstein distance

This is the runnable companion to `learn-metropolis/03-entropy-and-kl.md` and
`learn-metropolis/04-wasserstein.md`.  All distributions are finite arrays of
nonnegative weights that sum to one, except where noted.

Run it from `projects/metropolis` with

```console
lake exe divergence
```

The printed numbers are the ones quoted in the two chapters (and the script is
deterministic, so they can be checked byte for byte).
-/

namespace Divergence

/-- Sum `f 0 + f 1 + ... + f (n-1)`. -/
def sumRange (n : Nat) (f : Nat → Float) : Float :=
  (List.range n).foldl (fun acc i => acc + f i) 0.0

/-- Shannon entropy `H(p) = -∑ pᵢ log pᵢ`, in nats. -/
def entropy (p : Array Float) : Float :=
  -sumRange p.size fun i =>
    let x := p[i]!
    if x == 0.0 then 0.0 else x * Float.log x

/-- Cross-entropy `H(p, q) = -∑ pᵢ log qᵢ`, in nats. -/
def crossEntropy (p q : Array Float) : Float :=
  -sumRange p.size fun i =>
    let x := p[i]!
    if x == 0.0 then 0.0 else x * Float.log q[i]!

/-- KL divergence `D(p ‖ q) = ∑ pᵢ log(pᵢ / qᵢ)`, in nats.

It is `+∞` when `p` puts mass where `q` has a zero. -/
def kl (p q : Array Float) : Float :=
  if (List.range p.size).any (fun i => p[i]! > 0.0 && q[i]! == 0.0) then
    Float.inf
  else
    sumRange p.size fun i =>
      let x := p[i]!
      let y := q[i]!
      if x == 0.0 then 0.0 else x * Float.log (x / y)

/-- The mixture `(p + q) / 2`. -/
def mix (p q : Array Float) : Array Float :=
  (Array.range p.size).map fun i => (p[i]! + q[i]!) / 2.0

/-- Jensen–Shannon divergence: a symmetric, bounded cousin of KL. -/
def js (p q : Array Float) : Float :=
  0.5 * kl p (mix p q) + 0.5 * kl q (mix p q)

/-- Empirical CDF at `k` (for atoms at `0, 1, ..., n-1`). -/
def cdf (p : Array Float) (k : Nat) : Float :=
  sumRange p.size fun i => if i ≤ k then p[i]! else 0.0

/-- `W₁` on the line: the area between the two CDFs (unit spacing). -/
def wasserstein1 (p q : Array Float) : Float :=
  sumRange (p.size - 1) fun k => Float.abs (cdf p k - cdf q k)

def sq (x : Float) : Float := x * x

/-- KL between one-dimensional Gaussians `N(μ₁, σ₁²)` and `N(μ₂, σ₂²)`. -/
def klGaussian (μ₁ σ₁ μ₂ σ₂ : Float) : Float :=
  Float.log (σ₂ / σ₁) + (sq σ₁ + sq (μ₁ - μ₂)) / (2.0 * sq σ₂) - 0.5

/-- `W₂` between one-dimensional Gaussians. -/
def w2Gaussian (μ₁ σ₁ μ₂ σ₂ : Float) : Float :=
  Float.sqrt (sq (μ₁ - μ₂) + sq (σ₁ - σ₂))

def showDist (name : String) (p : Array Float) : IO Unit :=
  IO.println s!"{name} = {p.toList}"

def main : IO Unit := do
  let p := #[0.5, 0.5]
  let q := #[0.9, 0.1]

  IO.println "== 1. entropy, cross-entropy, KL (nats) =="
  showDist "p" p
  showDist "q" q
  IO.println s!"H(p)          = {entropy p}"
  IO.println s!"H(q)          = {entropy q}"
  IO.println s!"H(p, q)       = {crossEntropy p q}"
  IO.println s!"D(p ‖ q)      = {kl p q}"
  IO.println s!"D(q ‖ p)      = {kl q p}"
  IO.println s!"H(p, q) - H(p) = {crossEntropy p q - entropy p}"
  IO.println s!"JS(p, q)      = {js p q}"

  IO.println ""
  IO.println "== 2. KL is not symmetric =="
  IO.println s!"D(p ‖ q) = {kl p q}"
  IO.println s!"D(q ‖ p) = {kl q p}"

  IO.println ""
  IO.println "== 3. KL does not obey the triangle inequality =="
  let a := #[0.9, 0.1]
  let b := #[0.5, 0.5]
  let c := #[0.1, 0.9]
  IO.println s!"D(a ‖ c)             = {kl a c}"
  IO.println s!"D(a ‖ b) + D(b ‖ c)  = {kl a b + kl b c}"

  IO.println ""
  IO.println "== 4. disjoint support: KL can be infinite, W₁ cannot =="
  let d0 := #[1.0, 0.0]
  let d1 := #[0.0, 1.0]
  showDist "d0" d0
  showDist "d1" d1
  IO.println s!"D(d0 ‖ d1) = {kl d0 d1}"
  IO.println s!"W₁(d0, d1) = {wasserstein1 d0 d1}"

  IO.println ""
  IO.println "== 5. Wasserstein-1 on the line =="
  showDist "p" p
  showDist "q" q
  IO.println s!"W₁(p, q) = {wasserstein1 p q}"
  let p3 := #[0.1, 0.2, 0.7]
  let q3 := #[0.6, 0.3, 0.1]
  showDist "p3" p3
  showDist "q3" q3
  IO.println s!"W₁(p3, q3) = {wasserstein1 p3 q3}"
  IO.println s!"D(p3 ‖ q3) = {kl p3 q3}"
  IO.println s!"D(q3 ‖ p3) = {kl q3 p3}"

  IO.println ""
  IO.println "== 6. Gaussians: KL sees information, W₂ sees geometry =="
  IO.println s!"D(N(0,1) ‖ N(1,1))   = {klGaussian 0.0 1.0 1.0 1.0}"
  IO.println s!"W₂(N(0,1), N(1,1))   = {w2Gaussian 0.0 1.0 1.0 1.0}"
  IO.println s!"D(N(0,1) ‖ N(0,2))   = {klGaussian 0.0 1.0 0.0 2.0}"
  IO.println s!"D(N(0,2) ‖ N(0,1))   = {klGaussian 0.0 2.0 0.0 1.0}"
  IO.println s!"W₂(N(0,1), N(0,2))   = {w2Gaussian 0.0 1.0 0.0 2.0}"
  IO.println s!"D(N(0,1) ‖ N(0,0.1)) = {klGaussian 0.0 1.0 0.0 0.1}"
  IO.println s!"D(N(0,0.1) ‖ N(0,1)) = {klGaussian 0.0 0.1 0.0 1.0}"
  IO.println s!"W₂(N(0,1), N(0,0.1)) = {w2Gaussian 0.0 1.0 0.0 0.1}"

end Divergence

def main : IO Unit := Divergence.main

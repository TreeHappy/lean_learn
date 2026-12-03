import Brane.BayesDensity

/-!
The concrete model, its Bayes-density pieces, and the sampled posterior live in
[`Brane.BayesDensity`](BayesDensity.lean). This module is the executable sampler
described in `docs/metropolis-tutorial.md`; run it with `lake exe metropolis`.
-/

def main : IO Unit := do
  let solver := metropolis 0.3
  let init := #[0.0]
  let gen := StdGen.mk 12345 67890
  let (samples, nAcc, nTot, _) := runChainDetailed solver model init 2000 5000 gen
  let (sum, n) := samples.foldl (fun (s, c) θ => (s + θ[0]!, c + 1)) (0.0, 0)
  let mean := if n == 0 then 0.0 else sum / Float.ofNat n
  -- posterior std
  let sq := samples.foldl (fun acc θ => acc + (θ[0]! - mean) * (θ[0]! - mean)) 0.0
  let std := Float.sqrt (sq / Float.ofNat (n - 1))
  IO.println s!"true μ = 3.0"
  IO.println s!"posterior mean = {mean}"
  IO.println s!"posterior std  = {std}"
  IO.println s!"acceptance rate = {Float.ofNat nAcc / Float.ofNat nTot}"
  IO.println s!"num samples = {n}"

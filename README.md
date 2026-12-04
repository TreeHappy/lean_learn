# brane

A Lean 4 workspace with the code and its research notebook kept in separate packages.

**Play the browser sandbox:** [treehappy.github.io/lean_learn](https://treehappy.github.io/lean_learn/)

* `lean/` is the code package. It depends on Mathlib `v4.34.0`.
* `notes/` is a [Verso](https://verso.lean-lang.org) Manual that documents the setup, the language, the editor, and the project.
* Notes quote real declarations from `lean/` through Verso anchors, so prose and code cannot drift apart.

Both packages use Lean `v4.34.0` (the figure generator's [Vizagrams](https://github.com/arademaker/vizagrams) dependency pins this release; see `docs/figures.md`).

## Topic: Bayesian workflow, Metropolis, and information theory

The MCMC track is organized around the
[Bayesian Workflow](https://avehtari.github.io/Bayesian-Workflow/): model,
prior predictive check, posterior computation, computational diagnosis,
posterior predictive check, comparison, and iteration. The chapters live in
`docs/`; the runnable code lives in `lean/Brane/`:

* [`docs/bayesian-workflow.md`](docs/bayesian-workflow.md) — the iterative loop,
  read directly against the existing model, solver, chain, and proof code.
* [`docs/metropolis-index.md`](docs/metropolis-index.md) — the learning plan;
  [`docs/metropolis.md`](docs/metropolis.md) — short project overview.
* [`docs/metropolis-tutorial.md`](docs/metropolis-tutorial.md) — model, one
  Metropolis step, log-space coin flip, chain anatomy, and the proved `Z`
  cancellation.
* [`docs/metropolis-samplers.md`](docs/metropolis-samplers.md) — the sampler zoo
  as a response to computation diagnostics.
* [`docs/langevin-dynamics.md`](docs/langevin-dynamics.md) — implemented MALA
  and HMC against the same `Solver` interface.
* [`docs/entropy-and-kl.md`](docs/entropy-and-kl.md) and
  [`docs/wasserstein.md`](docs/wasserstein.md) — the information and transport
  lenses for comparing fitted distributions.
* [`lean/Brane/MetropolisSolver.lean`](lean/Brane/MetropolisSolver.lean),
  [`lean/Brane/BayesDensity.lean`](lean/Brane/BayesDensity.lean),
  [`lean/Brane/MetropolisMain.lean`](lean/Brane/MetropolisMain.lean),
  [`lean/Brane/MetropolisProofs.lean`](lean/Brane/MetropolisProofs.lean),
  [`lean/Brane/MetropolisDivergence.lean`](lean/Brane/MetropolisDivergence.lean),
  [`lean/Brane/Langevin.lean`](lean/Brane/Langevin.lean) — the interface,
  Bayes equation in code, sampler executable, proofs, numerical lab, and
  gradient solvers.

```console
cd lean
lake build
lake exe bayes-density                       # p(μ|x) = exp(logU)/Z, in code
lake exe metropolis                          # the seeded sampler
lake exe divergence                          # entropy / KL / Wasserstein lab
lake env lean Brane/MetropolisProofs.lean    # the Z-cancellation proofs
```

## Topic: Calculus of variations and constrained optimization

A second learning track covers finite-dimensional Lagrange multipliers and the
Euler–Lagrange equation:

* [`docs/calculus-of-variations.md`](docs/calculus-of-variations.md) — from
  Fermat's theorem to constrained extrema, the first variation, and worked
  Lagrangians (straight lines, harmonic oscillator, geodesics).
* [`lean/Brane/VariationalCalculus.lean`](lean/Brane/VariationalCalculus.lean)
  — `Brane.VarCalc.lagrange_multiplier_plane` (a coordinate version of
  Mathlib's multiplier theorem) and `Brane.VarCalc.discreteEulerLagrange`
  (stationarity of a sampled action under variation of one interior vertex).

```console
cd lean
lake env lean Brane/VariationalCalculus.lean   # check the new module alone
```

## Topic: Hamiltonian mechanics and symplectic integrators

The geometry-of-motion track connects the variational chapter to the numerics
chapter:

* [`docs/hamiltonian-mechanics.md`](docs/hamiltonian-mechanics.md) — from the
  Legendre transform to the symplectic form, Poisson brackets, symplectic
  Euler, and Störmer–Verlet.
* [`lean/Brane/Hamiltonian.lean`](lean/Brane/Hamiltonian.lean) —
  `Brane.Ham.omega`, `hamiltonianField`, `poisson`, linear symplectic maps
  (`det = 1`), and exact determinant/modified-energy theorems for the harmonic
  oscillator.

```console
cd lean
lake env lean Brane/Hamiltonian.lean
```

## Topic: Langevin dynamics, MALA, and HMC

The stochastic-sampler track reuses the Metropolis `Solver` interface:

* [`docs/langevin-dynamics.md`](docs/langevin-dynamics.md) — SDEs and
  Euler–Maruyama, the Langevin equation, OU stationarity, MALA's Hastings
  correction, and HMC's leapfrog proposal.
* [`lean/Brane/Langevin.lean`](lean/Brane/Langevin.lean) —
  `Brane.Langevin.emStep`, `ouStep`, `ouVariance_fixed`, `mala`, and `hmc`.

The two tracks meet in HMC: its leapfrog step is the array version of
`Brane.Ham.stormerVerlet`.

```console
cd lean
lake env lean Brane/Langevin.lean
```

## Topic: Tabletop Bayes

A toy project that turns the randomizers used at a table — d20s, damage dice,
dice pools, cards, a Jenga tower, push-your-luck — into full Bayesian-workflow
chapters:

* [`docs/tabletop-bayes/project-canvas.md`](docs/tabletop-bayes/project-canvas.md)
  — the project frame, three arcs, the first duel-log slice, and the success
  criteria.
* [`docs/tabletop-bayes/randomizer-systems.md`](docs/tabletop-bayes/randomizer-systems.md)
  — the deep scan of randomizer families, resolution grammars, and worked
  event calculations.
* [`docs/figures/make_tabletop_figs.mjs`](docs/figures/make_tabletop_figs.mjs)
  — the dependency-free Node generator for the `tt-*.svg` plots.

```console
make tabletop-figures
```

The dice modules are executable too:

```console
cd lean
lake exe tabletop-dice
```

It prints the worked d20, 2d6, dice-pool, and duel calculations, a seeded
combat log, and checks the exact probabilities against their closed forms.

## Topic: MCTS, AlphaGo, and Bayesian planning

A third connection between the game code and the Bayesian track:

* [`docs/mcts-and-bayes.md`](docs/mcts-and-bayes.md) — plain UCT, the
  tabletop chance-node connection, three ways to combine MCTS with a
  posterior, and exactly which pieces AlphaGo and AlphaZero added (policy
  priors, value networks, self-play).
* [`lean/Brane/MCTS.lean`](lean/Brane/MCTS.lean) — executable UCT for
  deterministic Nim, known-d6 push-your-luck, and Bayes-adaptive
  push-your-luck with a Beta posterior over the bust rate.
* [`lean/Brane/MCTSMain.lean`](lean/Brane/MCTSMain.lean) — the demo
  executable.

```console
cd lean
lake exe mcts-demo
```

The demo prints the chosen action, visit count, and estimated value for each
example. In the Bayes-adaptive game the chance probabilities are posterior
predictive: after more safe rolls the estimated bust probability falls and the
search becomes willing to roll again.

## Requirements

* [elan](https://github.com/leanprover/elan), which provides `lean` and `lake`
* Neovim with [AstroNvim](https://astronvim.com) (optional, for the editor workflow)
* `make` (optional)
* [Node.js](https://nodejs.org/) (optional, for `make tabletop-figures`)

`~/.elan/bin` is added to `PATH` in `~/.bashrc`, and Neovim prepends it to `vim.env.PATH` in `init.lua`.
Without that entry the Lean language server cannot start, because Neovim does not read shell startup files.

## Build

```console
make lean     # check the Lean sources
make notes    # render the manual to notes/_out/html-multi
make serve    # preview the manual at http://localhost:8000
```

The same commands without `make`:

```console
cd lean  && lake build
cd notes && lake exe notes
cd notes && lake exe verso-serve _out/html-multi
```

## Layout

```text
.
├── lean/
│   ├── Brane.lean            library root
│   ├── Brane/Basic.lean      definitions quoted in the notes
│   ├── Brane/Exercises.lean  the first exercises
│   ├── Brane/Playground.lean scratch space
│   ├── Brane/Metropolis*.lean MCMC sampler, executable, lab, and proofs
│   ├── Brane/VariationalCalculus.lean Lagrange multipliers + Euler–Lagrange
│   ├── Brane/Hamiltonian.lean   symplectic form, Poisson bracket, Verlet
│   ├── Brane/Langevin.lean      Euler–Maruyama, OU, MALA, HMC
│   └── lakefile.toml
├── docs/
│   ├── bayesian-workflow.md  the iterative loop, read through the code
│   ├── metropolis*.md        workflow-framed MCMC tutorial, survey, index
│   ├── entropy-and-kl.md     entropy and KL divergence
│   ├── wasserstein.md        optimal transport and Wasserstein distance
│   ├── calculus-of-variations.md  Lagrange multipliers + Euler–Lagrange
│   ├── hamiltonian-mechanics.md   symplectic integrators and modified energy
│   ├── langevin-dynamics.md       SDEs, MALA, and HMC
│   ├── tabletop-bayes/            tabletop randomizers as Bayesian models
│   └── figures/              diagrams, including Metropolis and Tabletop figures
├── notes/
│   ├── Notes.lean            manual root: metadata and chapter list
│   ├── Notes/*.lean          one module per chapter
│   ├── Main.lean             the `notes` executable
│   ├── interactive/          browser demos (plain HTML/JS)
│   └── lakefile.toml
├── Makefile
└── README.md
```

## Adding a note

1. Create `notes/Notes/MyTopic.lean`:

   ```lean
   import VersoManual

   open Verso.Genre Manual

   #doc (Manual) "My Topic" =>
   %%%
   tag := "my-topic"
   %%%

   Text goes here.
   ```

2. Import it in `notes/Notes.lean` and include it:

   ```lean
   import Notes.MyTopic
   ...
   {include 0 Notes.MyTopic}
   ```

3. Reference it from anywhere with `{ref "my-topic"}[My Topic]`.

The `tag` is the stable identifier. Keep it when renaming the file.

## Quoting code

Mark a region in `lean/` with anchors:

```lean
-- ANCHOR: double
def double (n : Nat) : Nat := n + n
-- ANCHOR_END: double
```

Then in a note:

````text
set_option verso.exampleProject "../lean"
set_option verso.exampleModule "Brane.Basic"

```anchor double
def double (n : Nat) : Nat := n + n
```
````

The block content must match the source; Verso reports a diff if it does not, which is what keeps the notes honest.

## Interactive viewer

`notes/interactive/surface.html` is a 3D first-person visualization of
`lean/Brane/DifferentialGeometry.lean` — open it directly in a browser (it
loads Three.js from a CDN; no build step).

Each arrow on the surface is the JS transliteration of a definition in
`Brane.DiffGeom`: the tangents (`tangentX`, `tangentY`), the cross-product
normal (`normal_eq`), the horizontal gradient (`gradient_eq`), and the
second-derivative vectors (`tangentXX/XY/YX/YY`). Press `L` for a panel
quoting the Lean lemmas the on-screen objects correspond to.

Controls: `↑`/`↓` walk forward/backward along the surface, `←`/`→` turn in
place, `T`/`N`/`G`/`S` toggle tangents/normal/gradient/second derivatives,
`W` wireframe, `O` orbit camera, `1..n` switch surface. New surfaces are one
entry in the `SURFACES` registry at the top of the file.

`web/index.html` is the GitHub Pages game: a colourful terrain with a rolling
marble. It has two modes, geodesic pinball and a physics-driven walk mode;
switch with `1`/`2`. The geometry, forces and rolling constraint used by both
modes are derived in [`docs/game-math.md`](docs/game-math.md).

The numerical core (Euler/RK4 stepping, the two acceleration fields and the
rolling kinematics) is mirrored in executable Lean in
[`lean/Brane/GamePhysics.lean`](lean/Brane/GamePhysics.lean). A gentle,
numerics-first introduction is [`docs/ode-numerics.md`](docs/ode-numerics.md).

## Editor

The Lean integration is a custom `~/.config/nvim/lua/plugins/lean.lua` because `lean.nvim` has no `setup()` and reads `vim.g.lean_config` instead.
The AstroCommunity Lean pack has been removed, since its `opts` were silently ignored.

In a Lean buffer:

* `,i` toggles the infoview
* `K` shows Lean hover information
* `,r` restarts the Lean server for the current file
* `:LeanGoal` shows the main goal
* `:LeanLineDiagnostics` shows diagnostics for the current line

See `notes/Notes/LeanNvim.lean` for the full list and the PATH diagnosis.

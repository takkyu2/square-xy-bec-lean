# Ground-State Bose–Einstein Condensation and Optical Drude Weight at All Densities in the Square-Lattice Hard-Core Bose Gas

[![Palomar Registry](https://data.palomar-registry.org/badges/PALOMAR-2026-12-19-000307.svg)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000307)

For one hard-core orbital per site of $\mathbb Z^2$, the Hamiltonian is

$$
H = -t \sum_{\langle x,y\rangle} (b_x^\dagger b_y + b_y^\dagger b_x) - \mu \sum_x n_x, \qquad t > 0, \quad -4t < \mu < 4t.
$$

There is no density interaction. The results cover **every density strictly between
zero and one**. The zero-temperature pressure is continuously differentiable
on $\mathbb R$ and its derivative is a strictly increasing bijection from
the open band onto $(0,1)$. All translation-invariant energy-density
minimizers agree on number-preserving local observables.

Let $\rho=\langle n_0\rangle$, $r=\min(\rho,1-\rho)$ and
$G=\langle b_0^\dagger b_{e_x}\rangle=\langle b_0^\dagger b_{e_y}\rangle$.
In every such minimizer the following bounds hold with the same constants.

$$
\rho_0 = \lim_{|x|\to\infty}\langle b_0^\dagger b_x\rangle > \frac{r}{5000} > 0, \qquad 2tr \ge 2tG \ge D_x(0) = D_y(0) \ge \frac{2t\rho_0^2}{G} > \frac{2tr}{5000^2}.
$$

The extreme minimizers are parametrized by
$\langle b_0\rangle=\sqrt{\rho_0}\,e^{i\theta}$.
For either axis $\alpha$, the normalized optical Drude weight $D_\alpha(0)/(2tr)$
tends to one as $\mu\downarrow-4t$ or $\mu\uparrow4t$.

[Challenge.lean](Challenge.lean) defines the model and states twelve
theorems using Mathlib alone. [Solution.lean](Solution.lean) proves them.
The [English proof guide](docs/Guide.tex) follows the Lean formalization in order,
and the [verification record](docs/Verification.md) gives exact commands and observed
verification results.

[Preprint (hexagon:2612.04243v1)](https://hexagonmath.org/2612.04243v1) · [Palomar (PALOMAR-2026-12-19-000307)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000307&version=1) · [Zenodo (10.5281/zenodo.25408318)](https://doi.org/10.5281/zenodo.25408318) · [Challenge.lean](Challenge.lean) · [Verification](docs/Verification.md) · [Observed output](docs/verified.txt)

## Reading the specification

A box of index $L$ has side $L + 3$. Each undirected bond appears once.
`Ground` uses the full complex unit sphere. `Bulk` keeps all local word
limits of periodic ground vectors. `Local` tests every finite restriction
against the closed convex hull of full vector states. The words span
all local observables. `Minimizes` compares energies over all translation
invariant states. The pressure sign is minus the energy density.

The one-body kernel takes complex values. The theorem `bec_bulk` identifies
its limit outside every finite set with the infimum of the quadratic
moments over nonempty finite windows. `Optical` takes the thermodynamic
limit of the uniform Peierls current response at fixed positive imaginary
frequency, then takes the frequency down to zero. The axis labels `false` and `true`
denote $x$ and $y$. In the conductivity convention used here, a
zero-frequency atom would have mass $\pi D$. The theorem concerns the
imaginary-frequency limit. The construction of a real-frequency measure,
a static twist modulus and transport at positive temperature are outside
its scope.

For a nonempty finite set $F$ put $B_F=|F|^{-1}\sum_{x\in F} b_x$.
Each bulk window $\langle B_F^\dagger B_F\rangle$ is at least $\rho_0$.
For **fixed** $F$, the strict lower bound by the box's own $r/5000$
holds eventually for every periodic ground vector as the side increases.
The threshold may depend on $F,t,\mu$. The theorem imposes no parity
restriction on the boxes in this limit.

| Public theorem | Claim |
| --- | --- |
| [`nonvacuity`](Challenge.lean#L202) | Existence of finite ground vectors and local bulk limits |
| [`thermodynamic`](Challenge.lean#L206) | Pressure convergence, existence and value of the variational minimum |
| [`periodic`](Challenge.lean#L212) | Every local limit of periodic ground vectors minimizes the energy density |
| [`interior`](Challenge.lean#L216) | Positive particle and hole densities for every finite ground vector and every bulk minimizer |
| [`neutral`](Challenge.lean#L222) | Agreement on all number-preserving words and uniform convergence over periodic ground vectors |
| [`cooling`](Challenge.lean#L230) | Joint cooling and volume convergence to the unique symmetric minimizer and convergence of the ground trace |
| [`equation_of_state`](Challenge.lean#L238) | Globally C¹ pressure and a strictly increasing bijection from the open band to (0,1) |
| [`phases`](Challenge.lean#L245) | Bijection of extreme minimizers with the phase circle and the U(1) action on every word |
| [`bec_window`](Challenge.lean#L254) | Strict lower bound for every fixed finite window in sufficiently large boxes |
| [`bec_bulk`](Challenge.lean#L261) | Direction-independent ODLRO, its strict lower bound and domination by every nonempty window |
| [`optical_drude`](Challenge.lean#L268) | Unique equal optical weights and lower and upper bounds in both directions |
| [`saturation`](Challenge.lean#L278) | Particle and hole limits and unit normalized optical Drude weight at both ends |

## How the proof works

The two-copy change of basis preserves the diagonal field. It supplies
a finite configuration comparison for neutral agreement, a longitudinal
correlation estimate and two current inequalities. In the condensate
argument, odd tori avoid unwanted zeros of the momentum weight.
Even tori support the commuting trial gates. Both families have the
same variational pressure. The proof uses no spatial reflection positivity
at nonzero chemical potential.

The quantitative argument splits at minority density $5/16$. The middle
interval uses two polynomial identities. The dilute estimate uses three
intervals with four vertices at each end. All quadrature bounds and
polynomial certificates are proved in Lean by exact arithmetic, with zero
external data archives, solver certificates, or runtime dependencies.

### Where to find each step

* [BoxDensity](XY/Moments.lean#L314) uses a product vector to separate the
  ground energy from both saturated configurations at every side length.
* [Thermal](XY/Gibbs.lean#L238) proves a uniform energy excess bound of
  1/β per site and identifies the fixed-box cooling limit as the normalized
  bottom spectral projection, including degeneracies.
* [Cooling](XY/Gibbs.lean#L355) proves existence of a symmetric minimizer and
  shows every joint accumulation point is such a minimizer. [Neutral](XY/Agreement.lean#L17)
  supplies the agreement needed for full convergence.
* [Ceiling](XY/Pressure.lean#L19) bounds the sum of the one-body kernel on
  any N sites by N²ρ(1−ρ)+Nρ. [Flat](XY/Pressure.lean#L114) and [Holes](XY/Pressure.lean#L210)
  identify the only possible densities at the two saturation fields.
* [Equation](XY/Pressure.lean#L334) proves the pressure derivative and convergence
  of all minimizing densities wherever the density is unique, including both
  saturation fields. [Densities](XY/Pressure.lean#L463) derives the full equation
  of state from density uniqueness and separation at different fields.
* [Units](XY/LocalAlgebra.lean#L383) and [Ensembles](XY/LocalAlgebra.lean#L145) establish the
  full matrix-unit representation and the finite density matrix description.
  [Extreme](XY/Clustering.lean#L460) constructs extreme minimizing states.
  [Cluster](XY/Clustering.lean#L401) proves mean clustering of arbitrary words for an
  extreme translation invariant state by positive local conditioning.
* [Window](XY/Clustering.lean#L533) proves the identity between the condensate and
  the squared one-point amplitude for every extreme minimizer.
  [PhaseCircle](XY/Symmetry.lean#L194) proves the circle classification from
  neutral agreement and positivity of the condensate.
* [NoPlateau](XY/Symmetry.lean#L452) uses a uniform on-site rotation and its
  rigorous first variation to separate different fields in the ordered phase.
  [BoxLimit](XY/Symmetry.lean#L522) transfers strict bulk bounds to all box ground
  vectors for each fixed finite window.
* [Neutral](XY/Agreement.lean#L17) proves agreement on every number-preserving
  word. [Align](XY/Fold.lean#L217) selects an extreme joining, and
  [Torus](XY/Exchange.lean#L593) and [Seams](XY/Exchange.lean#L696) control its periodic
  approximants. [Tax](XY/Comparison.lean#L319) and [Walk](XY/Comparison.lean#L635) bound the
  effect of exchanging local configurations. [Connectivity](XY/Paths.lean#L715)
  proves the finite path lemma. [Shrink](XY/SectorSigns.lean#L308) removes its
  mobility condition by clustering. [Signal](XY/SectorSigns.lean#L595) uses the
  variance of the interlayer current to eliminate the odd sector.
* [ODLRO](XY/Condensation.lean#L532) proves pointwise decay of the nonzero momentum
  component. [Bubble](XY/Fourier.lean#L469), [Second](XY/Moments.lean#L512) and
  [DualLimit](XY/Duality.lean#L296) derive a continuum bound on the remainder.
* [Trial](XY/TrialEstimate.lean#L179) implements the commuting gates. [ReduceDisk](XY/Integral.lean#L305)
  proves the angular integral estimate. [Nodes](XY/Quadrature.lean#L635) checks
  rational bounds for the radial trapezoid sums by integer arithmetic.
* [Middle](XY/MiddleDensity.lean#L229) uses two polynomial identities on the unit
  square. [Low](XY/LowDensity.lean#L627) rescales by the density and interpolates over
  three intervals. [Minimizes.bec](XY/Quantitative.lean#L26) completes the proof
  by the particle-hole transformation.
* [Response](XY/Variation.lean#L595) proves the two-copy current estimate.
  [Intensity](XY/Kubo.lean#L105) identifies the spectral representation.
  [Factorial](XY/CurrentBounds.lean#L489) bounds all odd current moments using
  nested commutators. [Rigidity](XY/SpectralLines.lean#L189) and
  [LinesBound](XY/SpectralLines.lean#L385) determine the response from these moments.
  [Selection](XY/OpticalResponse.lean#L170) removes the auxiliary field.
  [Drude](XY/OpticalResponse.lean#L397) proves the optical inequalities.
* [PairTrial](XY/DiluteEnergy.lean#L331) and [Capacity](XY/DiluteEnergy.lean#L545) prove
  the small hopping deficit by means of a normalized pair product and
  dyadic ramps on the torus. [Depletion](XY/Saturation.lean#L18) and
  [Dilute](XY/Saturation.lean#L104) control the nonzero modes. [Saturation](XY/Saturation.lean#L198)
  proves the two limits of the optical fraction.

## Verification

Use a clean checkout of this directory with Lean and Mathlib v4.36.0.
The pinned manifest selects Mathlib commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From this directory run

```sh
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
export MKL_NUM_THREADS=1 PYTHONHASHSEED=0
nice -n 10 lake exe cache get
./scripts/verify.sh --lean
```

The local mode runs one pass. It starts from a fresh build directory,
schedules up to `VERIFY_JOBS` workers (default 2) with a single Lean thread
each, and processes the output in manifest order. It audits the source,
builds every module once, checks all twelve [axiom reports](Axioms.lean),
and elaborates fresh copies of the definitions and theorems under
`Restated`. The two local interfaces use separate environments built
from shared Mathlib input. The script compares them using the Lake
comparison functions. This mode needs no bubblewrap.

Each solution theorem depends on exactly `propext`, `Classical.choice`
and `Quot.sound`. There are twelve deliberate `by sorry` slots in
the independent Challenge. The solution does not import that module.
All proofs in `Solution.lean` and `XY/` are complete.

For the full check on Linux with user namespaces and bubblewrap, run
`./scripts/verify.sh` after the cache step. It finishes with
`lake comparator --paranoid` on [all twelve targets](comparator.json).
On Docker Desktop, [scripts/docker.sh](scripts/docker.sh) creates an
isolated Linux environment and invokes the same full check.
See the [reproduction guide](docs/Verification.md) for prerequisites,
container permissions, exact commands and observed resource use.

## Provenance, licensing, and Palomar preflight

This standalone Lean 4.36.0 repository accompanies the HexagonMath preprint
[`hexagon:2612.04243v1`](https://hexagonmath.org/2612.04243v1), is
registered in the Palomar Registry as
[`PALOMAR-2026-12-19-000307`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000307&version=1),
and is archived on Zenodo at
[`10.5281/zenodo.25408318`](https://doi.org/10.5281/zenodo.25408318). It is
authored and maintained by Kou Misaki
(Sakana AI, ORCID `0009-0002-7439-7066`) and released under the
[Apache License 2.0](LICENSE). The formal proofs, verification scripts, and
technical guide were developed with OpenAI Codex on Lean 4.36.0 and Mathlib
v4.36.0, adapting compactness helper patterns, public statement layout, and local
Lake interface comparison scripts from
[`takkyu2/honeycomb-neel-lean`](https://github.com/takkyu2/honeycomb-neel-lean).

Metadata follows the
[formalization.yaml v0.4 schema](https://github.com/mathlib-initiative/formalization.yaml/blob/main/schema/v0.4.schema.json)
(written in the JSON subset of YAML so both YAML parsers and `scripts/check.py`
read it directly). Once the repository is public, the manual GitHub Actions
workflow [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml)
invokes `PalomarRegistry/PalomarSubmission` on `palomar-standard-v1` to run a
full mechanical preflight prior to registry submission.

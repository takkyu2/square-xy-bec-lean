module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NoncommRing

/-!
# Hard-core bosons on the square lattice

We set the lattice spacing and Planck's constant to one. The box indexed by
L has side L + 3, so no bond is a loop or occurs twice. The occupation basis
has one bit per site. In a word, true means creation and false annihilation.
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY

/-- A site of the infinite square lattice, in lattice units. -/
abbrev Cell := ℤ × ℤ
/-- A periodic coordinate in a box of side L + 3. -/
abbrev Coord (L : ℕ) := ZMod (L + 3)
/-- The two-dimensional square torus, without a parity restriction on its side. -/
abbrev Site (L : ℕ) := Coord L × Coord L
/-- An occupation configuration with `true` for a particle and `false` for a hole. -/
abbrev Config (X : Type) := X → Bool
/-- Complex amplitudes in the hard-core occupation basis. -/
abbrev Wave (X : Type) := Config X → ℂ
/-- A matrix in that basis, with the final configuration as row index. -/
abbrev Op (X : Type) := Matrix (Config X) (Config X) ℂ
/-- A product of site-labelled creation and annihilation operators, in written order. -/
abbrev Word (X : Type) := List (X × Bool)
/-- A table of complex word moments. Physical consistency is imposed by `Local`. -/
abbrev State := Word Cell → ℂ

/-- Fix the same enumeration of bit strings for abstract and concrete site types. -/
instance (priority := high) configFintype (X : Type) [Fintype X] : Fintype (Config X) :=
  Pi.instFintype

/-- The positive x or y lattice step, selected by `false` or `true` respectively. -/
def step (a : Bool) : Cell := if a then (0, 1) else (1, 0)

/-- Reduction of the two lattice coordinates modulo the side of the torus. -/
def project (L : ℕ) (x : Cell) : Site L := (x.1, x.2)

/-- Change the site labels without reordering the operator factors. -/
def relabel {X Y : Type} (f : X → Y) (w : Word X) : Word Y :=
  w.map fun z => (f z.1, z.2)

/-- The on-site matrix |c⟩⟨1−c| tensored with the identity elsewhere. -/
def ladder {X : Type} (x : X) (c : Bool) : Op X :=
  Matrix.of fun σ τ => if σ x = c ∧ τ = Function.update σ x (!c) then 1 else 0

/-- Matrix of the ordered product. The empty word is the identity. -/
def wordOp {X : Type} [Fintype X] (w : Word X) : Op X :=
  (w.map fun z => ladder z.1 z.2).prod

/-- Squared Hilbert space norm, including every particle-number sector. -/
def mass {X : Type} [Fintype X] (ψ : Wave X) : ℝ := ∑ σ, ‖ψ σ‖ ^ 2

/-- The quadratic form ⟨ψ, Aψ⟩, with no normalization factor. -/
def ev {X : Type} [Fintype X] (ψ : Wave X) (A : Op X) : ℂ :=
  ∑ σ, conj (ψ σ) * A.mulVec ψ σ

/-- Moments of all words in a finite vector, a state when its mass is one. -/
def pureMoments {X : Type} [Fintype X] (ψ : Wave X) (w : Word X) : ℂ :=
  ev ψ (wordOp w)

/-- The matrix b†ₓ bᵧ. At coincident sites this is the number operator. -/
def hop {X : Type} [Fintype X] (x y : X) : Op X := ladder x true * ladder y false

/-- The directed term b†ₓ bₓ₊ₑ on a positive coordinate bond. -/
def bond (L : ℕ) (x : Site L) (a : Bool) : Op (Site L) :=
  hop x (x + project L (step a))

/-- Grand-canonical hopping Hamiltonian with each undirected edge counted once and K = 0. -/
def hamiltonian (t μ : ℝ) (L : ℕ) : Op (Site L) :=
  ∑ x, ((- (t : ℂ)) • (∑ a, (bond L x a + (bond L x a)ᴴ)) - (μ : ℂ) • hop x x)

/-- Real expectation of the finite Hamiltonian, homogeneous of degree two in the vector. -/
def energy (t μ : ℝ) (L : ℕ) (ψ : Wave (Site L)) : ℝ :=
  (ev ψ (hamiltonian t μ L)).re

/-- A normalized vector minimizing the energy on the full complex unit sphere. -/
def Ground (t μ : ℝ) (L : ℕ) (ψ : Wave (Site L)) : Prop :=
  mass ψ = 1 ∧ ∀ φ, mass φ = 1 → energy t μ L ψ ≤ energy t μ L φ

/-- Number of lattice sites in a periodic box. -/
def volume (L : ℕ) : ℝ := Fintype.card (Site L)

/-- Negative minimum energy per site, with the chemical potential included. -/
def boxPressure (t μ : ℝ) (L : ℕ) : ℝ :=
  sSup {p | ∃ ψ, mass ψ = 1 ∧ p = -energy t μ L ψ / volume L}

/-- Read infinite-lattice words in the box by periodic projection of each site. -/
def inBox (L : ℕ) (ψ : Wave (Site L)) (w : Word Cell) : ℂ :=
  pureMoments ψ (relabel (project L) w)

/-- A pointwise limit on all local words along growing boxes and arbitrary ground vectors. -/
def Bulk (t μ : ℝ) (ω : State) : Prop :=
  ∃ (L : ℕ → ℕ) (ψ : ∀ n, Wave (Site (L n))), Tendsto L atTop atTop ∧
    (∀ n, Ground t μ (L n) (ψ n)) ∧ Tendsto (fun n => inBox (L n) (ψ n)) atTop (𝓝 ω)

/-- Normalized trace against exp(−βH) on the full periodic Hilbert space. -/
def gibbs (t μ β : ℝ) (L : ℕ) (w : Word Cell) : ℂ :=
  let R := NormedSpace.exp ((-(β : ℂ)) • hamiltonian t μ L)
  (R * wordOp (relabel (project L) w)).trace / R.trace

/-- On every finite set, the entire table of word moments belongs to the
closed convex hull of normalized vector states, i.e. it is a density matrix
state on that full matrix algebra. The same table is used on overlaps. -/
def Local (ω : State) : Prop :=
  ∀ (X : Type) [Fintype X] (f : X ↪ Cell),
    (fun w => ω (relabel f w)) ∈ closedConvexHull ℝ
      {m | ∃ ψ : Wave X, mass ψ = 1 ∧ m = pureMoments ψ}

/-- A locally consistent state invariant under every simultaneous lattice translation. -/
def TI (ω : State) : Prop :=
  Local ω ∧ ∀ x : Cell, ∀ w, ω (relabel (x + ·) w) = ω w

/-- Expected number of particles at the origin. -/
def rho (ω : State) : ℝ := (ω [(0,true), (0,false)]).re

/-- The smaller of the particle density and the hole density. -/
def minority (ω : State) : ℝ := min (rho ω) (1 - rho ω)

/-- Complex one-body density matrix ⟨b†ₓ bᵧ⟩, including its diagonal. -/
def corr (ω : State) (x y : Cell) : ℂ := ω [(x,true), (y,false)]

/-- Real part of the nearest-neighbor correlation along x. -/
def G (ω : State) : ℝ := (corr ω 0 (step false)).re

/-- Energy per site in a translation-invariant state, including both bond directions. -/
def densityEnergy (t μ : ℝ) (ω : State) : ℝ :=
  -2 * t * (∑ a, (corr ω 0 (step a)).re) - μ * rho ω

/-- A minimum of the energy density over all translation-invariant states. -/
def Minimizes (t μ : ℝ) (ω : State) : Prop :=
  TI ω ∧ ∀ η, TI η → densityEnergy t μ ω ≤ densityEnergy t μ η

/-- Supremum of minus the energy density over translation-invariant states. -/
def pressure (t μ : ℝ) : ℝ := sSup {p | ∃ ω, TI ω ∧ p = -densityEnergy t μ ω}

/-- Number of creation factors minus number of annihilation factors. -/
def charge (w : Word Cell) : ℤ := (w.map fun z => if z.2 then (1 : ℤ) else -1).sum

/-- Global U(1) invariance, expressed as the vanishing of every charged moment. -/
def Symmetric (ω : State) : Prop := ∀ w, charge w ≠ 0 → ω w = 0

/-- Midpoint criterion for an extreme point of the convex set of minimizers. -/
def Extremal (t μ : ℝ) (ω : State) : Prop :=
  Minimizes t μ ω ∧ ∀ η ξ, Minimizes t μ η → Minimizes t μ ξ →
    (∀ w, ω w = (η w + ξ w) / 2) → η = ξ

/-- The complex order parameter ⟨b₀⟩. -/
def amplitude (ω : State) : ℂ := ω [(0,false)]

/-- Moment ⟨B†B⟩ for B the average of the annihilation operators in a nonempty window. -/
def window (ω : State) (F : Finset Cell) : ℝ :=
  (∑ x ∈ F, ∑ y ∈ F, (corr ω x y).re) / (F.card : ℝ) ^ 2

/-- Infimum of nonempty window moments. `bec_bulk` identifies it with the spatial limit. -/
def condensate (ω : State) : ℝ :=
  sInf {q | ∃ F : Finset Cell, F.Nonempty ∧ q = window ω F}

/-- Total current in the chosen direction from a uniform Peierls phase, in units ℏ = 1. -/
def current (t : ℝ) (L : ℕ) (a : Bool) : Op (Site L) :=
  (Complex.I * (t : ℂ)) • (∑ x, (bond L x a - (bond L x a)ᴴ))

/-- Contact term minus the zero-temperature imaginary-frequency
paramagnetic response of the uniform Peierls current, per lattice site. -/
def kubo (t μ : ℝ) (a : Bool) (ν : ℝ) (L : ℕ) (ψ : Wave (Site L)) : ℝ :=
  let H := hamiltonian t μ L - (energy t μ L ψ : ℂ) • (1 : Op (Site L))
  let R := H * (H ^ 2 + ((ν : ℂ) ^ 2) • (1 : Op (Site L)))⁻¹
  let J := current t L a
  (2 * t * (ev ψ (∑ x, bond L x a)).re - 2 * (ev (J.mulVec ψ) R).re) / volume L

/-- Volume first, at each strictly positive imaginary frequency. -/
def Optical (t μ : ℝ) (a : Bool) (D : ℝ) : Prop :=
  ∃ k : ℝ → ℝ, (∀ ν, 0 < ν → ∀ ε, 0 < ε →
    ∀ᶠ L in atTop, ∀ ψ, Ground t μ L ψ → |kubo t μ a ν L ψ - k ν| < ε) ∧
    Tendsto k (𝓝[>] 0) (𝓝 D)

/-- Infimum of all optical limits. `optical_drude` proves existence and uniqueness in the band. -/
def drude (t μ : ℝ) (a : Bool) : ℝ := sInf {D | Optical t μ a D}

/-- Derivative of the pressure in the chemical potential at fixed hopping. -/
def filling (t μ : ℝ) : ℝ := deriv (pressure t) μ

/-- Optical weight divided by twice the hopping times the minority density. -/
def fraction (t : ℝ) (a : Bool) (μ : ℝ) : ℝ :=
  drude t μ a / (2 * t * min (filling t μ) (1 - filling t μ))

/-- Open chemical-potential interval between the two saturation fields. -/
def band (t : ℝ) := Set.Ioo (-4 * t) (4 * t)

end XY

module

public import Mathlib
public import XY.Saturation

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY

theorem nonvacuity (t μ : ℝ) :
    (∀ L, ∃ ψ, Ground t μ L ψ) ∧ (∃ ω, Bulk t μ ω) :=
  ⟨exists_ground t μ, exists_bulk t μ⟩

theorem thermodynamic (t μ : ℝ) :
    Tendsto (boxPressure t μ) atTop (𝓝 (pressure t μ)) ∧
    (∃ ω, Minimizes t μ ω) ∧
    (∀ ω, Minimizes t μ ω → densityEnergy t μ ω = -pressure t μ) :=
  ⟨box_pressure_limit t μ, ti_exists t μ, fun _ h => h.pressure⟩

theorem periodic (t μ : ℝ) (ht : 0 < t) (ω : State) (h : Bulk t μ ω) :
    Minimizes t μ ω :=
  bulk_minimizes ht h

theorem interior (t μ : ℝ) (ht : 0 < t) (hμ : μ ∈ band t) :
    (∀ L ψ, Ground t μ L ψ →
      0 < rho (inBox L ψ) ∧ rho (inBox L ψ) < 1 ∧ 0 < minority (inBox L ψ)) ∧
    ∀ ω, Minimizes t μ ω → 0 < rho ω ∧ rho ω < 1 ∧ 0 < minority ω :=
  ⟨fun _ _ hg => Ground.density_interior hg ht hμ, fun _ h => interior_density ht hμ h⟩

theorem neutral (t μ : ℝ) (ht : 0 < t) (hμ : μ ∈ band t)
    (ω : State) (h : Minimizes t μ ω) :
    ∀ w, charge w = 0 →
      (∀ η, Minimizes t μ η → ω w = η w) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop, ∀ ψ, Ground t μ L ψ → dist (inBox L ψ w) (ω w) < ε :=
  fun w hw => ⟨fun η k => neutral_agreement ht hμ ω η h k w hw,
    box_neutral ht (neutral_agreement ht hμ) h w hw⟩

theorem cooling (t μ : ℝ) (ht : 0 < t) (hμ : μ ∈ band t) :
    ∃ ω : State, Minimizes t μ ω ∧ Symmetric ω ∧
      (∀ η, Minimizes t μ η → Symmetric η → η = ω) ∧
      Tendsto (fun p : ℝ × ℕ => gibbs t μ p.1 p.2) atTop (𝓝 ω) ∧
      ∃ g : ℕ → State, (∀ L, Tendsto (fun β => gibbs t μ β L) atTop (𝓝 (g L))) ∧
        Tendsto g atTop (𝓝 ω) := by
  let ha := neutral_agreement ht hμ
  obtain ⟨ω,h,hs,hg⟩ := ha.cool
  exact ⟨ω,h,hs,fun _ k ks => ha.unique k h ks hs,hg⟩

theorem equation_of_state (t : ℝ) (ht : 0 < t) :
    ContDiff ℝ 1 (pressure t) ∧
    (∀ μ ω, Minimizes t μ ω → HasDerivAt (pressure t) (rho ω) μ) ∧
    Continuous (filling t) ∧ StrictMonoOn (filling t) (band t) ∧
    Set.BijOn (filling t) (band t) (Set.Ioo 0 1) :=
  let h := unique_density ht
  ⟨h.smooth, fun _ _ hw => h.deriv_at hw, h.continuous,
    h.strict (separate_band ht), h.bij ht (separate_band ht)⟩

theorem phases (t μ : ℝ) (ht : 0 < t) (hμ : μ ∈ band t)
    (ω : State) (h : Minimizes t μ ω) :
    Set.BijOn amplitude {η | Extremal t μ η}
      (Metric.sphere 0 (Real.sqrt (condensate ω))) ∧
    ∀ η, Extremal t μ η → ∀ z : ℂ, ‖z‖ = 1 →
      Extremal t μ (fun w => z ^ (-charge w) * η w) ∧
      amplitude (fun w => z ^ (-charge w) * η w) = z * amplitude η := by
  refine ⟨(neutral_agreement ht hμ).circle h (h.ordered ht hμ), ?_⟩
  intro η k z hz
  have he : (fun w => z ^ (-charge w) * η w) = phase z η := by
    funext w
    rw [phase,rotate,phase_constant hz]
    rfl
  rw [he]
  exact ⟨k.phase hz,phase_amplitude z η⟩

theorem bec_window (t μ : ℝ) (ht : 0 < t) (hμ : μ ∈ band t)
    (F : Finset Cell) (hF : F.Nonempty) :
    ∀ᶠ L in atTop, ∀ ψ, Ground t μ L ψ →
      0 < minority (inBox L ψ) / 5000 ∧
      minority (inBox L ψ) / 5000 < window (inBox L ψ) F :=
  finite_window_bound ht hμ (fun _ h => h.bec ht hμ) F hF

theorem bec_bulk (t μ : ℝ) (ht : 0 < t) (hμ : μ ∈ band t)
    (ω : State) (h : Minimizes t μ ω) :
    Tendsto (corr ω 0) cofinite (𝓝 (condensate ω : ℂ)) ∧
    0 < minority ω / 5000 ∧ minority ω / 5000 < condensate ω ∧
    ∀ F : Finset Cell, F.Nonempty → condensate ω ≤ window ω F :=
  ⟨h.long_range ht hμ, div_pos (interior_density ht hμ h).2.2 (by norm_num), h.bec ht hμ,
    fun _ hF => condensate_le h.1 hF⟩

theorem optical_drude (t μ : ℝ) (ht : 0 < t) (hμ : μ ∈ band t)
    (ω : State) (h : Minimizes t μ ω) :
    (∀ a, corr ω 0 (step a) = (G ω : ℂ)) ∧
    drude t μ false = drude t μ true ∧ 0 < G ω ∧ G ω ≤ minority ω ∧
    ∀ a, (∀ D, Optical t μ a D ↔ D = drude t μ a) ∧
      0 < 2 * t * minority ω / 5000 ^ 2 ∧
      2 * t * minority ω / 5000 ^ 2 < 2 * t * condensate ω ^ 2 / G ω ∧
      2 * t * condensate ω ^ 2 / G ω ≤ drude t μ a ∧ drude t μ a ≤ 2 * t * G ω :=
  ⟨fun a => (h.real ht hμ _).symm.trans (congrArg Complex.ofReal (h.isotropic ht hμ a)),
    h.drude ht hμ⟩

theorem saturation (t : ℝ) (ht : 0 < t) :
    Tendsto (filling t) (𝓝[>] (-4 * t)) (𝓝 0) ∧
    Tendsto (filling t) (𝓝[<] (4 * t)) (𝓝 1) ∧
    ∀ a, Tendsto (fraction t a) (𝓝[>] (-4 * t)) (𝓝 1) ∧
      Tendsto (fraction t a) (𝓝[<] (4 * t)) (𝓝 1) :=
  ⟨((unique_density ht).edges ht).1, ((unique_density ht).edges ht).2, saturation_limits ht⟩

end XY

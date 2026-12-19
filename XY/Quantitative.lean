module

public import XY.LowDensity
public import XY.MiddleDensity

/-!
# The common strict bound for particles and holes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY

variable {t μ : ℝ} {ω : State}

theorem Minimizes.negative_bec (h : Minimizes t μ ω) (ht : 0 < t)
    (hμ : μ ∈ band t) (hm : μ ≤ 0) : rho ω / 5000 < condensate ω := by
  rcases le_total (rho ω) (5/16) with hl|hh
  · exact h.low ht hμ hm hl
  exact h.middle ht hμ hm hh

theorem Minimizes.bec (h : Minimizes t μ ω) (ht : 0 < t) (hμ : μ ∈ band t) :
    minority ω / 5000 < condensate ω := by
  rcases le_total μ 0 with hm|hm
  · exact lt_of_le_of_lt (div_le_div_of_nonneg_right (min_le_left ..) (by norm_num))
      (h.negative_bec ht hμ hm)
  have he := h.holes.negative_bec ht (neg_mem_band hμ) (neg_nonpos.mpr hm)
  rw [rho_holes h.1.1,h.hole_condensate ht hμ] at he
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (min_le_right ..) (by norm_num)) he

theorem Minimizes.ordered (h : Minimizes t μ ω) (ht : 0 < t) (hμ : μ ∈ band t) :
    0 < condensate ω :=
  lt_trans (div_pos (interior_density ht hμ h).2.2 (by norm_num)) (h.bec ht hμ)

theorem separate_band (ht : 0 < t) : Separate t :=
  separate_order (fun _ hμ => neutral_agreement ht hμ) (fun _ hμ _ h => h.ordered ht hμ)

end XY

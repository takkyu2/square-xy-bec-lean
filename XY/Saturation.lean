module

public import XY.DiluteEnergy
public import XY.OpticalResponse

/-!
# Control of depletion and both limits of the superfluid fraction
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY

section Depletion

variable {L : ℕ} {t μ : ℝ} {ψ : Wave (Site L)} {m : ℤ}

/-- The two sine zeros near the zone boundary cause no problem here:
the kinetic energy localizes the low-cost modes around the origin. -/
theorem weight_kinetic (p : Site L) : weightP p ≤ 4*(1-gamma p) := by
  have he (a : Bool) : sinP p a ^ 2 ≤ 2*(1-cosP p a) := by
    have hh := congrArg (fun r : ℝ => r^2) (norm_tone p (project L (step a)))
    rw [Complex.sq_norm,Complex.normSq_apply] at hh
    unfold sinP cosP
    linarith only [hh,sq_nonneg (1-(tone p (project L (step a))).re)]
  unfold weightP gamma
  linarith only [he false,he true]

theorem Ground.soft_mode (hg : Ground t μ L ψ) (ht : 0 < t) (hμ : μ ∈ band t)
    (hr : rho (inBox L ψ) ≤ 1/2) (p : Site L) :
    uP t μ ψ p + vP t μ ψ p ≤
      4 * (1 - longitudinal (inBox L ψ) (step false) + (1 - gamma p)) := by
  have hu : -4 ≤ μ/t := (le_div_iff₀ ht).mpr hμ.1.le
  have ha := mul_le_mul_of_nonneg_right hu (by linarith : 0 ≤ 1 - 2*rho (inBox L ψ))
  have hz := mul_nonneg (sub_nonneg.mpr (abs_le.mp (hg.abs_z ht)).2)
    (sub_nonneg.mpr (abs_le.mp (abs_gamma p)).2)
  rw [hg.first_identity ht,bandMoment]
  linarith only [ha,hz,hg.G_le_box ht]

theorem Ground.depletion_mode (hg : Ground t μ L ψ) (ht : 0 < t) (hμ : μ ∈ band t)
    (hn : HasCount m ψ) (hr : rho (inBox L ψ) ≤ 1/2) (ho : Odd (L+3))
    {s R : ℝ} (hs : 0 < s) (hR : 0 < R) (p : Site L) :
    background ψ p ≤ R * singularPart (2*s) p +
      (4*(1-longitudinal (inBox L ψ) (step false)+s^2)/R^2) * bubble t μ ψ p +
      (occP ψ p - gamma p * occP ψ p)/s^2 := by
  have hz := sub_nonneg.mpr (abs_le.mp (hg.abs_z ht)).2
  have h₁ := mul_nonneg hR.le (singularPart_nonneg (2*s) p)
  have h₂ := mul_nonneg (by positivity :
    0 ≤ 4*(1-longitudinal (inBox L ψ) (step false)+s^2)/R^2) (hg.bubble_nonneg ht.le p)
  have h₃ := div_nonneg (sub_nonneg.mpr
    (mul_le_of_le_one_left (occ_nonneg ψ p) (abs_le.mp (abs_gamma p)).2)) (sq_nonneg s)
  rw [background]
  split
  · exact add_nonneg (add_nonneg h₁ h₂) h₃
  rename_i hp
  rcases _root_.le_total (1-gamma p) (s^2) with hl | hl
  · apply le_add_of_le_of_nonneg _ h₃
    rcases _root_.le_total R (Real.sqrt (weightP p) * occP ψ p) with hh | hh
    · apply le_add_of_nonneg_of_le h₁
      rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hR),mul_comm (4*_)]
      have hv : occP ψ p ≤ vacP ψ p := by
        rw [UniformWave.vac_eq (hg.invariant ht) hg.1]; linarith
      have he := pow_le_pow_left₀ hR.le hh 2
      rw [mul_pow,Real.sq_sqrt (weightP_nonneg _)] at he
      refine le_trans ?_ ((hg.cubic_bound ht hn p hv).trans
        (mul_le_mul_of_nonneg_left ((hg.soft_mode ht hμ hr p).trans
          (by linarith only [hl])) (hg.bubble_nonneg ht.le p)))
      linarith only [mul_le_mul_of_nonneg_left he (occ_nonneg ψ p),
        mul_le_mul_of_nonneg_left hv (mul_nonneg (weightP_nonneg p) (sq_nonneg (occP ψ p)))]
    apply le_add_of_le_of_nonneg _ h₂
    have hw : Real.sqrt (weightP p) ≤ 2*s :=
      (Real.sqrt_le_iff.mpr ⟨by positivity,by linarith only [weight_kinetic p,hl]⟩)
    rw [singularPart,ite_eq_left ⟨hp,hw⟩,← div_eq_mul_inv,
      le_div_iff₀ (Real.sqrt_pos.mpr (weightP_pos ho hp)),mul_comm]
    exact hh
  apply le_add_of_nonneg_of_le (add_nonneg h₁ h₂)
  rw [le_div_iff₀ (sq_pos_of_pos hs)]
  linarith only [mul_le_mul_of_nonneg_left hl (occ_nonneg ψ p)]

theorem Ground.depletion_sum (hg : Ground t μ L ψ) (ht : 0 < t) (hμ : μ ∈ band t)
    (hn : HasCount m ψ) (hr : rho (inBox L ψ) ≤ 1/2) (ho : Odd (L+3))
    {s R : ℝ} (hs : 0 < s) (hR : 0 < R) :
    rho (inBox L ψ) - peakMass ψ ≤ 256*R*s +
      2*(1-longitudinal (inBox L ψ) (step false)+s^2)*G (inBox L ψ)/R^2 +
      (rho (inBox L ψ) - G (inBox L ψ))/s^2 := by
  have hi : UniformWave ψ := hg.invariant ht
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun p _ => hg.depletion_mode ht hμ hn hr ho hs hR p)
  rw [background_sum hi, Finset.sum_add_distrib, Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.mul_sum,← Finset.sum_div,Finset.sum_sub_distrib,hi.occ_sum,hg.gamma_sum ht] at hh
  have hz := sub_nonneg.mpr (abs_le.mp (hg.abs_z ht)).2
  have ha := mul_le_mul_of_nonneg_left (singularPart_sum ho (show 0 ≤ 2*s by positivity)) hR.le
  have hb := mul_le_mul_of_nonneg_left (hg.bubble_sum ht hn)
    (by positivity : 0 ≤ 4*(1-longitudinal (inBox L ψ) (step false)+s^2)/R^2)
  apply le_of_mul_le_mul_left _ (volume_pos L)
  refine hh.trans ((add_le_add (add_le_add ha hb) le_rfl).trans (le_of_eq ?_))
  ring

end Depletion

section Dilute

open Real Set

variable {t μ : ℝ} {ω : State}

theorem Minimizes.depletion (h : Minimizes t μ ω) (ht : 0 < t) (hμ : μ ∈ band t)
    (hm : μ ≤ 0) {s R : ℝ} (hs : 0 < s) (hR : 0 < R) :
    rho ω - condensate ω ≤ 256*R*s +
      2*(4*rho ω+s^2)*rho ω/R^2 + (rho ω-G ω)/s^2 := by
  obtain ⟨b⟩ := boxes_exist ht hm
  have hr := b.rho_limit ht hμ h
  have hg := b.G_limit ht hμ h
  have hz := b.z_limit ht hμ h
  have hc := b.atom_limit ht hμ h
  have ha := (((tendsto_const_nhds (x:=(1:ℝ))).sub hz).add_const (s^2)).const_mul 2
  have hf := (((ha.mul hg).div_const (R^2)).const_add (256*R*s)).add ((hr.sub hg).div_const (s^2))
  have he := le_of_tendsto_of_tendsto (hr.sub hc) hf (Eventually.of_forall fun n => by
    obtain ⟨m,hn⟩ := b.fixed n
    exact (b.ground n).depletion_sum ht hμ hn (b.low n) (b.odd n) hs hR)
  have hG := h.G_pos ht hμ
  have hle : G ω ≤ rho ω := (G_le_minority h.1).trans (min_le_left _ _)
  have hρ := (interior_density ht hμ h).1
  have hL : (1 - 2 * rho ω)^2 - 4 * G ω ^ 2 ≤ longitudinal ω (step false) :=
    h.longitudinal_bound ht hμ (by decide)
  have hb : 1 - longitudinal ω (step false) ≤ 4*rho ω := by
    linarith only [hL,pow_le_pow_left₀ hG.le hle 2]
  refine he.trans (add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right ?_
    (sq_nonneg R))) le_rfl)
  exact mul_le_mul (by linarith only [hb]) hle hG.le (by positivity)

theorem dilute_coefficients {ε : ℝ} (he : 0 < ε) :
    ∃ K δ η : ℝ, 0 < K ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < η ∧
      256*K*δ + 10/K^2 + η/δ^2 ≤ ε := by
  let K := 1 + 30/ε
  let δ := min 1 (ε/(768*K))
  have hk : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  have hK : 0 < K := zero_lt_one.trans_le hk
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨K,δ,ε*δ^2/3,hK,hd,min_le_left _ _,by positivity,?_⟩
  have ha : δ ≤ ε/(768*K) := min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at ha
  have hb : 10/K^2 ≤ ε/3 := by
    rw [div_le_iff₀ (sq_pos_of_pos hK)]
    have hm : K ≤ K^2 := by nlinarith
    have hh : 30/ε ≤ K := le_add_of_nonneg_left zero_le_one
    linarith only [(div_le_iff₀ he).mp hh,mul_le_mul_of_nonneg_left hm he.le]
  have hc : ε*δ^2/3/δ^2 = ε/3 := by field_simp
  linarith only [ha,hb,hc]

theorem dilute_estimate {r g c K δ η : ℝ} (hr : 0 < r) (hk : 0 < K) (hd : 0 < δ)
    (hd' : δ ≤ 1) (hg : r - g ≤ η*r^2)
    (h : r - c ≤ 256*(K*√r)*(δ*√r) +
      2*(4*r+(δ*√r)^2)*r/(K*√r)^2 + (r-g)/(δ*√r)^2) :
    r - c ≤ (256*K*δ + 10/K^2 + η/δ^2)*r := by
  rw [mul_pow,mul_pow,sq_sqrt hr.le,show 256*(K*√r)*(δ*√r) = 256*K*δ*r by
    linear_combination 256*K*δ * sq_sqrt hr.le] at h
  have hb : 2*(4*r+δ^2*r)*r/(K^2*r) ≤ 10/K^2*r := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
    have ha : δ^2 ≤ 1 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ K^2*r^2)]
  have hc : (r-g)/(δ^2*r) ≤ η/δ^2*r := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hg (sq_nonneg δ)]
  linarith only [h,hb,hc]

theorem dilute_condensate {ε : ℝ} (he : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ {t μ : ℝ} {ω : State}, Minimizes t μ ω → 0 < t → μ ∈ band t →
      minority ω ≤ b → minority ω - condensate ω ≤ ε * minority ω := by
  obtain ⟨K,δ,η,hK,hd,hd',hη,hc⟩ := dilute_coefficients he
  obtain ⟨b,hb,hg⟩ := small_excess hη
  have hh {t μ : ℝ} {ω : State} (h : Minimizes t μ ω) (ht : 0 < t) (hμ : μ ∈ band t)
      (hm : μ ≤ 0) (hr : rho ω ≤ b) :
      rho ω - condensate ω ≤ ε * rho ω := by
    have hρ := (interior_density ht hμ h).1
    have hp := h.depletion ht hμ hm (mul_pos hd (sqrt_pos.mpr hρ)) (mul_pos hK (sqrt_pos.mpr hρ))
    exact (dilute_estimate hρ hK hd hd' (hg h ht hμ hr) hp).trans
      (mul_le_mul_of_nonneg_right hc hρ.le)
  refine ⟨b,hb,?_⟩
  intro t μ ω h ht hμ hr
  rcases _root_.le_total μ 0 with hm | hm
  · have hq : minority ω = rho ω := min_eq_left (by linarith only [h.half_le ht hm])
    rw [hq] at hr ⊢
    exact hh h ht hμ hm hr
  have hq : minority ω = rho (holes ω) := by
    have hl := h.holes.half_le ht (neg_nonpos.mpr hm)
    rw [rho_holes h.1.1] at hl ⊢
    exact min_eq_right (by linarith only [hl])
  rw [hq] at hr ⊢
  rw [← h.hole_condensate ht hμ]
  exact hh h.holes ht (neg_mem_band hμ) (neg_nonpos.mpr hm) hr

end Dilute

section Saturation

open Real Set

variable {t μ : ℝ} {ω : State}

theorem Minimizes.fraction_estimate (h : Minimizes t μ ω) (ht : 0 < t) (hμ : μ ∈ band t)
    (a : Bool) {ε : ℝ} (he : 0 < ε)
    (hc : minority ω - condensate ω ≤ ε/3 * minority ω) :
    dist (fraction t a μ) 1 < ε := by
  have hr := (interior_density ht hμ h).2.2
  have hg := h.G_pos ht hμ
  have hle := G_le_minority h.1
  have hh := h.drude_bounds ht hμ a
  have hd : 0 ≤ XY.drude t μ a := (by positivity : 0 ≤ 2*t*condensate ω^2/G ω).trans hh.1
  have hx := ((div_le_iff₀ hg).mp hh.1).trans (mul_le_mul_of_nonneg_left hle hd)
  have hy := hh.2.trans (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2*t))
  have hz : (1-ε)*minority ω^2 < condensate ω^2 := by
    linarith only [sq_nonneg (minority ω - condensate ω),
      mul_le_mul_of_nonneg_left hc hr.le,mul_pos he (sq_pos_of_pos hr)]
  have hf : filling t μ = rho ω := (unique_density ht).deriv_at h |>.deriv
  rw [Real.dist_eq,fraction,hf,← minority,abs_of_nonpos
    (sub_nonpos.mpr ((div_le_one (by positivity)).mpr hy))]
  have hlo : 1 - ε < XY.drude t μ a / (2*t*minority ω) := by
    rw [lt_div_iff₀ (by positivity)]
    apply lt_of_mul_lt_mul_right _ hr.le
    linarith only [mul_lt_mul_of_pos_left hz (by positivity : 0 < 2*t),hx]
  linarith only [hlo]

theorem fraction_tends {l : Filter ℝ} (ht : 0 < t) (a : Bool)
    (hμ : ∀ᶠ μ in l, μ ∈ band t)
    (hr : Tendsto (fun μ => min (filling t μ) (1-filling t μ)) l (𝓝 0)) :
    Tendsto (fraction t a) l (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨b,hb,hc⟩ := dilute_condensate (by positivity : 0 < ε/3)
  filter_upwards [hμ,hr.eventually (gt_mem_nhds hb)] with μ hμ' hsmall
  have hs : min (filling t μ) (1 - filling t μ) < b := hsmall
  rw [(unique_density ht).filling_eq] at hs
  exact (chosen_min t μ).fraction_estimate ht hμ' a he
    (hc (chosen_min t μ) ht hμ' hs.le)

theorem saturation_limits (ht : 0 < t) (a : Bool) :
    Tendsto (fraction t a) (𝓝[>] (-4 * t)) (𝓝 1) ∧
    Tendsto (fraction t a) (𝓝[<] (4 * t)) (𝓝 1) := by
  obtain ⟨hl,hr⟩ := (unique_density ht).edges ht
  have hm : -4*t < 4*t := by linarith
  constructor
  · apply fraction_tends ht a (Ioo_mem_nhdsGT hm)
    simpa using hl.min (hl.const_sub 1)
  apply fraction_tends ht a (Ioo_mem_nhdsLT hm)
  simpa using hr.min (hr.const_sub 1)

end Saturation

end XY

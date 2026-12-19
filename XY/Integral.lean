module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import XY.Duality

/-!
# Reduction of the two-dimensional integral to a radial bound
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY

section Disk

open Real Set

open MeasureTheory

def radiusLift (R : ℝ) (F : ℝ → ℝ → ℝ) (p : ℝ × ℝ) :=
  p.1 * planeLift R F (polarCoord.symm p)

theorem polar_radius (s θ : ℝ) : (s*cos θ)^2 + (s*sin θ)^2 = s^2 := by
  rw [mul_pow,mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one]

variable {s₀ R : ℝ} {F : ℝ → ℝ → ℝ}

theorem OnDisk.radial_cont (h : OnDisk R F) (hr : R < 1) :
    Continuous (radiusLift R F) :=
  continuous_fst.mul ((h.lift_cont hr).comp continuous_polarCoord_symm)

theorem OnDisk.polar (h : OnDisk (s₀^2) F) (h₀ : 0 < s₀) (hr : s₀^2 < 1) :
    sineMean F =
      (∫ s in (0:ℝ)..s₀, ∫ θ in (-π)..π, radiusLift (s₀^2) F (s,θ)) / π^2 := by
  rw [h.plane hr,← integral_comp_polarCoord_symm]
  change (∫ p in polarCoord.target, radiusLift (s₀^2) F p) / _ = _
  rw [polarCoord_target,← integrate_rect _ (h.radial_cont hr) h₀.le (neg_le_self pi_pos.le)]
  congr 1
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (measurableSet_Ioi.prod measurableSet_Ioo)
    (Set.prod_mono Ioo_subset_Ioi_self (Subset.refl _)) ?_
  rintro ⟨s,θ⟩ ⟨hp,hn⟩
  have hs : s₀ ≤ s := le_of_not_gt fun hlt => hn ⟨⟨hp.1,hlt⟩,hp.2⟩
  rw [radiusLift,h.lift_off _ (by rw [polarCoord_symm_apply]; exact
    (pow_le_pow_left₀ h₀.le hs 2).trans_eq (polar_radius s θ).symm),mul_zero]

theorem OnDisk.polar_bound (h : OnDisk (s₀^2) F) (h₀ : 0 < s₀) (hr : s₀^2 < 1)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 s₀))
    (he : ∀ s ∈ Icc (0:ℝ) s₀, (∫ θ in (-π)..π, radiusLift (s₀^2) F (s,θ)) ≤ 2*π*f s) :
    sineMean F ≤ (2/π) * ∫ s in (0:ℝ)..s₀, f s := by
  rw [h.polar h₀ hr,div_le_iff₀ (by positivity)]
  have hg : Continuous fun s => ∫ θ in (-π)..π, radiusLift (s₀^2) F (s,θ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f:=fun s θ => radiusLift (s₀^2) F (s,θ)) (h.radial_cont hr) _ _
  have hh := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) h₀.le (hg.intervalIntegrable ..)
    ((continuousOn_const.mul hf).intervalIntegrable_of_Icc h₀.le) he
  simp only [Pi.mul_apply,intervalIntegral.integral_const_mul] at hh
  apply hh.trans_eq
  field_simp

def swingAngle (θ : ℝ) := sin (2*θ)^2
def rootD (H τ : ℝ) := √(1-H+H*τ/2)
def rootJ (H τ : ℝ) := √(1-H+H^2*τ/4)
def rootP (H τ : ℝ) := rootD H τ * rootJ H τ

theorem swing_range (θ : ℝ) : swingAngle θ ∈ Icc (0:ℝ) 1 :=
  ⟨sq_nonneg _,by unfold swingAngle; nlinarith [sin_sq_add_cos_sq (2*θ),sq_nonneg (cos (2*θ))]⟩

theorem polar_weight (s θ : ℝ) :
    diskWeight (s*cos θ) (s*sin θ) = 4*s^2*(1-s^2+s^2*swingAngle θ/2) := by
  rw [diskWeight,swingAngle,sin_two_mul]
  linear_combination 4*s^2*(1-s^2*(cos θ^2+sin θ^2+1))*cos_sq_add_sin_sq θ

theorem polar_gap (s θ : ℝ) (hs : s^2 ≤ R) (hr : R < 1) :
    rootGap R (s*cos θ) * rootGap R (s*sin θ) = rootJ (s^2) (swingAngle θ) := by
  have h := polar_radius s θ
  have hl : (s*cos θ)^2 ≤ R := by nlinarith [sq_nonneg (s*sin θ)]
  have hu : (s*sin θ)^2 ≤ R := by nlinarith [sq_nonneg (s*cos θ)]
  rw [rootGap_on hl,rootGap_on hu,← sqrt_mul (by linarith : 0 ≤ 1-(s*cos θ)^2),
    rootJ,swingAngle,sin_two_mul]
  congr 1
  linear_combination -h

end Disk

section QuadRatio

open Real Set

/-- The square completed over nonnegative occupations. -/
def quadRatio (x p : ℝ) := (max 0 x)^2/p

theorem quadRatio_nonneg (x : ℝ) {p : ℝ} (hp : 0 < p) : 0 ≤ quadRatio x p :=
  div_nonneg (sq_nonneg _) hp.le

theorem quadRatio_test (x : ℝ) {p : ℝ} (hp : 0 < p) {y : ℝ} (hy : 0 ≤ y) :
    2*x*y-p*y^2 ≤ quadRatio x p := by
  apply le_trans (b:=2*max 0 x*y-p*y^2)
  · gcongr; exact le_max_right ..
  rw [quadRatio,le_div_iff₀ hp]
  linarith only [sq_nonneg (max 0 x-p*y)]

theorem quadRatio_max {x p B : ℝ} (hp : 0 < p)
    (h : ∀ y : ℝ, 0 ≤ y → 2*x*y-p*y^2 ≤ B) : quadRatio x p ≤ B := by
  rw [quadRatio]
  rcases le_total x 0 with hx|hx
  · simpa [max_eq_left hx] using h 0 le_rfl
  rw [max_eq_right hx]
  apply le_trans _ (h (x/p) (div_nonneg hx hp.le))
  field_simp
  exact le_of_eq (by ring)

theorem quadRatio_interp {x p a b u v r s : ℝ}
    (hp : 0 < p) (hr : 0 < r) (hs : 0 < s)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : x ≤ a*u+b*v) (he : a*r+b*s ≤ p) :
    quadRatio x p ≤ a*quadRatio u r + b*quadRatio v s := by
  apply quadRatio_max hp
  intro y hy
  linarith only [mul_le_mul_of_nonneg_right hx hy,
    mul_le_mul_of_nonneg_right he (sq_nonneg y),
    mul_le_mul_of_nonneg_left (quadRatio_test u hr hy) ha,
    mul_le_mul_of_nonneg_left (quadRatio_test v hs hy) hb]

theorem quadRatio_mono {x p y q : ℝ} (hm : x ≤ y) (hp : q ≤ p) (hq : 0 < q) :
    quadRatio x p ≤ quadRatio y q := by
  unfold quadRatio
  gcongr

theorem sqrt_interp {x y z a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : a*x+b*y ≤ z) :
    a*√x+b*√y ≤ √z := by
  apply Real.le_sqrt_of_sq_le
  apply le_trans _ hz
  have hn := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (√x-√y))
  have h := calc
    (a*√x+b*√y)^2 ≤ (a+b)*(a*(√x)^2+b*(√y)^2) := by linarith only [hn]
    _ = a*x+b*y := by rw [he,one_mul,sq_sqrt hx,sq_sqrt hy]
  exact h

theorem geo_interp {x y z X Y Z a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hz : a*x+b*y ≤ z) (hZ : a*X+b*Y ≤ Z) :
    a*(√x*√X)+b*(√y*√Y) ≤ √z*√Z := by
  have hn := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (√x*√Y-√y*√X))
  rw [← sqrt_mul (by linarith [show 0 ≤ a*x+b*y by positivity] : 0 ≤ z)]
  apply Real.le_sqrt_of_sq_le
  apply le_trans _ (mul_le_mul hz hZ (by positivity) ((by positivity : 0 ≤ a*x+b*y).trans hz))
  calc
    _ ≤ (a*(√x)^2+b*(√y)^2)*(a*(√X)^2+b*(√Y)^2) := by linarith only [hn]
    _ = _ := by rw [sq_sqrt hx,sq_sqrt hy,sq_sqrt hX,sq_sqrt hY]

end QuadRatio

section Angular

open Real Set

open intervalIntegral

theorem swing_abs_bound (θ : ℝ) :
    |cos (4*θ)| ≤ 2/3 + (7*cos (8*θ) - cos (16*θ))/18 := by
  have h : |cos (4*θ)| ≤ 1 := abs_cos_le_one _
  have h1 := mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (|cos (4*θ)|-1/2)))
    (show 0 ≤ |cos (4*θ)|+2 by positivity)
  have h2 : |cos (4*θ)| ≤ (-4*|cos (4*θ)|^4+11*|cos (4*θ)|^2+2)/9 := by
    linarith only [h1]
  rw [show (16:ℝ)*θ=2*(8*θ) by ring,cos_two_mul,show (8:ℝ)*θ=2*(4*θ) by ring,cos_two_mul]
  rw [show |cos (4*θ)|^4=(|cos (4*θ)|^2)^2 by ring,sq_abs] at h2
  linarith only [h2]

def threeMean (f : ℝ → ℝ) := (f 0 + f (1/2) + f 1)/3

def swingTop (f : ℝ → ℝ) (θ : ℝ) :=
  threeMean f + ((f 0-f 1)/2)*cos (4*θ) +
    ((f 0+f 1-2*f (1/2))/36)*(7*cos (8*θ)-cos (16*θ))

theorem swing_top {f : ℝ → ℝ} (hf : ConvexOn ℝ (Icc (0:ℝ) 1) f) (θ : ℝ) :
    f (swingAngle θ) ≤ swingTop f θ := by
  have h1 : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  have h2 : (1:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  have hm := hf.2 h0 h2 (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul,mul_zero,zero_add,mul_one] at hm
  have h := mul_le_mul_of_nonneg_right (swing_abs_bound θ)
    (show 0 ≤ f 0+f 1-2*f (1/2) by linarith)
  have he : 1-2*swingAngle θ = cos (4*θ) := by
    rw [swingAngle,show (4:ℝ)*θ=2*(2*θ) by ring,cos_two_mul_eq_one_sub]
  obtain ⟨ha,hb⟩ := swing_range θ
  unfold swingTop threeMean
  rcases le_total (swingAngle θ) (1/2) with hs|hs
  · have hh := hf.2 h0 h1 (show 0 ≤ 1-2*swingAngle θ by linarith)
      (show 0 ≤ 2*swingAngle θ by linarith) (by ring)
    rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_zero,zero_add,
      show 2*swingAngle θ*(1/2)=swingAngle θ by ring,he,
      show 2*swingAngle θ=1-cos (4*θ) by linarith] at hh
    rw [abs_of_nonneg (by linarith : 0 ≤ cos (4*θ))] at h
    linarith only [h,hh]
  have hh := hf.2 h2 h1 (show 0 ≤ 2*swingAngle θ-1 by linarith)
    (show 0 ≤ 2-2*swingAngle θ by linarith) (by ring)
  simp only [smul_eq_mul,mul_one,
    show 2*swingAngle θ-1+(2-2*swingAngle θ)*(1/2)=swingAngle θ by ring] at hh
  rw [show 2*swingAngle θ-1 = -cos (4*θ) by linarith,
    show 2-2*swingAngle θ=1+cos (4*θ) by linarith] at hh
  rw [abs_of_nonpos (by linarith : cos (4*θ) ≤ 0)] at h
  linarith only [h,hh]

theorem cos_average {n : ℕ} (hn : 0 < n) :
    (∫ θ in (-π)..π, cos (n*θ)) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left _ (by positivity : (n:ℝ) ≠ 0),
    integral_cos,mul_neg,sin_neg,sin_nat_mul_pi]
  simp

theorem swing_integral {f h : ℝ → ℝ} (hf : ConvexOn ℝ (Icc (0:ℝ) 1) f) (hc : Continuous h)
    (hh : ∀ θ, h θ ≤ f (swingAngle θ)) :
    (∫ θ in (-π)..π, h θ) ≤ 2*π*threeMean f := by
  have ht : Continuous (swingTop f) := by unfold swingTop; fun_prop
  apply le_trans (integral_mono_on (μ:=MeasureTheory.volume) (neg_le_self pi_pos.le)
    (hc.intervalIntegrable ..) (ht.intervalIntegrable ..)
    (fun θ _ => (hh θ).trans (swing_top hf θ)))
  have ha : (∫ θ in (-π)..π, cos (4*θ)) = 0 := by simpa using cos_average (n:=4) (by decide)
  have hb : (∫ θ in (-π)..π, cos (8*θ)) = 0 := by simpa using cos_average (n:=8) (by decide)
  have hd : (∫ θ in (-π)..π, cos (16*θ)) = 0 := by simpa using cos_average (n:=16) (by decide)
  unfold swingTop
  rw [integral_add,integral_add,integral_const,integral_const_mul,integral_const_mul,
    integral_sub,integral_const_mul,ha,hb,hd,smul_eq_mul]
  · exact le_of_eq (by ring)
  all_goals apply Continuous.intervalIntegrable; fun_prop

end Angular

section Shape

open Real Set

variable {H τ : ℝ}

theorem rootD_pos (hH : H ∈ Ico (0:ℝ) 1) (ht : 0 ≤ τ) : 0 < rootD H τ := by
  have h := hH.1
  exact sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sub_pos.mpr hH.2) (by positivity))

theorem rootJ_pos (hH : H < 1) (ht : 0 ≤ τ) : 0 < rootJ H τ :=
  sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sub_pos.mpr hH) (by positivity))

theorem rootP_pos (hH : H ∈ Ico (0:ℝ) 1) (ht : 0 ≤ τ) : 0 < rootP H τ :=
  mul_pos (rootD_pos hH ht) (rootJ_pos hH.2 ht)

theorem rootD_sq (hH : H ∈ Ico (0:ℝ) 1) (ht : 0 ≤ τ) :
    (rootD H τ)^2 = 1-H+H*τ/2 := sq_sqrt (sqrt_pos.mp (rootD_pos hH ht)).le

theorem rootJ_sq (hH : H < 1) (ht : 0 ≤ τ) :
    (rootJ H τ)^2 = 1-H+H^2*τ/4 := sq_sqrt (sqrt_pos.mp (rootJ_pos hH ht)).le

def shape (X Y H τ : ℝ) := quadRatio (X-Y*rootD H τ) (rootP H τ)

theorem shape_convex (X : ℝ) {Y : ℝ} (hy : 0 ≤ Y) (hH : H ∈ Ico (0:ℝ) 1) :
    ConvexOn ℝ (Icc (0:ℝ) 1) (shape X Y H) := by
  refine ⟨convex_Icc ..,?_⟩
  intro x hx y hy' a b ha hb he
  simp only [smul_eq_mul,shape]
  have hx0 := hx.1
  have hy0 := hy'.1
  have hd : a*(1-H+H*x/2)+b*(1-H+H*y/2) ≤ 1-H+H*(a*x+b*y)/2 := by
    exact le_of_eq (by linear_combination (1-H)*he)
  have hj : a*(1-H+H^2*x/4)+b*(1-H+H^2*y/4) ≤ 1-H+H^2*(a*x+b*y)/4 := by
    exact le_of_eq (by linear_combination (1-H)*he)
  have da := (sqrt_pos.mp (rootD_pos hH hx0)).le
  have db := (sqrt_pos.mp (rootD_pos hH hy0)).le
  have ha' := (sqrt_pos.mp (rootJ_pos hH.2 hx0)).le
  have hb' := (sqrt_pos.mp (rootJ_pos hH.2 hy0)).le
  refine quadRatio_interp (rootP_pos hH (by positivity)) (rootP_pos hH hx0)
    (rootP_pos hH hy0) ha hb ?_ (geo_interp ha hb da db ha' hb' hd hj)
  have hd' : a*rootD H x+b*rootD H y ≤ rootD H (a*x+b*y) := sqrt_interp ha hb he da db hd
  linarith only [congrArg (· * X) he,mul_le_mul_of_nonneg_left hd' hy]

namespace DualTest

def poly (T : DualTest) (z : Data) (H : ℝ) :=
  T.A (1-H) + T.b^2*(z.2.1-4*z.2.2*(1-H))

def radial (T : DualTest) (z : Data) (s : ℝ) :=
  threeMean (shape (T.poly z (s^2)) (4*T.b*z.1*s) (s^2))

theorem radial_cont (T : DualTest) (z : Data) {s₀ : ℝ} (hr : s₀^2 < 1) :
    ContinuousOn (T.radial z) (Icc 0 s₀) := by
  have he (τ : ℝ) (ht : 0 ≤ τ) :
      ContinuousOn (fun s => shape (T.poly z (s^2)) (4*T.b*z.1*s) (s^2) τ) (Icc 0 s₀) := by
    unfold shape quadRatio
    apply ContinuousOn.div
    · unfold rootD poly A; fun_prop
    · unfold rootP rootD rootJ; fun_prop
    exact fun s hs => (rootP_pos
      ⟨sq_nonneg s,lt_of_le_of_lt (pow_le_pow_left₀ hs.1 hs.2 2) hr⟩ ht).ne'
  exact (((he 0 le_rfl).add (he (1/2) (by norm_num))).add (he 1 zero_le_one)).div_const 3

end DualTest

end Shape

section ReduceDisk

open Real Set

namespace DualTest

variable {T : DualTest} {z : Data} {ε s₀ s : ℝ}

def kernel (T : DualTest) (R ε : ℝ) (z : Data) (x y : ℝ) :=
  T.soft R ε z (diskGamma x y) (diskWeight x y)

theorem onDisk (T : DualTest) (z : Data) {R : ℝ} (hR : T.radiusSq < R) (he : 0 < ε) :
    OnDisk R (T.kernel R ε z) := by
  constructor
  · have hh : Continuous fun p : ℝ × ℝ => (z,diskGamma p.1 p.2,diskWeight p.1 p.2) := by
      unfold diskGamma diskWeight; fun_prop
    exact (T.continuous_soft R he).comp hh
  · intro x y; simp [kernel,diskGamma,diskWeight]
  · intro x y; simp [kernel,diskGamma,diskWeight]
  intro x y h
  rw [kernel,soft,diskGamma,taper_zero hR (by linarith),zero_mul,zero_div]

theorem radius_le (T : DualTest) (z : Data) (he : 0 < ε)
    {R : ℝ} (hr : R < 1) (hs : 0 ≤ s) (hsr : s^2 ≤ R) (θ : ℝ) :
    radiusLift R (T.kernel R ε z) (s,θ) ≤
      shape (T.poly z (s^2)) (4*T.b*z.1*s) (s^2) (swingAngle θ) / (16*T.b) := by
  let τ := swingAngle θ
  have ht := (swing_range θ).1
  have hI : s^2 ∈ Ico (0:ℝ) 1 := ⟨sq_nonneg _,hsr.trans_lt hr⟩
  have hd : 0 < rootD (s^2) τ := rootD_pos hI ht
  have hj : 0 < rootJ (s^2) τ := rootJ_pos hI.2 ht
  have hD : √(diskWeight (s*cos θ) (s*sin θ)) = 2*s*rootD (s^2) τ := by
    rw [polar_weight,show (4:ℝ)*s^2*(1-s^2+s^2*swingAngle θ/2)=
        (2*s*rootD (s^2) τ)^2 by rw [mul_pow,rootD_sq hI ht]; ring,
      sqrt_sq (by positivity)]
  let B := T.poly z (s^2) - 4*T.b*z.1*s*rootD (s^2) τ
  have hb := T.price_pos
  have hg := rootGap_pos hr (s*sin θ)
  have hg' := rootGap_pos hr (s*cos θ)
  have hp : 0 < max ε (2*s*rootD (s^2) τ) := lt_of_lt_of_le he (le_max_left ..)
  have heq : T.charge z (1-s^2) (2*s*rootD (s^2) τ) = (max 0 B)^2 / (8*T.b) := by
    unfold B charge poly
    rw [show 2*T.b*z.1*(2*s*rootD (s^2) τ) = 4*T.b*z.1*s*rootD (s^2) τ by ring]
  simp only [radiusLift,planeLift,polarCoord_symm_apply,kernel,soft,diskGamma,
    polar_radius,hD,heq,shape,quadRatio,rootP]
  rw [div_div,div_div _ (rootD _ _ * rootJ _ _) _]
  change s * (_ / _) ≤ (max 0 B)^2 / (rootD (s^2) τ * rootJ (s^2) τ * (16*T.b))
  rw [mul_comm (rootGap R (s*sin θ)),polar_gap s θ hsr hr]
  have hn := mul_le_mul_of_nonneg_right (taper_range T.radiusSq R (1-(1-s^2))).2
    (sq_nonneg (max 0 B))
  have hm := mul_le_mul_of_nonneg_left
    (le_max_right ε (2*s*rootD (s^2) τ)) (sq_nonneg (max 0 B))
  unfold τ at *
  field_simp
  rw [mul_comm (2:ℝ) s] at hm
  linarith only [hm,mul_le_mul_of_nonneg_left hn (show 0 ≤ 2*s*rootD (s^2) (swingAngle θ) by positivity)]

theorem integral_bound (T : DualTest) (hz : 0 ≤ z.1) (he : 0 < ε)
    (h₀ : 0 < s₀) (hr : s₀^2 < 1) (hs : T.radiusSq < s₀^2) :
    T.integral (s₀^2) ε z ≤ (∫ s in (0:ℝ)..s₀, T.radial z s) / (8*T.b*π) := by
  have h := T.onDisk z hs he
  apply le_trans (h.polar_bound h₀ hr ((T.radial_cont z hr).div_const (16*T.b)) ?_)
  · simp only [intervalIntegral.integral_div]
    have hb := T.price_pos
    exact le_of_eq (by field_simp; ring)
  intro s hsn
  have hs' := pow_le_pow_left₀ hsn.1 hsn.2 2
  have hc : Continuous fun θ => radiusLift (s₀^2) (T.kernel (s₀^2) ε z) (s,θ) :=
    (h.radial_cont hr).comp (continuous_const.prodMk continuous_id)
  let f := shape (T.poly z (s^2)) (4*T.b*z.1*s) (s^2)
  have hb := T.price_pos
  have hp := hsn.1
  have hf : ConvexOn ℝ (Icc (0:ℝ) 1) f :=
    shape_convex _ (by positivity) ⟨sq_nonneg _,hs'.trans_lt hr⟩
  have hh := swing_integral hf (hc.mul continuous_const) (fun θ =>
    (le_div_iff₀ (show 0 < 16*T.b by positivity)).mp (T.radius_le z he hr hsn.1 hs' θ))
  simp only [Pi.mul_apply,intervalIntegral.integral_mul_const] at hh
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  exact hh

end DualTest
theorem Minimizes.radial_bound {t μ : ℝ} {ω : State} (h : Minimizes t μ ω) (ht : 0 < t)
    (hμ : μ ∈ band t) (hm : μ ≤ 0) {T : DualTest} (cut : T.Cut)
    {s₀ : ℝ} (h₀ : 0 < s₀) (hr : s₀^2 < 1) (hs : T.radiusSq < s₀^2) :
    T.score (rho ω) (G ω) (-μ/t) - T.A 1 * condensate ω ≤
      (∫ s in (0:ℝ)..s₀, T.radial (DualTest.bulk (rho ω) (G ω) (-μ/t)) s) / (8*T.b*π) := by
  apply h.dual_bound ht hμ hm cut hs
  intro ε he
  exact T.integral_bound (by show 0 ≤ 1-2*rho ω; linarith [h.half_le ht hm]) he h₀ hr hs

end ReduceDisk

end XY

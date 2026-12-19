module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import XY.Characters

/-!
# From the discrete torus to integrals in two sine coordinates
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY

section Riemann

open Real Set

def grid (n : ℕ) (f : ℝ → ℝ) := (∑ k ∈ Finset.range n, f (k/n)) / n

theorem grid_approx {n : ℕ} (hn : 0 < n) {f g : ℝ → ℝ} (hg : Continuous g) {ε : ℝ}
    (h : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      dist x y ≤ 1/(n:ℝ) → |f x - g y| ≤ ε) :
    |grid n f - ∫ x in (0:ℝ)..1, g x| ≤ ε := by
  let a (k : ℕ) := (k:ℝ)/n
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ha : Monotone a := fun i j hij =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) hn'.le
  have h0 : a 0 = 0 := by simp [a]
  have h1 : a n = 1 := div_self hn'.ne'
  have he (k) : a (k+1)-a k = 1/n := by simp [a,add_div]
  have hi (k : ℕ) (hk : k ∈ Finset.range n) :
      |f (a k)/n - ∫ x in a k..a (k+1), g x| ≤ ε/n := by
    have hak : 0 ≤ a k := h0 ▸ ha (Nat.zero_le k)
    have hbk := ha (Nat.le_succ k)
    have huk : a (k+1) ≤ 1 := (ha (Finset.mem_range.mp hk)).trans_eq h1
    have hc : ∀ x ∈ uIoc (a k) (a (k+1)), ‖f (a k) - g x‖ ≤ ε := by
      rw [uIoc_of_le hbk]
      intro x hx
      rw [Real.norm_eq_abs]
      apply h _ ⟨hak,hbk.trans huk⟩ x ⟨hak.trans hx.1.le,hx.2.trans huk⟩
      rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hx.1.le),← he]
      linarith [hx.2]
    have hr := intervalIntegral.norm_integral_le_of_norm_le_const hc
    rw [Real.norm_eq_abs,intervalIntegral.integral_sub intervalIntegrable_const
      (hg.intervalIntegrable ..),intervalIntegral.integral_const,smul_eq_mul,he,abs_of_pos
        (by positivity : (0:ℝ)<1/n)] at hr
    simpa only [div_eq_mul_inv,one_mul,mul_comm (n:ℝ)⁻¹] using hr
  have hu := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hi)
  rw [Finset.sum_sub_distrib,intervalIntegral.sum_integral_adjacent_intervals
    (a := a) (fun _ _ => hg.intervalIntegrable ..),h0,h1,← Finset.sum_div,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_div_cancel₀ _ hn'.ne'] at hu
  exact hu

def grid2 (n : ℕ) (F : ℝ → ℝ → ℝ) := grid n fun x => grid n (F x)
def squareMean (F : ℝ → ℝ → ℝ) := ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, F x y

theorem grid2_limit {P : Type} [PseudoMetricSpace P] (F : P → ℝ → ℝ → ℝ)
    (hf : Continuous (fun p : P × ℝ × ℝ => F p.1 p.2.1 p.2.2))
    {z : ℕ → P} {p : P} (hz : Tendsto z atTop (𝓝 p))
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun n => grid2 (N n) (F (z n))) atTop (𝓝 (squareMean (F p))) := by
  have hc : Continuous (Function.uncurry (F p)) :=
    hf.comp (continuous_const.prodMk continuous_id)
  have hcompact := hz.isCompact_insert_range.prod
    (isCompact_Icc (a:=(0:ℝ)) (b:=1) |>.prod (isCompact_Icc (a:=(0:ℝ)) (b:=1)))
  have hu := hcompact.uniformContinuousOn_of_continuous hf.continuousOn
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hh⟩ := Metric.uniformContinuousOn_iff.mp hu (ε/2) (by positivity)
  have he : Tendsto (fun n => 1/(N n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hN)
  filter_upwards [hz.eventually (Metric.ball_mem_nhds _ hδ),
    he.eventually (gt_mem_nhds hδ),hN.eventually (eventually_gt_atTop 0)] with n hp hn hpos
  rw [Real.dist_eq]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply grid_approx hpos (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    hc 0 1)
  intro x hx y hy hxy
  have hcy : Continuous (F p y) := hc.comp (continuous_const.prodMk continuous_id)
  apply grid_approx hpos hcy
  intro a ha b hb hab
  rw [← Real.dist_eq]
  exact (hh (z n,x,a) ⟨mem_insert_of_mem _ (mem_range_self n),hx,ha⟩ (p,y,b)
    ⟨mem_insert ..,hy,hb⟩ (by
      simp only [Prod.dist_eq,max_lt_iff]
      exact ⟨hp,hxy.trans_lt hn,hab.trans_lt hn⟩)).le

end Riemann

section SineMap

open Real Set

variable {L : ℕ}

def posGrid (z : Coord L) := (z.val:ℝ) / ((L+3:ℕ):ℝ)

theorem posGrid_sum (f : ℝ → ℝ) (L : ℕ) :
    ∑ z : Coord L, f (posGrid z) = ∑ k ∈ Finset.range (L+3), f (k/((L+3:ℕ):ℝ)) :=
  Fin.sum_univ_eq_sum_range (fun k => f (k/((L+3:ℕ):ℝ))) (L+3)

theorem grid2_sum (F : ℝ → ℝ → ℝ) (L : ℕ) :
    grid2 (L+3) F = (∑ p : Site L, F (posGrid p.1) (posGrid p.2)) / volume L := by
  have he (x : ℝ) : grid (L+3) (F x) =
      (∑ z : Coord L, F x (posGrid z))/((L+3:ℕ):ℝ) := by rw [grid,posGrid_sum]
  rw [grid2,grid,← posGrid_sum (fun x => grid (L+3) (F x)) L,Fintype.sum_prod_type]
  simp only [he,← Finset.sum_div,volume,Fintype.card_prod,ZMod.card,
    Nat.cast_mul]
  ring

def sinePoint (x : ℝ) := sin (π*x)
def diskGamma (x y : ℝ) := 1-(x^2+y^2)
def diskWeight (x y : ℝ) := 4*(x^2*(1-x^2)+y^2*(1-y^2))

theorem angle_posGrid (z : Coord L) : angle z = 2*(π * posGrid z) := by
  simp only [angle,posGrid,Nat.cast_add,Nat.cast_ofNat]
  ring

theorem cos_complement (x : ℝ) : cos x^2 = 1 - sin x^2 := by linarith [sin_sq_add_cos_sq x]

theorem gamma_posGrid (p : Site L) :
    gamma p = diskGamma (sinePoint (posGrid p.1)) (sinePoint (posGrid p.2)) := by
  simp only [gamma,cosP_eq,angle_posGrid,component,Bool.false_eq_true,ite_false,ite_true,
    Real.cos_two_mul',cos_complement,sinePoint,diskGamma]
  ring

theorem weight_posGrid (p : Site L) :
    weightP p = diskWeight (sinePoint (posGrid p.1)) (sinePoint (posGrid p.2)) := by
  simp only [weightP,sinP_eq,angle_posGrid,component,Bool.false_eq_true,ite_false,ite_true,
    Real.sin_two_mul,sinePoint,diskWeight,mul_pow,cos_complement]
  ring

def sineMean (F : ℝ → ℝ → ℝ) :=
  squareMean fun x y => F (sinePoint x) (sinePoint y)

theorem sine_limit {P : Type} [PseudoMetricSpace P] (F : P → ℝ → ℝ → ℝ)
    (hf : Continuous fun p : P × ℝ × ℝ => F p.1 p.2.1 p.2.2)
    {z : ℕ → P} {p : P} (hz : Tendsto z atTop (𝓝 p))
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun n =>
      (∑ q : Site (N n), F (z n) (gamma q) (weightP q)) / volume (N n)) atTop
      (𝓝 (sineMean (fun x y => F p (diskGamma x y) (diskWeight x y)))) := by
  let H (x y : ℝ) := diskGamma (sinePoint x) (sinePoint y)
  let W (x y : ℝ) := diskWeight (sinePoint x) (sinePoint y)
  have hN' : Tendsto (fun n => N n + 3) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right (N n) 3) hN
  have hc := grid2_limit (fun a x y => F a (H x y) (W x y)) (by
    apply hf.comp (f:=fun p : P × ℝ × ℝ => (p.1,H p.2.1 p.2.2,W p.2.1 p.2.2))
    unfold H W diskGamma diskWeight sinePoint
    fun_prop) hz hN'
  simp only [grid2_sum] at hc
  simpa only [H,W,sineMean,gamma_posGrid,weight_posGrid] using hc

end SineMap

section SineSub

open Real Set

open intervalIntegral

def rootGap (R x : ℝ) := √(max (1-R) (1-x^2))

theorem rootGap_pos {R : ℝ} (hr : R < 1) (x : ℝ) : 0 < rootGap R x :=
  sqrt_pos.mpr ((sub_pos.mpr hr).trans_le (le_max_left ..))

theorem rootGap_on {R x : ℝ} (hx : x^2 ≤ R) : rootGap R x = √(1-x^2) := by
  rw [rootGap,max_eq_right (by linarith)]

theorem sine_period {f : ℝ → ℝ} (hc : Continuous f) (he : ∀ x, f (-x) = f x) :
    (∫ x in (0:ℝ)..1, f (sinePoint x)) = ∫ x in (-(1/2):ℝ)..1/2, f (sinePoint x) := by
  have h : Continuous fun x => f (sinePoint x) := by unfold sinePoint; fun_prop
  have ha (x : ℝ) : f (sinePoint (x+1)) = f (sinePoint x) := by
    rw [sinePoint,mul_add,mul_one,sin_add_pi,he]; rfl
  have hh := integral_comp_add_right (a:=-(1/2)) (b:=0) (fun x => f (sinePoint x)) 1
  simp only [ha,zero_add,show -(1/2:ℝ)+1=1/2 by norm_num] at hh
  rw [← integral_add_adjacent_intervals (h.intervalIntegrable 0 (1/2))
    (h.intervalIntegrable _ 1),← hh,add_comm,integral_add_adjacent_intervals
    (h.intervalIntegrable ..) (h.intervalIntegrable ..)]

theorem sine_integral {f : ℝ → ℝ} (hc : Continuous f) (he : ∀ x, f (-x) = f x)
    {R : ℝ} (hr : R < 1) (hz : ∀ x, R ≤ x^2 → f x = 0) :
    (∫ x in (0:ℝ)..1, f (sinePoint x)) = (∫ x in (-1:ℝ)..1, f x / rootGap R x) / π := by
  rw [sine_period hc he,eq_div_iff pi_pos.ne',← integral_mul_const]
  have hd (x : ℝ) : HasDerivAt sinePoint (cos (π*x)*π) x := by
    convert! (hasDerivAt_sin (π*x)).comp x ((hasDerivAt_id' x).const_mul π) using 1
    simp
  have hf : Continuous fun x => f x / rootGap R x :=
    hc.div (by unfold rootGap; fun_prop) (fun x => (rootGap_pos hr x).ne')
  have hi := integral_comp_mul_deriv (a:=-(1/2)) (b:=1/2) (fun x _ => hd x)
    (by fun_prop) hf
  rw [show sinePoint (-(1/2)) = -1 by
        rw [sinePoint,mul_neg,mul_one_div,sin_neg,sin_pi_div_two],
    show sinePoint (1/2) = 1 by rw [sinePoint,mul_one_div,sin_pi_div_two]] at hi
  rw [← hi]
  apply integral_congr
  intro x hx
  simp only [Function.comp_apply]
  rcases le_total R (sinePoint x ^ 2) with h|h
  · simp [hz (sinePoint x) h]
  rw [uIcc_of_le (by norm_num : -(1/2:ℝ) ≤ 1/2)] at hx
  have hp : 0 ≤ cos (π*x) := cos_nonneg_of_mem_Icc
    ⟨by nlinarith [hx.1,pi_pos],by nlinarith [hx.2,pi_pos]⟩
  have hg : rootGap R (sinePoint x) = cos (π*x) := by
    rw [rootGap_on h,sinePoint,← cos_complement,sqrt_sq hp]
  rw [← mul_assoc,← hg,div_mul_cancel₀ _ (rootGap_pos hr _).ne']

end SineSub

section SinePlane

open Real Set

open MeasureTheory intervalIntegral

theorem integrate_rect (f : ℝ × ℝ → ℝ) (hf : Continuous f)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    (∫ z in Ioo a b ×ˢ Ioo c d, f z) =
      ∫ x in a..b, ∫ y in c..d, f (x,y) := by
  have hi := hf.continuousOn.integrableOn_compact
    ((isCompact_Icc (a:=a) (b:=b)).prod (isCompact_Icc (a:=c) (b:=d)))
    (μ:=MeasureTheory.volume)
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [setIntegral_prod f (hi.mono_set (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))]
  simp only [integral_of_le hab,integral_of_le hcd,restrict_Ioo_eq_restrict_Ioc]

def planeLift (R : ℝ) (F : ℝ → ℝ → ℝ) (z : ℝ × ℝ) :=
  F z.1 z.2 / rootGap R z.2 / rootGap R z.1

variable {R : ℝ} {F : ℝ → ℝ → ℝ}

structure OnDisk (R : ℝ) (F : ℝ → ℝ → ℝ) : Prop where
  cont : Continuous (Function.uncurry F)
  symmX : ∀ x y, F (-x) y = F x y
  symmY : ∀ x y, F x (-y) = F x y
  off : ∀ x y, R ≤ x^2+y^2 → F x y = 0

theorem OnDisk.lift_cont (h : OnDisk R F) (hr : R < 1) : Continuous (planeLift R F) := by
  have hc : Continuous (fun p : ℝ × ℝ => F p.1 p.2) := h.cont
  exact (hc.div (by unfold rootGap; fun_prop)
    (fun p => (rootGap_pos hr p.2).ne')).div (by unfold rootGap; fun_prop)
      (fun p => (rootGap_pos hr p.1).ne')

theorem OnDisk.lift_off (h : OnDisk R F) (p : ℝ × ℝ) (hp : R ≤ p.1^2+p.2^2) :
    planeLift R F p = 0 := by simp [planeLift,h.off p.1 p.2 hp]

theorem OnDisk.plane (h : OnDisk R F) (hr : R < 1) :
    sineMean F = (∫ z, planeLift R F z) / π^2 := by
  have hc (x : ℝ) : Continuous (F x) :=
    h.cont.comp (continuous_const.prodMk continuous_id)
  let f (x : ℝ) := ∫ y in (0:ℝ)..1, F x (sinePoint y)
  have hf : Continuous f := by
    apply continuous_parametric_intervalIntegral_of_continuous'
    have hs : Continuous fun z : ℝ × ℝ => sinePoint z.2 := by unfold sinePoint; fun_prop
    exact h.cont.comp (continuous_fst.prodMk hs)
  have he : ∀ x, f (-x) = f x := fun x => integral_congr fun y _ => h.symmX _ _
  have hz : ∀ x, R ≤ x^2 → f x = 0 := by
    intro x hx
    have ho (y : ℝ) : F x y = 0 := h.off x y (by nlinarith [sq_nonneg y])
    simp [f,ho]
  let Q := Ioo (-1:ℝ) 1 ×ˢ Ioo (-1:ℝ) 1
  have hq : ∀ p, p ∉ Q → planeLift R F p = 0 := by
    intro p hp
    apply h.lift_off
    contrapose! hp
    exact ⟨⟨by nlinarith [sq_nonneg p.2],by nlinarith [sq_nonneg p.2]⟩,
      by constructor <;> nlinarith [sq_nonneg p.1]⟩
  change (∫ x in (0:ℝ)..1, f (sinePoint x)) = _
  rw [sine_integral hf he hr hz,← setIntegral_eq_integral_of_forall_compl_eq_zero hq,
    integrate_rect _ (h.lift_cont hr) (by norm_num) (by norm_num)]
  have hh (x : ℝ) : f x / rootGap R x =
      (∫ y in (-1:ℝ)..1, planeLift R F (x,y)) / π := by
    unfold f
    rw [sine_integral (hc x) (h.symmY x) hr (fun y hy => h.off x y (by nlinarith [sq_nonneg x]))]
    simp only [planeLift,intervalIntegral.integral_div]
    ring
  simp only [hh,intervalIntegral.integral_div]
  ring

end SinePlane

end XY

module

public import XY.Condensation
public import XY.Continuum

/-!
# Pointwise dual estimates and their thermodynamic limit
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY

section DualTest

structure DualTest where
  slope : ℝ
  offset : ℝ
  k : ℝ
  y : ℝ
  b : ℝ
  radiusSq : ℝ
  price_pos : 0 < b
  moment_nonneg : 0 ≤ k
  rad_pos : 0 < radiusSq
  small : radiusSq < 1

namespace DualTest

def A (T : DualTest) (g : ℝ) :=
  T.slope*g + T.offset + 32*T.k*g^2 + 2*T.k*(T.y-4*g)^2

def Cut (T : DualTest) : Prop :=
  ∀ g : ℝ, -1 ≤ g → T.radiusSq ≤ 1-g → T.A g ≤ 0

def errorAt (T : DualTest) (d g w M : ℝ) :=
  if 1-g < T.radiusSq then
    (max 0 (T.A g+T.b^2*M-2*T.b*d*√w))^2/(8*T.b*√w) else 0

def adjusted (ω : State) :=
  min (longitudinal ω (step false)) ((1-2*rho ω)^2-4*(G ω)^2)

def moment (t μ : ℝ) (ω : State) (g : ℝ) :=
  8*G ω - (μ/t)*(1-2*rho ω) - 4*adjusted ω*g

def cost (T : DualTest) (t μ : ℝ) (ω : State) (g w : ℝ) :=
  T.errorAt (1-2*rho ω) g w (moment t μ ω g)

end DualTest

theorem bubble_square {a d w m v B b : ℝ} (hw : 0 ≤ w) (hb : 0 ≤ B)
    (he : w*(a*(a+d))^2 = B*(a*m+d*v)) (hp : 0 ≤ a*m+d*v) :
    2*b*√w*a*(a+d) - b^2*(a*m+d*v) ≤ B := by
  let p := a*m+d*v
  let u := √w*(a*(a+d))
  have hu : u^2 = B*p := by unfold u p; rw [mul_pow,Real.sq_sqrt hw,he]
  suffices 2*b*u-b^2*p ≤ B by unfold u p at this; linarith only [this]
  rcases hp.eq_or_lt with hh|hh
  · rw [show p = 0 from hh.symm,mul_zero] at hu
    rw [sq_eq_zero_iff.mp hu,show p = 0 from hh.symm]
    linarith
  apply le_of_mul_le_mul_right _ (show 0 < p from hh)
  linarith only [sq_nonneg (u-b*p),hu]

theorem dual_point {a d w m v B M : ℝ} {T : DualTest} (cut : T.Cut) (g : ℝ) (hg : -1 ≤ g)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hw : 0 < w) (hv : 0 ≤ v) (hb : 0 ≤ B)
    (he : w*(a*(a+d))^2 = B*(a*m+d*v)) (hp : 0 ≤ a*m+d*v)
    (hm : 0 ≤ g → m ≤ M) :
    T.A g*a ≤ B + T.b^2*d*v + T.errorAt d g w M := by
  rw [DualTest.errorAt]
  split
  · rename_i h
    have hs := T.price_pos
    have he' := bubble_square (b:=T.b) hw.le hb he hp
    have hl := mul_le_mul_of_nonneg_left (hm (by linarith [T.small]))
      (show 0 ≤ T.b^2*a by positivity)
    have hi : (T.A g+T.b^2*M-2*T.b*d*√w)*a-2*T.b*√w*a^2 ≤
        (max 0 (T.A g+T.b^2*M-2*T.b*d*√w))^2/(8*T.b*√w) := by
      let x := T.A g+T.b^2*M-2*T.b*d*√w
      have hm' := mul_le_mul_of_nonneg_right (le_max_right 0 x) ha
      apply le_trans (sub_le_sub hm' le_rfl)
      rw [le_div_iff₀ (by positivity)]
      unfold x
      linarith only [sq_nonneg (max 0 (T.A g+T.b^2*M-2*T.b*d*√w)-4*T.b*√w*a)]
    linarith only [he',hl,hi]
  rename_i h
  exact (mul_nonpos_of_nonpos_of_nonneg (cut g hg (le_of_not_gt h)) ha).trans (by positivity)

variable {L : ℕ} {ψ : Wave (Site L)} {t μ : ℝ} {m : ℤ} {T : DualTest}

theorem Ground.dual_point (hg : Ground t μ L ψ) (ht : 0 < t) (hn : HasCount m ψ)
    (hr : rho (inBox L ψ) ≤ 1/2) (ho : Odd (L+3)) (cut : T.Cut) (p : Site L) :
    T.A (gamma p) * background ψ p ≤
      bubble t μ ψ p + T.b^2*(1-2*rho (inBox L ψ))*vP t μ ψ p +
        T.cost t μ (inBox L ψ) (gamma p) (weightP p) := by
  have hb := hg.bubble_nonneg ht.le p
  have hv := hg.vP_nonneg ht.le p
  have hd : 0 ≤ 1-2*rho (inBox L ψ) := by linarith
  by_cases hz : p = 0
  · rw [background,ite_eq_left hz,mul_zero,DualTest.cost,DualTest.errorAt]
    have hs := T.price_pos
    split <;> positivity
  rw [background,ite_eq_right hz,DualTest.cost]
  have he := hg.bubble_eq ht hn p
  have hp := hg.price_nonneg ht.le p
  have hl : price t μ ψ p = occP ψ p * bandMoment t μ (inBox L ψ) (gamma p) +
      (1-2*rho (inBox L ψ)) * vP t μ ψ p := by
    rw [price,← hg.first_identity ht,UniformWave.vac_eq (hg.invariant ht) hg.1]
    ring
  rw [hl] at hp
  rw [hl,UniformWave.vac_eq (hg.invariant ht) hg.1] at he
  refine XY.dual_point cut _ (abs_le.mp (abs_gamma p)).1 (occ_nonneg _ _) hd
    (weightP_pos ho hz) hv hb he hp ?_
  intro hγ
  unfold bandMoment DualTest.moment DualTest.adjusted
  gcongr
  exact min_le_left _ _

end DualTest

section DualSum

variable {L : ℕ} {ψ : Wave (Site L)} {t μ : ℝ} {m : ℤ} {T : DualTest}

theorem gamma_zero (L : ℕ) : gamma (0 : Site L) = 1 := by
  norm_num [gamma,cosP]

theorem sum_gamma (L : ℕ) : ∑ p : Site L, gamma p = 0 := by
  have he (a : Bool) : project L (step a) ≠ 0 := by
    intro h
    exact neighbor_ne L 0 a (by rw [h,add_zero])
  simp only [gamma,cosP,← Finset.sum_div,Finset.sum_add_distrib,tone_real_sum,he,
    ite_false,add_zero,zero_div]

def DualTest.net (T : DualTest) (r G u z : ℝ) :=
  let d := 1-2*r
  (T.slope-1/2)*G + T.offset*r - T.k*(4*d+u^2) +
    2*T.k*(T.y*(8*G+u*d)+4*z) - T.k*d*(T.y^2+4) - T.b^2*d*(4*G-u*r)

def DualTest.credit (T : DualTest) (d B z g : ℝ) :=
  2*T.k*(T.y-4*g)*(B-4*z*g) - T.k*d*(T.y-4*g)^2

theorem DualTest.credit_sum (T : DualTest) (d B z : ℝ) (L : ℕ) :
    ∑ p : Site L, T.credit d B z (gamma p) =
      volume L * (2*T.k*(T.y*B+4*z)-T.k*d*(T.y^2+4)) := by
  have he (g : ℝ) : T.credit d B z g =
      (2*T.k*T.y*B-T.k*d*T.y^2) + 8*T.k*(d*T.y-z*T.y-B)*g +
      16*T.k*(2*z-d)*g^2 := by rw [credit]; ring
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,sum_gamma,gamma_square_sum,volume]
  ring

theorem Ground.occ_lower (hg : Ground t μ L ψ) (ht : 0 < t) (T : DualTest) :
    volume L * (T.net (rho (inBox L ψ)) (G (inBox L ψ)) (-μ/t)
      (longitudinal (inBox L ψ) (step false)) +
      G (inBox L ψ)/2 + T.b^2*(1-2*rho (inBox L ψ))*(4*G (inBox L ψ)+μ/t*rho (inBox L ψ))) ≤
    ∑ p, T.A (gamma p) * occP ψ p := by
  let d := 1-2*rho (inBox L ψ)
  let B := 8*G (inBox L ψ) - μ/t*d
  let z := longitudinal (inBox L ψ) (step false)
  have he (p : Site L) (_ : p ∈ Finset.univ) :
      T.slope*(gamma p * occP ψ p) + T.offset*occP ψ p +
        32*T.k*(gamma p^2*occP ψ p) + T.credit d B z (gamma p) -
        T.k*secondP t μ 0 ψ p ≤ T.A (gamma p) * occP ψ p := by
    have hc := mul_le_mul_of_nonneg_left (hg.second_test ht p 0 (T.y-4*gamma p)) T.moment_nonneg
    rw [bandMoment] at hc
    rw [DualTest.credit,DualTest.A]
    unfold z B d
    linarith only [hc]
  have hh := Finset.sum_le_sum he
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,hg.gamma_sum ht,
    UniformWave.occ_sum (hg.invariant ht),T.credit_sum,hg.second_sum ht] at hh
  apply le_trans _ hh
  unfold DualTest.net z B d
  exact le_of_eq (by ring)

theorem sum_background_test (ψ : Wave (Site L)) (T : DualTest) :
    ∑ p, T.A (gamma p) * background ψ p =
      ∑ p, T.A (gamma p) * occP ψ p - volume L * T.A 1 * peakMass ψ := by
  have he (p : Site L) : T.A (gamma p) * background ψ p =
      T.A (gamma p)*occP ψ p - if p=0 then T.A 1 * occP ψ 0 else 0 := by
    by_cases h : p = 0 <;> simp [background,h,gamma_zero]
  simp only [he,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,peakMass]
  field_simp [(volume_pos L).ne']

theorem Ground.dual_sum (hg : Ground t μ L ψ) (ht : 0 < t) (hn : HasCount m ψ)
    (hr : rho (inBox L ψ) ≤ 1/2) (ho : Odd (L+3)) (cut : T.Cut) :
    T.net (rho (inBox L ψ)) (G (inBox L ψ)) (-μ/t)
      (longitudinal (inBox L ψ) (step false)) - T.A 1 * peakMass ψ ≤
    (∑ p : Site L, T.cost t μ (inBox L ψ) (gamma p) (weightP p)) / volume L := by
  have hh := Finset.sum_le_sum (s:=Finset.univ)
    (fun p _ => hg.dual_point ht hn hr ho cut p)
  rw [sum_background_test,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    hg.v_sum ht] at hh
  rw [le_div_iff₀ (volume_pos L)]
  linarith only [hh,hg.occ_lower ht T,hg.bubble_sum ht hn]

end DualSum

section SoftCut

open Real Set

def taper (a R h : ℝ) := max 0 (min 1 ((R-h)/(R-a)))

theorem taper_range (a R h : ℝ) : taper a R h ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩

theorem taper_eq {a R h : ℝ} (ha : a < R) (hh : h ≤ a) : taper a R h = 1 := by
  rw [taper,min_eq_left ((one_le_div (sub_pos.mpr ha)).mpr (by linarith)),
    max_eq_right zero_le_one]

theorem taper_zero {a R h : ℝ} (ha : a < R) (hh : R ≤ h) : taper a R h = 0 :=
  max_eq_left ((min_le_right ..).trans (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hh) (sub_pos.mpr ha).le))

namespace DualTest

abbrev Data := ℝ × ℝ × ℝ

def data (t μ : ℝ) (ω : State) : Data :=
  (1-2*rho ω,8*G ω-(μ/t)*(1-2*rho ω),adjusted ω)

def charge (T : DualTest) (z : Data) (g a : ℝ) :=
  (max 0 (T.A g + T.b^2*(z.2.1 - 4*z.2.2*g) - 2*T.b*z.1*a))^2 / (8*T.b)

def soft (T : DualTest) (R ε : ℝ) (z : Data) (g w : ℝ) :=
  taper T.radiusSq R (1-g) * T.charge z g (√w) / max ε (√w)

theorem continuous_soft (T : DualTest) (R : ℝ) {ε : ℝ} (he : 0 < ε) :
    Continuous (fun p : Data × ℝ × ℝ => T.soft R ε p.1 p.2.1 p.2.2) := by
  unfold soft taper charge A
  apply Continuous.div
  · fun_prop
  · fun_prop
  exact fun x => (lt_of_lt_of_le he (le_max_left _ _)).ne'

theorem charge_nonneg (T : DualTest) (z : Data) (g a : ℝ) : 0 ≤ T.charge z g a :=
  div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) T.price_pos.le)

theorem soft_nonneg (T : DualTest) (R ε : ℝ) (z : Data) (g w : ℝ) : 0 ≤ T.soft R ε z g w :=
  div_nonneg (mul_nonneg (taper_range ..).1 (T.charge_nonneg ..))
    ((Real.sqrt_nonneg _).trans (le_max_right ..))

theorem charge_bound (T : DualTest) {z : ℕ → Data} {p : Data} (hz : Tendsto z atTop (𝓝 p)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∀ g ∈ Icc (-1:ℝ) 1, ∀ a ∈ Icc (0:ℝ) 1,
      T.charge (z n) g a ≤ C := by
  have hc := hz.isCompact_insert_range.prod
    ((isCompact_Icc (a:=(-1:ℝ)) (b:=1)).prod (isCompact_Icc (a:=(0:ℝ)) (b:=1)))
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn
    (f := fun q : Data × ℝ × ℝ => T.charge q.1 q.2.1 q.2.2)
    (by unfold charge A; fun_prop)
  refine ⟨max C 0,le_max_right ..,fun n g hg a ha => ?_⟩
  exact (le_abs_self _).trans ((hC (z n,g,a)
    ⟨mem_insert_of_mem _ (mem_range_self n),hg,ha⟩).trans (le_max_left ..))

theorem cost_soft (T : DualTest) {C R ε : ℝ} (hr : T.radiusSq < R)
    (hc : 0 ≤ C) (he : ε ≤ 1) (t μ : ℝ) (ω : State)
    (hb : ∀ g ∈ Icc (-1:ℝ) 1, ∀ a ∈ Icc (0:ℝ) 1, T.charge (data t μ ω) g a ≤ C)
    {L : ℕ} (p : Site L) :
    T.cost t μ ω (gamma p) (weightP p) ≤
    T.soft R ε (data t μ ω) (gamma p) (weightP p) + C*singularPart ε p := by
  have hs := T.soft_nonneg R ε (data t μ ω) (gamma p) (weightP p)
  have hn := mul_nonneg hc (singularPart_nonneg ε p)
  rw [cost,errorAt]
  split
  · rename_i h
    have hw := sqrt_nonneg (weightP p)
    have hq : (max 0 (T.A (gamma p)+T.b^2*moment t μ ω (gamma p)-
        2*T.b*(1-2*rho ω)*√(weightP p)))^2/(8*T.b*√(weightP p)) =
        T.charge (data t μ ω) (gamma p) (√(weightP p)) / √(weightP p) := by
      rw [div_mul_eq_div_div]
      rfl
    rw [hq]
    by_cases hle : √(weightP p) ≤ ε
    · rcases eq_or_ne p 0 with rfl|hp
      · have hz : weightP (0:Site L) = 0 := by simp [weightP,sinP]
        simp only [hz,sqrt_zero,div_zero] at *
        exact add_nonneg hs hn
      apply le_add_of_nonneg_of_le hs
      rw [singularPart,ite_eq_left ⟨hp,hle⟩,div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right
        (hb _ (abs_le.mp (abs_gamma p)) _ ⟨hw,hle.trans he⟩) (inv_nonneg.mpr hw)
    apply le_add_of_le_of_nonneg _ hn
    rw [soft,taper_eq hr h.le,one_mul,max_eq_right (le_of_not_ge hle)]
  exact add_nonneg hs hn

end DualTest

end SoftCut

section DualLimit

open Real Set

variable {t μ : ℝ} {ω : State} {T : DualTest}

namespace DualTest

def bulk (r G u : ℝ) : Data := (1-2*r,8*G+u*(1-2*r),(1-2*r)^2-4*G^2)

def score (T : DualTest) (r G u : ℝ) :=
  T.net r G u ((1-2*r)^2-4*G^2)

def integral (T : DualTest) (R ε : ℝ) (z : Data) :=
  sineMean (fun x y => T.soft R ε z (diskGamma x y) (diskWeight x y))

theorem score_le (T : DualTest) (r G u z : ℝ) (h : (1-2*r)^2-4*G^2 ≤ z) :
    T.score r G u ≤ T.net r G u z := by
  unfold score net
  linarith only [mul_le_mul_of_nonneg_left h T.moment_nonneg]

end DualTest

theorem Boxes.data_limit (b : Boxes t μ) (ht : 0 < t) (hμ : μ ∈ band t)
    (h : Minimizes t μ ω) :
    Tendsto (fun n => DualTest.data t μ (b.state n)) atTop
      (𝓝 (DualTest.bulk (rho ω) (G ω) (-μ/t))) := by
  have hz : (1-2*rho ω)^2-4*G ω^2 ≤ longitudinal ω (step false) :=
    h.longitudinal_bound ht hμ (by decide)
  have hr := b.rho_limit ht hμ h
  have hg := b.G_limit ht hμ h
  have hd := tendsto_const_nhds (x:=(1:ℝ)) |>.sub (hr.const_mul 2)
  have hb := (hg.const_mul 8).sub (hd.const_mul (μ/t))
  have hm := (b.z_limit ht hμ h).min ( (hd.pow 2).sub ((hg.pow 2).const_mul 4))
  rw [min_eq_right hz] at hm
  rw [DualTest.bulk,neg_div,neg_mul,← sub_eq_add_neg]
  exact hd.prodMk_nhds (hb.prodMk_nhds hm)

theorem Boxes.soft_estimate (b : Boxes t μ) (ht : 0 < t) (hμ : μ ∈ band t)
    (h : Minimizes t μ ω) (cut : T.Cut) {R : ℝ} (hR : T.radiusSq < R) :
    ∃ C : ℝ, ∀ ε ∈ Ioc (0:ℝ) 1,
      T.score (rho ω) (G ω) (-μ/t) - T.A 1 * condensate ω ≤
      T.integral R ε (DualTest.bulk (rho ω) (G ω) (-μ/t)) + C*ε := by
  have hz := b.data_limit ht hμ h
  obtain ⟨C,hc,hb⟩ := T.charge_bound hz
  refine ⟨128*C,fun ε he => ?_⟩
  have hs := sine_limit _ (T.continuous_soft R he.1) hz b.large
  have hnet : Tendsto (fun n => T.net (rho (b.state n)) (G (b.state n)) (-μ/t)
      (longitudinal (b.state n) (step false))) atTop
      (𝓝 (T.net (rho ω) (G ω) (-μ/t) (longitudinal ω (step false)))) := by
    have hct : Continuous fun p : ℝ × ℝ × ℝ => T.net p.1 p.2.1 (-μ/t) p.2.2 := by
      unfold DualTest.net; fun_prop
    have res := (hct.tendsto (rho ω,G ω,longitudinal ω (step false))).comp ((b.rho_limit ht hμ h).prodMk_nhds
      ((b.G_limit ht hμ h).prodMk_nhds (b.z_limit ht hμ h)))
    exact res
  apply le_trans (sub_le_sub (T.score_le (rho ω) (G ω) (-μ/t)
    (longitudinal ω (step false)) (h.longitudinal_bound ht hμ (by decide))) le_rfl)
  refine le_of_tendsto_of_tendsto
    (hnet.sub ((b.atom_limit ht hμ h).const_mul (T.A 1))) (hs.add_const (128*C*ε))
    (Eventually.of_forall fun n => ?_)
  obtain ⟨m,hm⟩ := b.fixed n
  apply le_trans ((b.ground n).dual_sum ht hm (b.low n) (b.odd n) cut)
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun p : Site (b.size n) => fun _ =>
    T.cost_soft hR hc he.2 t μ (b.state n) (hb n) p)
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at hh
  have ht' := mul_le_mul_of_nonneg_left (singularPart_sum (b.odd n) he.1.le) hc
  have hv := volume_pos (b.size n)
  rw [div_le_iff₀ hv,add_mul,div_mul_cancel₀ _ hv.ne']
  unfold state at *
  linarith only [hh,ht']

theorem Minimizes.dual_bound (h : Minimizes t μ ω) (ht : 0 < t) (hμ : μ ∈ band t)
    (hm : μ ≤ 0) (cut : T.Cut) {R I : ℝ} (hR : T.radiusSq < R)
    (hi : ∀ ε : ℝ, 0 < ε → T.integral R ε (DualTest.bulk (rho ω) (G ω) (-μ/t)) ≤ I) :
    T.score (rho ω) (G ω) (-μ/t) - T.A 1 * condensate ω ≤ I := by
  obtain ⟨b⟩ := boxes_exist ht hm
  obtain ⟨C,hc⟩ := b.soft_estimate ht hμ h cut hR
  have he : Tendsto (fun ε : ℝ => I+C*ε) (𝓝[>] 0) (𝓝 I) := by
    have hε : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (hε.const_mul C).const_add I
  apply ge_of_tendsto he
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with ε hε
  exact (hc ε hε).trans (by gcongr; exact hi _ hε.1)

end DualLimit

end XY

module

public import Mathlib.Analysis.Real.Pi.Bounds
public import XY.Quadrature
public import XY.TrialEstimate

/-!
# The density interval from 5/16 to half filling
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY

section MiddleCalc

open Real Set


namespace Middle

def cutoff : ℝ := 396001/10000000

def test : DualTest :=
  ⟨64*(1/80)*(1-cutoff)+16*(1/80)*(9/2),-64*(1/80)*cutoff-2*(1/80)*(9/2)^2,
    1/80,9/2,1/3,1-cutoff,by norm_num,by norm_num,by norm_num [cutoff],by norm_num [cutoff]⟩

def pressureFloor (u : ℝ) := 8*(5379/20000+17/1250*u^2)
def Z (d u p : ℝ) := d^2-4*((p-d*u)/8)^2

def profile (d u p : ℝ) : Profile :=
  let δ := (2401:ℝ)/2500
  ⟨δ,0,64*(1/80)*2*(1-cutoff)+(1/3)^2*(p-4*Z d u p),
   δ*(4*(1/3)^2*Z d u p-64*(1/80)*(3-cutoff)),64*(1/80)*δ^2,4*(1/3)*d*(49/50)⟩

def net (d u p : ℝ) := test.score ((1-d)/2) ((p-d*u)/8) u

def gain (d u p : ℝ) :=
  8*(1/3)*(314159/100000)*(net d u p-1/5000) -
    (49/50)*Mesh.middleForm.bound 128 ((profile d u p).widen (1/12500) (1/125000))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem lower_gain {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    0 ≤ gain (3*x/8) (4*y) (pressureFloor (4*y)) := by
  have h₁ := hx.1
  have h₂ := hy.1
  have h₃ := sub_nonneg.mpr hx.2
  have h₄ := sub_nonneg.mpr hy.2
  apply nonneg_of_mul_nonneg_left _ (show 0 < (1226341604437919583436800000000000000000000000000000000000:ℝ) by positivity)
  calc
    0 ≤
      594216599320059084488073262778400396492062783208161280*y^3*(1-y)^5 +
      3960385180151792550521744721639008808568378379772887040*y^4*(1-y) +
      31858474831078934070393220611427569954036679459460874240*y^5*(1-y) +
      3332489759550086892929999020581649591636841331267993600*y^7*(1-y) +
      20754381579178361799464911678385920616534743085537566400*(1-x)*y^2*(1-y) +
      155069727835647835676748266484987838061936874645820047360*(1-x)*y^3*(1-y) +
      806079465505631547578930743095208788812919157555200000*(1-x)*y^3*(1-y)^5 +
      41410941986141222032845789093968814715478528124518400000*(1-x)*y^5*(1-y) +
      2369884073885337954316432025856286787636691468288000000*(1-x)*y^7*(1-y) +
      1587981769695484750947681384475747788224805312921600000*(1-x)^2*(1-y)^8 +
      64825738720276068920739479422905767092601000383654374144*(1-x)^2*y^2*(1-y) +
      67444898268234189568050549307730261500811890095776808960*(1-x)^2*y^3*(1-y) +
      19727621230874804272217530502860486768490688911769600000*(1-x)^2*y^5*(1-y) +
      26646187567897939668001476283211823215218347174979591680*(1-x)^3*y^2*(1-y) +
      12384219533160501406715604057085838466640643816140861440*(1-x)^3*y^4*(1-y) +
      157817717806099812792719273257209527647450338245468160*(1-x)^3*y^5*(1-y) +
      1236661726596037622899020771526993852361998080121593600*(1-x)^4*y*(1-y) +
      2951982246967982248241846970325338138788510621693735040*(1-x)^4*y^2*(1-y) +
      157817717806099812792719273257209527647450338245468160*(1-x)^4*y^2*(1-y)^4 +
      1254961726674127247440916137854611292315245169122734080*(1-x)^4*y^4*(1-y) +
      90629978518813389251880489902422189585058285013877178640*x*(1-x)*y^2 +
      939326291061927621855477591340192237020344492631797760*x*(1-x)^3*(1-y)^5 +
      157817717806099812792719273257209527647450338245468160*x*(1-x)^3*(1-y)^6 +
      6427634525411377702214518369626046997310572593152000000*x^2*y*(1-y)^5 +
      1587981769695484750947681384475747788224805312921600000*x^2*y*(1-y)^6 +
      1587981769695484750947681384475747788224805312921600000*x^2*y*(1-y)^7 +
      9683122393908906328931416097783485852595255844897862725*x^2*(1-x)*y +
      1678720520215765376259035466143109406520018363569860480*x^4*(1-y)^3 +
      1821910907083281399684350462262206816813530338245468160*x^4*(1-y)^4 +
      193273813482674390382517432075796305542400722452083584*(1-x)^2*(1-y)*(-5*x+12*y)^2 +
      32066863621403074958714817342922627937938288484615208480*(1-y)*(-1*x+2*y)^2 +
      29282047647574284370021996870047828921437987247690174720*x*(-1*x+2*y)^2 +
      8387467709006893479841567670155641429196603829566128000*y*(1-y)*(-3*x+8*y)^2 +
      4784415936975545454184704813847818477870750012587301085*(1-x)*(1-y)*(-3*x+8*y)^2 +
      1032708066809751158335988408679356139555980808342539565*x*(-7*x+16*y)^2 +
      3867443185000253064232449080396041558735443584923755*(-9*x+1+16*y)^2 +
      365917233840252654407322320442139197534093878339795040*(1-y)*(-9*x+1+16*y)^2 +
      3283311639242722011450703934478014939394794505514531020*(1-x)*(4*x-1)^2 +
      642215689831562929884044980100115682626610745765009520*x*(1-x)*(1-y)*(4*x-1)^2 +
      4417158574864908154085687461476138719192269730836063590*(1-x)*(2*x-1)^2 := by positivity
    _ = _ := by
      norm_num [gain,net,test,DualTest.score,DualTest.net,cutoff,pressureFloor,
        Mesh.Form.bound,Mesh.factor,Mesh.scale,Mesh.Form.eval,Mesh.middleForm,
        Profile.widen,profile,Z]
      ring

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem upper_gain {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    0 ≤ gain (3*x/8) (4*y) 4 := by
  have h₁ := hx.1
  have h₂ := hy.1
  have h₃ := sub_nonneg.mpr hx.2
  have h₄ := sub_nonneg.mpr hy.2
  apply nonneg_of_mul_nonneg_left _ (show 0 < (3562417673994240000000000000000000000000000000000:ℝ) by positivity)
  calc
    0 ≤
      245098666942341367481645741113830907757758275999 +
      5522989702828323372585014736069768856211691520000*(1-y) +
      5736283046445248590549603233621439641600000000000*y*(1-y) +
      8831284088340626273412089972640000000000000000*y*(1-y)^2 +
      348706366304814820823573877132150785388308480000*(1-x)^2*(1-y) +
      97186992436762842111411386798080358400000000000*(1-x)^3*(1-y) +
      223768731036311818696984676405920358400000000000*(1-x)^3*y*(1-y) +
      8831284088340626273412089972640000000000000000*(1-x)^4*y^2*(1-y) +
      488269567779848915417049952180889985373892608000*x +
      759619033992341718825074928944161075200000000000*x*y*(1-y) +
      52987704530043757640472539835840000000000000000*x*(1-x)*(1-y)^3 +
      938382586353979772533261235272078343578583040000*x*(1-x)*y +
      8831284088340626273412089972640000000000000000*x*(1-x)^3*(1-y) +
      17662568176681252546824179945280000000000000000*x*(1-x)^3*y*(1-y)^2 +
      238353902679471301746207630060806476174708480000*x^2*(1-y) +
      583210592768514009385068360855220360341600000000*x^2*y*(1-y) +
      52987704530043757640472539835840000000000000000*x^2*y*(1-y)^2 +
      5887522725560417515608059981760000000000000000*x^3*y*(1-y)^2 +
      8831284088340626273412089972640000000000000000*x^4*y*(1-y)^3 := by positivity
    _ = _ := by
      norm_num [gain,net,test,DualTest.score,DualTest.net,cutoff,
        Mesh.Form.bound,Mesh.factor,Mesh.scale,Mesh.Form.eval,Mesh.middleForm,
        Profile.widen,profile,Z]
      ring

end Middle

end MiddleCalc

section MiddleArea

open Real Set

namespace Middle

variable {d u p l h a b : ℝ}

theorem good (d u p : ℝ) : (profile d u p).Valid := by
  norm_num [Profile.Valid,profile]

theorem at_endpoint (hd : d ∈ Icc (0:ℝ) (3/8)) (hu : u ∈ Icc (0:ℝ) 4)
    (hp : p = pressureFloor u ∨ p = 4) :
    Pays (49/50) (1/3) (net d u p-1/5000) (profile d u p) := by
  have h₁ : 0 ≤ p ∧ p ≤ 4 := by
    rcases hp with rfl|rfl
    · unfold pressureFloor
      exact ⟨by positivity,by nlinarith [hu.1,hu.2]⟩
    norm_num
  have hz : -1 ≤ Z d u p := by
    have hh : d*u ≤ 4 := by nlinarith [hd.1,hd.2,hu.1,hu.2]
    have hx : 0 ≤ d*u := mul_nonneg hd.1 hu.1
    unfold Z
    nlinarith [sq_nonneg d,h₁.1,h₁.2,show -4 ≤ p-d*u by linarith [h₁.1],
      show p-d*u ≤ 4 by linarith [h₁.2]]
  have hx : 8*d/3 ∈ Icc (0:ℝ) 1 := by constructor <;> linarith [hd.1,hd.2]
  have hy : u/4 ∈ Icc (0:ℝ) 1 := by constructor <;> linarith [hu.1,hu.2]
  have hg : 0 ≤ gain d u p := by
    rcases hp with rfl|rfl
    · simpa only [show 3*(8*d/3)/8=d by ring,show 4*(u/4)=u by ring] using lower_gain hx hy
    simpa only [show 3*(8*d/3)/8=d by ring,show 4*(u/4)=u by ring] using upper_gain hx hy
  refine Pays.of_bound (by norm_num) (by norm_num) (good _ _ _) (Mesh.middle_cert.area_le
    (good _ _ _) ?_ ?_ (B:=5) (E:=1/12500) (J:=1/125000) (by norm_num) ?_ ?_ ?_ ?_ ?_)
    (sub_nonneg.mp hg)
  · norm_num [profile]
  · have := hd.1
    dsimp only [profile]
    positivity
  · dsimp only [profile,cutoff]
    linarith
  · norm_num [Mesh.middleRule]
  · norm_num [Mesh.middleRule]
  · norm_num [Profile.Valid,Profile.widen,profile]
  constructor <;> norm_num [Mesh.middleRule,Mesh.scale,Profile.widen,profile]

theorem concave_Z (d u : ℝ) (c : Chord a b l h p) :
    a*Z d u l+b*Z d u h ≤ Z d u p := by
  have hc : Chord a b ((l-d*u)/8) ((h-d*u)/8) ((p-d*u)/8) :=
    ⟨c.left,c.right,c.total,by linear_combination c.mix/8+d*u/8*c.total⟩
  unfold Z
  linarith only [hc.sq_le,congrArg (· * d^2) c.total]

theorem concave_net (d u : ℝ) (c : Chord a b l h p) :
    a*(net d u l-1/5000)+b*(net d u h-1/5000) ≤ net d u p-1/5000 := by
  have he (x : ℝ) :
      net d u x = net d u 0-8*(1/80)*Z d u 0 +
        ((test.slope-1/2)/8+2*(1/80)*(9/2)-(1/3)^2*d/2)*x + 8*(1/80)*Z d u x := by
    simp only [net,test,DualTest.score,DualTest.net,Z]
    ring
  rw [he l,he h,he p]
  linarith only [concave_Z d u c,congrArg (· * (net d u 0-8*(1/80)*Z d u 0-1/5000)) c.total,
    congrArg (· * ((test.slope-1/2)/8+2*(1/80)*(9/2)-(1/3)^2*d/2)) c.mix]

theorem convex_num (d u : ℝ) (c : Chord a b l h p) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (τ : ℝ) :
    (profile d u p).num x τ ≤ a*(profile d u l).num x τ+b*(profile d u h).num x τ := by
  let k := 4*(1/3:ℝ)^2*(1-2401/2500*x^2)
  have hk : 0 ≤ k := by unfold k; nlinarith [hx.1,hx.2]
  let C := (profile d u 0).num x τ + k*Z d u 0
  have he (w : ℝ) : (profile d u w).num x τ = C + (1/3)^2*w - k*Z d u w := by
    simp only [C,Profile.num,Profile.dSq,Profile.H,profile,k]
    ring
  rw [he p,he l,he h]
  linarith only [mul_le_mul_of_nonneg_left (concave_Z d u c) hk,c.mix,congrArg (· * C) c.total]

theorem estimate (hd : d ∈ Icc (0:ℝ) (3/8)) (hu : u ∈ Icc (0:ℝ) 4)
    (hp : p ∈ Icc (pressureFloor u) 4) :
    Pays (49/50) (1/3) (net d u p-1/5000) (profile d u p) := by
  have c := chord_exists (by unfold pressureFloor; nlinarith [hu.1,hu.2]) hp
  exact Pays.fixed_roots (at_endpoint hd hu (.inl rfl)) (at_endpoint hd hu (.inr rfl))
    (by norm_num) (by norm_num) (good _ _ _) (good _ _ _) (good _ _ _) c.left c.right
    c.total (concave_net d u c) rfl rfl rfl rfl (fun _ hx τ _ => convex_num d u c hx τ)

end Middle

end MiddleArea

section Middle

open Real Set

namespace Middle

theorem factor (g : ℝ) : test.A g = 64*(1/80)*(g+1)*(g-cutoff) := by
  simp only [test,DualTest.A]
  ring

theorem cut : test.Cut := by
  intro g hg hl
  change 1-cutoff ≤ 1-g at hl
  rw [factor]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (by linarith))
    (by linarith)

theorem integral (r G u : ℝ) :
    (∫ s in (0:ℝ)..(49/50), test.radial (DualTest.bulk r G u) s) =
      49/50*(profile (1-2*r) u (8*G+(1-2*r)*u)).area := by
  apply Profile.radial_scale
  · norm_num [profile]
  · rfl
  · simp only [profile,test,DualTest.bulk]
  intro x
  rw [DualTest.poly,factor]
  simp only [DualTest.bulk,profile,test,Z]
  ring

end Middle

open Middle in
theorem Minimizes.middle {t μ : ℝ} {ω : State} (h : Minimizes t μ ω)
    (ht : 0 < t) (hμ : μ ∈ band t) (hm : μ ≤ 0) (hr : 5/16 ≤ rho ω) :
    rho ω / 5000 < condensate ω := by
  let u := -μ/t
  let d := 1-2*rho ω
  let p := 8*G ω + d*u
  have hh := h.half_le ht hm
  have hd : d ∈ Icc (0:ℝ) (3/8) := by constructor <;> unfold d <;> linarith
  have hu : u ∈ Icc (0:ℝ) 4 :=
    ⟨div_nonneg (neg_nonneg.mpr hm) ht.le,(div_le_iff₀ ht).mpr (by linarith [hμ.1])⟩
  have hg : G ω ≤ rho ω := (G_le_minority h.1).trans (min_le_left ..)
  have hp : p ∈ Icc (pressureFloor u) 4 := by
    constructor
    · unfold pressureFloor p d u
      linarith only [h.parabola ht hμ hm]
    unfold p
    have he : d = 1-2*rho ω := rfl
    linarith only [mul_le_mul_of_nonneg_left hu.2 hd.1,hg,he]
  have he := estimate hd hu hp
  unfold Pays net at he
  rw [show (1-d)/2 = rho ω by unfold d; ring,show (p-d*u)/8 = G ω by unfold p; ring] at he
  have hx := h.radial_bound ht hμ hm cut (s₀:=49/50) (by norm_num) (by norm_num)
    (by norm_num [test,cutoff])
  rw [integral] at hx
  have hv : test.score (rho ω) (G ω) u-test.A 1*condensate ω ≤
      test.score (rho ω) (G ω) u-1/5000 :=
    hx.trans ((div_le_iff₀ (by have := test.price_pos; positivity)).mpr
      (by rw [mul_comm _ (8*test.b*π)]; exact he))
  rw [factor,cutoff] at hv
  linarith only [hh,hv,(h.condensate_bounds ht hμ).1]

end Middle

end XY

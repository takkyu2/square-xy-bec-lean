module

public import XY.CurrentBounds
public import XY.Quantitative

/-!
# Volume limit, removal of the field and zero-frequency optical bounds
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY

section Exhaustion

open Real Set

/-- A translation invariant ground vector, possibly selected by a small real field. -/
structure ProbeBox (t μ : ℝ) where
  L : ℕ
  h : ℝ
  E : ℝ
  ψ : Wave (Site L)
  ground : FieldGround t μ h E L ψ
  uniform : UniformWave ψ
  range : h ∈ Icc (0:ℝ) 1

variable {t μ : ℝ} {ω : State}

namespace ProbeBox

def state (b : ProbeBox t μ) := inBox b.L b.ψ
def lines (b : ProbeBox t μ) (k : Bool) := b.ground.lines k

def pure (ht : 0 < t) {L : ℕ} {ψ : Wave (Site L)} (hg : Ground t μ L ψ) :
    ProbeBox t μ :=
  ⟨L,0,energy t μ L ψ,ψ,hg.toField,hg.invariant ht,⟨le_rfl,zero_le_one⟩⟩

theorem bound (b : ProbeBox t μ) : b.state ∈ bounded :=
  mem_bounded.mpr (inBox_bound b.ground.unit)

theorem controlled (b : ProbeBox t μ) (k : Bool) :
    (b.lines k).Controlled (8*(Interaction.B t μ)^2) (16*Interaction.B t μ) :=
  b.ground.controlled b.uniform b.range k

theorem compare (b : ProbeBox t μ) (hw : TI ω) :
    densityEnergy t μ b.state - 2*b.h*(amplitude b.state).re ≤
      densityEnergy t μ ω - 2*b.h*(amplitude ω).re + 8*|t|/(b.L+3:ℝ) :=
  b.ground.compare b.uniform hw

end ProbeBox

structure Exhausts (b : ℕ → ProbeBox t μ) : Prop where
  large : Tendsto (fun n => (b n).L) atTop atTop
  vanishes : Tendsto (fun n => (b n).h) atTop (𝓝 0)

theorem continuous_amplitude : Continuous amplitude := continuous_apply _

namespace Exhausts

variable {b : ℕ → ProbeBox t μ} (hb : Exhausts b)
include hb

theorem comp {u : ℕ → ℕ} (hu : Tendsto u atTop atTop) : Exhausts (b ∘ u) :=
  ⟨hb.large.comp hu,hb.vanishes.comp hu⟩

theorem minimizes (hw : Tendsto (fun n => (b n).state) atTop (𝓝 ω)) : Minimizes t μ ω := by
  constructor
  · refine averaged_limit (ψ:=fun n => (b n).ψ) hb.large (fun n => (b n).ground.unit) ?_
    simp only [fun n => average_eq_of_invariant _ _ (b n).uniform]
    exact hw
  intro η hη
  have he := (continuous_densityEnergy t μ).continuousAt.tendsto.comp hw
  have ha := Complex.continuous_re.continuousAt.tendsto.comp
    (continuous_amplitude.continuousAt.tendsto.comp hw)
  have h₀ := hb.vanishes.const_mul 2
  have h₁ := he.sub (h₀.mul ha)
  have h₂ := ((tendsto_const_nhds (x:=densityEnergy t μ η)).sub
    (h₀.mul_const (amplitude η).re)).add ((boundary_zero t).comp hb.large)
  have hl := le_of_tendsto_of_tendsto h₁ h₂ (Eventually.of_forall fun n => (b n).compare hη)
  simpa only [mul_zero,zero_mul,sub_zero,add_zero] using hl

theorem sublimit : ∃ ω : State, Minimizes t μ ω ∧ ∃ u : ℕ → ℕ, StrictMono u ∧
    Tendsto (fun n => (b (u n)).state) atTop (𝓝 ω) := by
  obtain ⟨ω,_,u,hu,hw⟩ := bounded_compact.tendsto_subseq
    (x:=fun n => (b n).state) (fun n => (b n).bound)
  exact ⟨ω,(hb.comp hu.tendsto_atTop).minimizes hw,u,hu,hw⟩

theorem local_limit {α : Type} [TopologicalSpace α] {F : ℝ × State → α} {a : α}
    (hc : Continuous F) (he : ∀ ω, Minimizes t μ ω → F (0,ω) = a) :
    Tendsto (fun n => F ((b n).h,(b n).state)) atTop (𝓝 a) := by
  apply tendsto_of_subseq_tendsto
  intro L hL
  obtain ⟨η,hη,u,hu,hw⟩ := (hb.comp hL).sublimit
  refine ⟨u,?_⟩
  rw [← he _ hη]
  exact hc.continuousAt.tendsto.comp
    ((hb.vanishes.comp (hL.comp hu.tendsto_atTop)).prodMk_nhds hw)

end Exhausts

end Exhaustion

section ResponseLimit

open Real Set

variable {t μ ν : ℝ} {ω : State} {b : ℕ → ProbeBox t μ}

namespace Exhausts

theorem axis (hb : Exhausts b) (ht : 0 < t) (hμ : μ ∈ band t)
    (h : Minimizes t μ ω) (k : Bool) :
    Tendsto (fun n => axisPair (b n).ψ k) atTop (𝓝 (G ω)) := by
  refine hb.local_limit (F:=fun z => (corr z.2 0 (step k)).re) (by unfold corr; fun_prop) ?_
  intro η hη
  change (corr η 0 (step k)).re = G ω
  rw [hη.isotropic ht hμ]
  exact congrArg Complex.re (neutral_agreement ht hμ η ω hη h _ (by rfl))

theorem moments (hb : Exhausts b) (ht : 0 < t) (hμ : μ ∈ band t) (h : Minimizes t μ ω)
    (k : Bool) {n : ℕ} (hn : Odd n) :
    Tendsto (fun i => ((b i).lines k).moment n) atTop
      (𝓝 (Interaction.probe (Interaction.field t μ 0) (Interaction.flux t k) n ω)) := by
  simp only [ProbeBox.lines,fun i => (b i).ground.current_moment (b i).uniform k hn]
  apply hb.local_limit (Interaction.continuous_probe t μ k n)
  intro η hη
  have he : Interaction.Same η ω := neutral_agreement ht hμ η ω hη h
  exact he.probe_eq (Interaction.field_neutral t μ) (Interaction.flux_neutral t k) n

theorem response_diff (hb : Exhausts b) {c : ℕ → ProbeBox t μ} (hc : Exhausts c)
    (ht : 0 < t) (hμ : μ ∈ band t) (hν : 0 < ν) (k : Bool) :
    Tendsto (fun i => ((b i).lines k).response ν - ((c i).lines k).response ν) atTop (𝓝 0) := by
  have hp := Interaction.B_pos t μ
  refine Lines.response_match (A:=fun i => (b i).lines k) (B:=fun i => (c i).lines k)
    ?_ ?_ hν (fun i => (b i).controlled k) (fun i => (c i).controlled k) ?_
  · positivity
  · positivity
  intro n hn
  have hw := chosen_min t μ
  simpa only [sub_self] using (hb.moments ht hμ hw k hn).sub (hc.moments ht hμ hw k hn)

theorem response_cauchy (hb : Exhausts b) (ht : 0 < t) (hμ : μ ∈ band t)
    (hν : 0 < ν) (k : Bool) :
    CauchySeq (fun i => ((b i).lines k).response ν) := by
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  have hp := Interaction.B_pos t μ
  have he : Tendsto (fun i : ℕ × ℕ =>
      ((b i.1).lines k).response ν - ((b i.2).lines k).response ν) atTop (𝓝 0) := by
    refine Lines.response_match (A:=fun i : ℕ × ℕ => (b i.1).lines k)
      (B:=fun i => (b i.2).lines k) ?_ ?_ hν (fun i => (b i.1).controlled k)
      (fun i => (b i.2).controlled k) ?_
    · positivity
    · positivity
    intro n hn
    have hh := hb.moments ht hμ (chosen_min t μ) k hn
    rw [← prod_atTop_atTop_eq]
    simpa only [sub_self,Function.comp_def] using
      (hh.comp (tendsto_fst (g:=atTop (α:=ℕ)))).sub (hh.comp tendsto_snd)
  simpa only [Real.dist_eq,abs_zero] using he.abs

end Exhausts

end ResponseLimit

section Selection

open Real Set

variable {t μ ν : ℝ} {ω : State}

/-- The same paramagnetic limit for every fixed axis and vanishing-field sequence. -/
def Common (t μ ν P : ℝ) : Prop :=
  ∀ (b : ℕ → ProbeBox t μ), Exhausts b → ∀ k,
    Tendsto (fun i => ((b i).lines k).response ν) atTop (𝓝 P)

theorem pure_exhausts (ht : 0 < t) {L : ℕ → ℕ} {ψ : ∀ i, Wave (Site (L i))}
    (hL : Tendsto L atTop atTop) (hg : ∀ i, Ground t μ (L i) (ψ i)) :
    Exhausts (fun i => ProbeBox.pure ht (hg i)) :=
  ⟨hL,tendsto_const_nhds⟩

theorem common_exists (ht : 0 < t) (hμ : μ ∈ band t) (hν : 0 < ν) :
    ∃ P, Common t μ ν P := by
  choose ψ hg using exists_ground t μ
  let b := fun i => ProbeBox.pure ht (hg i)
  have hb : Exhausts b := pure_exhausts ht tendsto_id hg
  obtain ⟨P,hp⟩ := cauchySeq_tendsto_of_complete (hb.response_cauchy ht hμ hν false)
  refine ⟨P,?_⟩
  intro c hc k
  have he : Tendsto (fun i => ((b i).lines k).response ν - ((b i).lines false).response ν)
      atTop (𝓝 0) := by
    have hx := Interaction.B_pos t μ
    refine Lines.response_match (A:=fun i => (b i).lines k) (B:=fun i => (b i).lines false)
      ?_ ?_ hν (fun i => (b i).controlled k) (fun i => (b i).controlled false) ?_
    · positivity
    · positivity
    intro n _
    have hh (i : ℕ) : ((b i).lines k).moment n = ((b i).lines false).moment n :=
      (hg i).equal_moments ht k n
    simp only [hh,sub_self]
    exact tendsto_const_nhds
  simpa only [zero_add,sub_add_cancel] using
    (hc.response_diff hb ht hμ hν k).add (he.add hp)

theorem common_function (ht : 0 < t) (hμ : μ ∈ band t) :
    ∃ f : ℝ → ℝ, ∀ ν, 0 < ν → Common t μ ν (f ν) := by
  have hv (ν : ℝ) : ∃ p, 0 < ν → Common t μ ν p := by
    by_cases hν : 0 < ν
    · obtain ⟨p,h⟩ := common_exists ht hμ hν
      exact ⟨p,fun _ => h⟩
    exact ⟨0,fun h => (hν h).elim⟩
  choose f hf using hv
  exact ⟨f,hf⟩

theorem Minimizes.select_box (hw : Minimizes t μ ω) (ht : 0 < t)
    {h : ℝ} (hh : 0 < h) (hu : h ≤ 1) (N : ℕ) :
    ∃ b : ProbeBox t μ, N ≤ b.L ∧ b.h = h ∧
      2*((amplitude ω).re - (amplitude b.state).re) ≤ b.h := by
  have he := ((box_pressure_limit t μ).sub_const (XY.pressure t μ)).add (boundary_zero t)
  rw [sub_self,zero_add] at he
  obtain ⟨L,hl,hL⟩ := ((he.eventually (gt_mem_nhds (sq_pos_of_pos hh))).and
    (eventually_ge_atTop N)).exists
  obtain ⟨E,ψ,hg,hi⟩ := uniform_field ht μ hh.le L
  let b : ProbeBox t μ := ⟨L,h,E,ψ,hg,hi,hh.le,hu⟩
  refine ⟨b,hL,rfl,?_⟩
  have hc := b.compare hw.1
  change boxPressure t μ L - XY.pressure t μ + 8*|t|/(L+3:ℝ) < h^2 at hl
  have h₀ : -boxPressure t μ L ≤ densityEnergy t μ b.state := hi.lower hg.unit _ _
  rw [hw.pressure,show b.h = h by rfl] at hc
  change 2*((amplitude ω).re - (amplitude b.state).re) ≤ h
  apply le_of_mul_le_mul_left _ hh
  linarith only [hl,h₀,hc]

theorem Minimizes.select (hw : Minimizes t μ ω) (ht : 0 < t) :
    ∃ b : ℕ → ProbeBox t μ, Exhausts b ∧
      ∀ n, 2*((amplitude ω).re-(amplitude (b n).state).re) ≤ (b n).h := by
  have hl (n : ℕ) := hw.select_box ht (h:=1/(n+1:ℝ)) (by positivity)
    ((div_le_one (by positivity)).mpr (by simp)) n
  choose b hb hh he using hl
  refine ⟨b,⟨tendsto_atTop_mono hb tendsto_id,?_⟩,he⟩
  simp_rw [hh]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

end Selection

section Stiffness

open Real Set

variable {t μ ν P Q : ℝ} {ω : State}

theorem pure_probe_exists (ht : 0 < t) (μ : ℝ) : ∃ b : ℕ → ProbeBox t μ, Exhausts b := by
  choose ψ hg using exists_ground t μ
  exact ⟨_,pure_exhausts ht tendsto_id hg⟩

namespace Common

theorem nonneg (h : Common t μ ν P) (ht : 0 < t) : 0 ≤ P := by
  obtain ⟨b,hb⟩ := pure_probe_exists ht μ
  exact ge_of_tendsto (h b hb false) (Eventually.of_forall fun i => Lines.nonneg _ _)

theorem antitone (h : Common t μ ν P) {v : ℝ} (k : Common t μ v Q)
    (ht : 0 < t) (hν : 0 < ν) (hv : ν ≤ v) : Q ≤ P := by
  obtain ⟨b,hb⟩ := pure_probe_exists ht μ
  exact le_of_tendsto_of_tendsto (k b hb false) (h b hb false)
    (Eventually.of_forall fun i => Lines.decreasing _ hν hv)

theorem comparison (hc : Common t μ ν P) (ht : 0 < t) (hμ : μ ∈ band t) (hν : 0 < ν)
    (h : Minimizes t μ ω) (d : ℝ) (hd : d ≤ 0) :
    P ≤ t*((1+d^2)*G ω+2*d*condensate ω) := by
  obtain ⟨η,hη,ha⟩ := (neutral_agreement ht hμ).real_order h (h.ordered ht hμ)
  obtain ⟨b,hb,hm⟩ := hη.1.select ht
  obtain ⟨ξ,_,u,hu,hξ⟩ := hb.sublimit
  have hs := hb.comp hu.tendsto_atTop
  have hx := continuous_amplitude.continuousAt.tendsto.comp hξ
  have hl : √(condensate ω) ≤ ‖amplitude ξ‖ := by
    have hy := ((Complex.continuous_re.continuousAt.tendsto.comp hx).const_sub
      (amplitude η).re).const_mul 2
    have hh := le_of_tendsto_of_tendsto hy hs.vanishes (Eventually.of_forall fun i => hm (u i))
    rw [ha,Complex.ofReal_re] at hh
    exact (by linarith : √(condensate ω) ≤ (amplitude ξ).re).trans (Complex.re_le_norm _)
  have hp := (pow_le_pow_left₀ (sqrt_nonneg _) hl 2)
  rw [sq_sqrt (h.ordered ht hμ).le] at hp
  have he := (((hs.axis ht hμ h false).const_mul (1+d^2)).add
    ((hx.norm.pow 2).const_mul (2*d))).const_mul t
  have hh := le_of_tendsto_of_tendsto (hc _ hs false) he (Eventually.of_forall
    fun i => (b (u i)).ground.response_le ht (b (u i)).range.1 (b (u i)).uniform hν false d)
  exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonpos_left hp (by linarith)) _) ht.le)

theorem stiffness (hc : Common t μ ν P) (ht : 0 < t) (hμ : μ ∈ band t) (hν : 0 < ν)
    (h : Minimizes t μ ω) :
    2*t*condensate ω^2/G ω ≤ 2*t*G ω - 2*P := by
  have hg := h.G_pos ht hμ
  have ho := h.ordered ht hμ
  have he := hc.comparison ht hμ hν h (-(condensate ω/G ω)) (by exact neg_nonpos.mpr (by positivity))
  calc
    _ = 2*t*G ω - 2*(t*((1+(-(condensate ω/G ω))^2)*G ω+
        2*(-(condensate ω/G ω))*condensate ω)) := by field_simp; ring
    _ ≤ _ := by linarith only [he]

end Common

end Stiffness

section Optical

open Real Set

variable {t μ ν P D E : ℝ} {ω : State} {k : Bool}

def BoxResponse (t μ : ℝ) (k : Bool) (ν Q : ℝ) :=
  ∀ ε, 0 < ε → ∀ᶠ L in atTop, ∀ ψ, Ground t μ L ψ → |kubo t μ k ν L ψ - Q| < ε

theorem BoxResponse.tendsto (h : BoxResponse t μ k ν P)
    {ψ : ∀ L, Wave (Site L)} (hg : ∀ L, Ground t μ L (ψ L)) :
    Tendsto (fun L => kubo t μ k ν L (ψ L)) atTop (𝓝 P) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [h ε he] with L hL
  rw [Real.dist_eq]
  exact hL _ (hg L)

theorem Optical.unique (h : Optical t μ k D) (e : Optical t μ k E) : D = E := by
  obtain ⟨f,hf,hd⟩ := h
  obtain ⟨g,hg,he⟩ := e
  choose ψ hψ using exists_ground t μ
  have hfg : f =ᶠ[𝓝[>] 0] g := by
    filter_upwards [self_mem_nhdsWithin] with ν hν
    exact tendsto_nhds_unique (BoxResponse.tendsto (hf ν hν) hψ)
      (BoxResponse.tendsto (hg ν hν) hψ)
  exact tendsto_nhds_unique (hd.congr' hfg) he

theorem Optical.drude_eq (h : Optical t μ k D) : drude t μ k = D := by
  have he : {x | Optical t μ k x} = {D} := by
    ext x
    exact ⟨fun e => Optical.unique e h,fun e => (show x = D from e).symm ▸ h⟩
  rw [drude,he,csInf_singleton]

theorem Optical.iff_eq (h : Optical t μ k D) (x : ℝ) :
    Optical t μ k x ↔ x = drude t μ k := by
  rw [h.drude_eq]
  exact ⟨fun e => e.unique h,fun e => e.symm ▸ h⟩

theorem Common.kubo_limit (hc : Common t μ ν P) (ht : 0 < t) (hμ : μ ∈ band t)
    (hν : 0 < ν) (h : Minimizes t μ ω) (k : Bool) :
    BoxResponse t μ k ν (2*t*G ω - 2*P) := by
  intro ε he
  by_contra hh
  rw [not_eventually] at hh
  obtain ⟨L,hL,hf⟩ := exists_seq_forall_of_frequently hh
  push Not at hf
  choose ψ hψ hn using hf
  have hb := pure_exhausts ht hL hψ
  have ha := ((hb.axis ht hμ h false).const_mul (2*t)).sub ((hc _ hb k).const_mul 2)
  obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp ha ε he).exists
  rw [Real.dist_eq] at hi
  have hu := hn i
  rw [(hψ i).kubo_eq ht hν] at hu
  exact (not_lt.mpr hu) hi

theorem right_limit {f : ℝ → ℝ} {A : ℝ} (hm : MonotoneOn f (Ioi 0))
    (hl : ∀ x, 0 < x → A ≤ f x) :
    ∃ D, Tendsto f (𝓝[>] 0) (𝓝 D) ∧ A ≤ D := by
  let S := f '' Ioi 0
  have he : S.Nonempty := ⟨f 1,1,zero_lt_one,rfl⟩
  have hb : ∀ y ∈ S, A ≤ y := by rintro _ ⟨x,hx,rfl⟩; exact hl x hx
  refine ⟨sInf S,tendsto_order.mpr ⟨?_,?_⟩,le_csInf he hb⟩
  · intro y hy
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact hy.trans_le (csInf_le ⟨A,hb⟩ ⟨x,hx,rfl⟩)
  intro y hy
  obtain ⟨_,⟨x,hx,rfl⟩,hl⟩ := exists_lt_of_csInf_lt he hy
  filter_upwards [Ioc_mem_nhdsGT hx] with z hz
  exact (hm hz.1 hx hz.2).trans_lt hl

theorem Minimizes.optical (h : Minimizes t μ ω) (ht : 0 < t) (hμ : μ ∈ band t) :
    ∃ D, (∀ k, Optical t μ k D) ∧ 2*t*condensate ω^2/G ω ≤ D ∧ D ≤ 2*t*G ω := by
  obtain ⟨P,hp⟩ := common_function ht hμ
  let f := fun ν => 2*t*G ω-2*P ν
  have hm : MonotoneOn f (Ioi 0) := by
    intro u hu v hv he
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left
      ((hp u hu).antitone (hp v hv) ht hu he) (by norm_num)) _
  obtain ⟨D,hd,hl⟩ := right_limit hm (fun x hx => (hp x hx).stiffness ht hμ hx h)
  refine ⟨D,fun k => ⟨f,fun ν hν => (hp ν hν).kubo_limit ht hμ hν h k,hd⟩,hl,?_⟩
  apply le_of_tendsto hd
  filter_upwards [self_mem_nhdsWithin] with ν hν
  exact sub_le_self _ (mul_nonneg (by norm_num) ((hp ν hν).nonneg ht))

end Optical

section Drude

open Real Set

variable {t μ : ℝ} {ω : State}

theorem Minimizes.drude_bounds (h : Minimizes t μ ω) (ht : 0 < t) (hμ : μ ∈ band t)
    (a : Bool) :
    2*t*condensate ω^2/G ω ≤ drude t μ a ∧ drude t μ a ≤ 2*t*G ω := by
  obtain ⟨D,hD,hb⟩ := h.optical ht hμ
  rwa [(hD a).drude_eq]

theorem Minimizes.strict_weight (h : Minimizes t μ ω) (ht : 0 < t) (hμ : μ ∈ band t) :
    2*t*minority ω/5000^2 < 2*t*condensate ω^2/G ω := by
  have hr := (interior_density ht hμ h).2.2
  have hg := h.G_pos ht hμ
  have hc := pow_lt_pow_left₀ (h.bec ht hμ) (by positivity) (by decide : (2:ℕ) ≠ 0)
  rw [lt_div_iff₀ hg]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (G_le_minority h.1) (by positivity))
  rw [show 2*t*minority ω/5000^2*minority ω = 2*t*(minority ω/5000)^2 by ring]
  exact mul_lt_mul_of_pos_left hc (by positivity)

theorem Minimizes.drude (h : Minimizes t μ ω) (ht : 0 < t) (hμ : μ ∈ band t) :
    XY.drude t μ false = XY.drude t μ true ∧ 0 < G ω ∧ G ω ≤ minority ω ∧
    ∀ a, (∀ D, Optical t μ a D ↔ D = XY.drude t μ a) ∧
      0 < 2 * t * minority ω / 5000 ^ 2 ∧
      2 * t * minority ω / 5000 ^ 2 < 2 * t * condensate ω ^ 2 / G ω ∧
      2 * t * condensate ω ^ 2 / G ω ≤ XY.drude t μ a ∧ XY.drude t μ a ≤ 2 * t * G ω := by
  obtain ⟨D,hD,_⟩ := h.optical ht hμ
  have hr := (interior_density ht hμ h).2.2
  exact ⟨(hD false).drude_eq.trans (hD true).drude_eq.symm,h.G_pos ht hμ,G_le_minority h.1,
    fun a => ⟨(hD a).iff_eq,by positivity,h.strict_weight ht hμ,h.drude_bounds ht hμ a⟩⟩

end Drude

end XY

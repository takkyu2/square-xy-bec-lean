module

public import XY.Paths

/-!
# Removal of the mobility condition and control of the odd sector
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY

section Single

open Tile

variable {X Y : Type} [Fintype X] [Fintype Y] {r g : Table Layers} {u : ℕ → ℕ}
  {t μ : ℝ} {f : X ↪ Cell} {a b : Row X}

def single (x : X) : Unit ↪ X := ⟨fun _ => x,fun _ _ _ => rfl⟩

def mono (i : Tile) : Row Unit := fun _ => i

def Silent (g : Table Layers) := ∀ x, modAmp g (single x) (mono s) (mono c) = 0

theorem modAmp_refine (hg : Valid g) (j : X ↪ Y) (k : Y ↪ Cell) (a b : Row X) :
    modAmp g (j.trans k) a b =
      ∑ σ, if σ ∘ j = a then modAmp g k σ (patch j σ b) else 0 := by
  rw [modAmp,← both_trans,← pull_comp,panel_pull (hg.rep _),Complex.re_sum]
  exact Finset.sum_congr rfl fun σ _ => by split <;> rfl

theorem localAmp_refine (hr : Valid r) (j : X ↪ Y) (k : Y ↪ Cell) (a b : Row X) :
    (localAmp r (j.trans k) a b).re =
      ∑ σ, if σ ∘ j = a then (localAmp r k σ (patch j σ b)).re else 0 := by
  rw [localAmp,← face_pull hr,panel_pull (ensemble_family (face_ensemble hr _)),Complex.re_sum]
  exact Finset.sum_congr rfl fun σ _ => by split <;> rfl

omit [Fintype X] [Fintype Y] in
theorem mobile_patch {j : X ↪ Y} {σ : Row Y} (ha : Mobile a) : Mobile (patch j σ a) := by
  obtain ⟨x,hx⟩ := ha
  exact ⟨j x,by rwa [patch_in]⟩

theorem parity_cases (a : Row X) : parity a = 1 ∨ parity a = -1 :=
  sq_eq_one_iff.mp (by rw [sq,parity_sq])

theorem parity_site (h : parity a ≠ 1) : ∃ x, a x = s := by
  by_contra! he
  exact h (Finset.prod_eq_one fun i _ => by simp [signS,he])

theorem Polar.single_zero (hg : Polar r g u) (hs : Silent g)
    (f : X ↪ Cell) (a : Row X) (x : X) (hx : a x = s) :
    modAmp g f a (patch (single x) a (mono c)) = 0 := by
  have he : modAmp g ((single x).trans f) (mono s) (mono c) = 0 := hs (f x)
  rw [modAmp_refine hg.target.1] at he
  have ha : a ∘ single x = mono s := funext fun _ => hx
  have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun σ _ => by
    split
    · exact hg.nonneg _ _ _
    · exact le_rfl)).mp he a (Finset.mem_univ _)
  rwa [ite_eq_left ha] at hh

theorem remove_s (ha : Mobile a) {x : X} (hx : a x = s) :
    Mobile (patch (single x) a (mono c)) ∧
    totalN (patch (single x) a (mono c)) = totalN a ∧
    parity (patch (single x) a (mono c)) ≠ parity a := by
  have he : a ∘ single x = mono s := funext fun _ => hx
  refine ⟨?_,patch_count he (by simp [totalN,mono,tileN]),?_⟩
  · obtain ⟨y,hy⟩ := ha
    have hn : y ∉ Set.range (single x) := by
      rintro ⟨i,rfl⟩
      change Blank (a x) at hy
      simp [hx,Blank] at hy
    exact ⟨y,by rwa [patch_out _ _ hn]⟩
  · rw [Ne,patch_parity he]
    norm_num [parity,mono,signS]

theorem Polar.mobile_odd_left (hg : Polar r g u) (ht : 0 < t) (hr : Joint t μ r)
    (hs : Silent g) [DecidableEq X] {n : ℕ} (A : Axes n f) (ha : Mobile a) (hb : Mobile b)
    (hn : totalN a = totalN b) (hp : parity a ≠ parity b) (h : parity a ≠ 1) :
    modAmp g f a b = 0 := by
  obtain ⟨x,hx⟩ := parity_site h
  obtain ⟨he,hy,hz⟩ := remove_s ha hx
  have hq : parity b = parity (patch (single x) a (mono c)) := by
    have h₁ := (parity_cases a).resolve_left h
    have h₂ := (parity_cases b).resolve_right (fun e => hp (h₁.trans e.symm))
    have h₃ := (parity_cases (patch (single x) a (mono c))).resolve_right
      (fun e => hz (e.trans h₁.symm))
    exact h₂.trans h₃.symm
  exact hg.pair_zero ht hr (.refl a) (A.connect hb he (hn.symm.trans hy.symm) hq)
    (hg.single_zero hs f a x hx)

theorem Polar.mobile_odd (hg : Polar r g u) (ht : 0 < t) (hr : Joint t μ r)
    (hs : Silent g) [DecidableEq X] {n : ℕ} (A : Axes n f) (ha : Mobile a) (hb : Mobile b)
    (hn : totalN a = totalN b) (hp : parity a ≠ parity b) : modAmp g f a b = 0 := by
  by_cases h : parity a = 1
  · rw [hg.symm]
    exact hg.mobile_odd_left ht hr hs A hb ha hn.symm hp.symm (by rw [← h]; exact hp.symm)
  · exact hg.mobile_odd_left ht hr hs A ha hb hn hp h

end Single

section Residual

variable {X Y : Type} [Fintype X] [Fintype Y] {t μ : ℝ} {r g : Table Layers}
  {u : ℕ → ℕ} {f : X ↪ Cell} {a b : Row X} {even : Bool} {M : ℝ}

def Sector (even : Bool) (a b : Row X) :=
  totalN a = totalN b ∧ (parity a = parity b ↔ even = true)

def residual (r g : Table Layers) (even : Bool) (f : X ↪ Cell) (a b : Row X) :=
  modAmp g f a b - if even then (localAmp r f a b).re else 0

def ResidualBound (r g : Table Layers) (even : Bool) (M : ℝ) :=
  ∀ {X : Type} [Fintype X] (f : X ↪ Cell) (a b : Row X), Sector even a b →
    residual r g even f a b ≤ M * (law (face r f) a + law (face r f) b)

theorem Sector.patch {σ : Row Y} {j : X ↪ Y} (h : Sector even a b) (he : σ ∘ j = a) :
    Sector even σ (XY.patch j σ b) := by
  exact ⟨(patch_count he h.1).symm,eq_comm.trans ((patch_parity he).trans h.2)⟩

theorem Polar.residual_nonneg (hg : Polar r g u) (even : Bool) (f : X ↪ Cell) (a b : Row X) :
    0 ≤ residual r g even f a b := by
  rw [residual,sub_nonneg]
  split
  · exact (Complex.re_le_norm _).trans (hg.dominates _ _ _)
  · exact hg.nonneg _ _ _

theorem Polar.bound_one (hg : Polar r g u) (even : Bool) : ResidualBound r g even 1 := by
  intro X _ f a b _
  have hm := hg.target.1 _ (both f)
  have hb : modAmp g f a b ≤ (law (face r f) a + law (face r f) b)/2 := by
    rw [← hg.diag,← hg.diag]
    exact (Complex.re_le_norm _).trans ((panel_bound (ensemble_family hm) a b).trans
      (affinityAt_le (prob_law hm) _ _))
  have hl := (abs_le.mp ((Complex.abs_re_le_norm _).trans (hg.dominates f a b))).1
  unfold residual
  split <;> linarith [hg.nonneg f a b]

theorem Polar.refine_sum (hg : Polar r g u) (even : Bool) (j : X ↪ Y) (k : Y ↪ Cell)
    (a b : Row X) :
    residual r g even (j.trans k) a b =
      pick j a (fun σ => residual r g even k σ (patch j σ b)) := by
  rw [residual,modAmp_refine hg.target.1,localAmp_refine hg.source.1,pick]
  cases even
  · simp only [Bool.false_eq_true,ite_false,sub_zero]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split <;> simp [residual]
  · simp only [ite_true,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split <;> simp [residual]

theorem Polar.mobile (hg : Polar r g u) (ht : 0 < t) (hr : Joint t μ r)
    (hs : even = false → Silent g) (f : X ↪ Cell) (ha : Mobile a) (hb : Mobile b)
    (he : Sector even a b) : residual r g even f a b = 0 := by
  obtain ⟨n,j,rfl⟩ := grid_contains f
  rw [hg.refine_sum]
  apply Finset.sum_eq_zero
  intro σ _
  split
  · rename_i h
    have hs' := he.patch h
    have hm : Mobile σ := by
      have hh : Mobile (patch j σ (σ ∘ j)) := mobile_patch (h.symm ▸ ha)
      rwa [patch_id] at hh
    unfold residual
    cases even
    · have hp : parity σ ≠ parity (patch j σ b) := fun h => Bool.false_ne_true (hs'.2.mp h)
      simp [hg.mobile_odd ht hr (hs rfl) (gridAxes n) hm (mobile_patch hb) hs'.1 hp]
    · have hl := (gridAxes n).connect hm (mobile_patch hb) hs'.1 (hs'.2.mpr rfl)
      simp [hg.linked ht hr hl]
  · rfl

end Residual

section Events

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] {r : Table Layers}

theorem block_sums {ι : Type} [Fintype ι] (L : ℕ) (F : Site L → ι → ℂ) :
    block L (fun z => ∑ i, F z i) = ∑ i, block L (fun z => F z i) := by
  simp only [block,Finset.smul_sum]
  rw [Finset.sum_comm]

theorem sample_sums {ι : Type} [Fintype ι] (L : ℕ) (F : Cell → ι → ℂ) :
    sample L (fun z => ∑ i, F z i) = ∑ i, sample L (fun z => F z i) := by
  simp only [sample,block_sums]

def twoPoint (r : Table Layers) (f : X ↪ Layers) (A : Op X) (g : Y ↪ Layers) (B : Op Y)
    (z : Cell) : ℂ :=
  ∑ i, ∑ j, A i j * ∑ k, ∑ l, B k l *
    r (relabel f (matrixWord i j) ++ layers.word z (relabel g (matrixWord k l)))

theorem twoPoint_limit (hr : ErgodicTable layers r) (f : X ↪ Layers) (A : Op X)
    (g : Y ↪ Layers) (B : Op Y) :
    Tendsto (fun L => sample L (twoPoint r f A g B)) atTop
      (𝓝 (moment (pull f r) A * moment (pull g r) B)) := by
  unfold twoPoint moment
  simp only [sample_sums,sample_mul,Finset.sum_mul,pull_apply]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  rw [mul_assoc]
  apply Tendsto.const_mul
  rw [Finset.mul_sum]
  refine tendsto_finsetSum _ fun k _ => ?_
  rw [Finset.mul_sum]
  refine tendsto_finsetSum _ fun l _ => ?_
  rw [mul_left_comm]
  exact (hr.cluster _ _).const_mul _

theorem twoPoint_eval (hr : Valid r) (f : X ↪ Z) (g : Y ↪ Z)
    (j : Z ↪ Layers) (g' : Y ↪ Layers) (z : Cell) (hz : ⇑j ∘ g = layers.τ z ∘ g')
    (A : Op X) (B : Op Y) :
    twoPoint r (f.trans j) A g' B z =
    moment (pull j r) (extendOp f A * extendOp g B) := by
  have hm : Rep (pull j r) := hr.rep j
  conv_rhs => rw [matrix_expansion A,matrix_expansion B]
  simp only [extend_sum,extend_smul,extend_word,Finset.sum_mul,smul_mul_assoc,moment_sum,
    moment_smul]
  simp only [Finset.mul_sum,mul_smul_comm,moment_sum,moment_smul,← wordOp_append,hm.word]
  simp only [twoPoint,Finset.mul_sum,pull_apply,relabel_append,relabel_comp,hz,Shifts.word]
  rfl

def jointEvent (r : Table Layers) (f : X ↪ Cell) (a : Row X) (i : Tile) :=
  twoPoint r (both f) (unfoldOp (rowUnit a a)) (both (single (0 : Cell)))
    (unfoldOp (rowUnit (mono i) (mono i)))

theorem face_diag (hr : Valid r) (f : X ↪ Cell) (a : Row X) :
    moment (pull (both f) r) (unfoldOp (rowUnit a a)) = (law (face r f) a : ℂ) := by
  rw [law_complex (ensemble_family (face_ensemble hr _)),
    panel_moment (ensemble_family (face_ensemble hr _)),face,folded_moment]

def chance (r : Table Layers) (i : Tile) := law (face r (single 0)) (mono i)

theorem jointEvent_limit (hr : ErgodicTable layers r) (f : X ↪ Cell) (a : Row X) (i : Tile) :
    Tendsto (fun L => sample L (jointEvent r f a i)) atTop
      (𝓝 ((law (face r f) a : ℂ) * chance r i)) := by
  unfold jointEvent chance
  rw [← face_diag hr.1.1,← face_diag hr.1.1]
  exact twoPoint_limit hr _ _ _ _

end Events

section Indicator

variable {X Y : Type} [Fintype X] [Fintype Y] {r : Table Layers}

theorem row_product (f : X ↪ Y) (x : Y) (a : Row X) (i : Tile) :
    embeddedUnit f a a * embeddedUnit (single x) (mono i) (mono i) =
    rowDiag (fun σ => if σ ∘ f = a then if σ x = i then 1 else 0 else 0) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext α
  obtain ⟨σ,rfl⟩ := (bits Y).surjective α
  rw [diag_act,← Matrix.mulVec_mulVec,embedded_action]
  have he : σ ∘ single x = mono i ↔ σ x = i :=
    ⟨fun h => congrFun h (),fun h => funext fun _ => h⟩
  by_cases ha : σ ∘ f = a
  · rw [ite_eq_left ha,← ha,patch_id,embedded_action]
    by_cases hx : σ x = i
    · rw [ite_eq_left (he.mpr hx),← he.mpr hx,patch_id]
      simp [hx]
    · simp [he,hx]
  simp [ha]

theorem jointEvent_eq (hr : Valid r) (j : X ↪ Y) (k : Y ↪ Cell) (x : Y) (a : Row X) (i : Tile) :
    jointEvent r (j.trans k) a i (k x) =
      moment (face r k) (embeddedUnit j a a * embeddedUnit (single x) (mono i) (mono i)) := by
  have he : ⇑(both k) ∘ both (single x) = layers.τ (k x) ∘ both (single 0) := by
    funext v
    change (k x,v.2) = (k x + 0,v.2)
    rw [add_zero]
  rw [jointEvent,← both_trans,twoPoint_eval hr _ _ _ _ _ he,face,folded_moment]
  have hm : ∀ A B : Op (Y × Bool), unfoldOp (A*B) = unfoldOp A * unfoldOp B :=
    (mixers_unit Y).adj.act_mul
  rw [hm,embeddedUnit,embeddedUnit,unfold_extend,unfold_extend]

def omitLetter (p : Row Y → ℝ) (x : Y) (i : Tile) (σ : Row Y) := if σ x = i then 0 else p σ

theorem jointEvent_pick (hr : Valid r) (j : X ↪ Y) (k : Y ↪ Cell) (x : Y) (a : Row X) (i : Tile) :
    pick j a (omitLetter (law (face r k)) x i) =
      law (face r (j.trans k)) a - (jointEvent r (j.trans k) a i (k x)).re := by
  have hm : Rep (face r k) := ensemble_family (face_ensemble hr _)
  rw [jointEvent_eq hr,row_product,diag_moment hm,Complex.re_sum,
    ← face_pull hr,law_pull hm,← Finset.sum_sub_distrib,pick]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases ha : σ ∘ j = a <;> by_cases hx : σ x = i <;> simp [ha,hx,omitLetter]

def appendSite (f : X ↪ Cell) (z : Cell) (hz : z ∉ Set.range f) : Option X ↪ Cell where
  toFun := fun v => Option.elim v z f
  inj' := by
    rintro (_|x) (_|y) h
    · rfl
    · exact False.elim (hz ⟨y,h.symm⟩)
    · exact False.elim (hz ⟨x,h⟩)
    · exact congrArg some (f.injective h)

def someSite (X : Type) : X ↪ Option X := ⟨some,fun _ _ h => Option.some.inj h⟩

omit [Fintype X] in
theorem far_site (f : X ↪ Cell) (z : Cell) (hz : z ∉ Set.range f) :
    (someSite X).trans (appendSite f z hz) = f := by ext : 1; rfl

end Indicator

section Shrink

variable {X Y : Type} [Fintype X] [Fintype Y] {r g : Table Layers}
  {t μ M : ℝ} {u : ℕ → ℕ} {even : Bool} {i : Tile} {a b : Row X}

theorem ResidualBound.remove (h : ResidualBound r g even M)
    (hg : Polar r g u) (ht : 0 < t) (hr : Joint t μ r) (hs : even = false → Silent g)
    (hi : Blank i) (j : X ↪ Y) (k : Y ↪ Cell) {x : Y} (hx : x ∉ Set.range j)
    (he : Sector even a b) :
    residual r g even (j.trans k) a b ≤ M *
      ((law (face r (j.trans k)) a - (jointEvent r (j.trans k) a i (k x)).re) +
       (law (face r (j.trans k)) b - (jointEvent r (j.trans k) b i (k x)).re)) := by
  rw [hg.refine_sum,← jointEvent_pick hr.1.1,← jointEvent_pick hr.1.1,
    pick_interchange j a b (omitLetter _ x i),pick,pick,pick,← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ => ?_
  by_cases ha : σ ∘ j = a
  · simp only [ha,ite_true]
    rw [interchange_of_eq _ _ _ ha]
    have hsec := he.patch ha
    have hx' := patch_out σ b hx
    by_cases hxi : σ x = i
    · have h₁ : Mobile σ := ⟨x,hxi.symm ▸ hi⟩
      have h₂ : Mobile (patch j σ b) := ⟨x,by rwa [hx',hxi]⟩
      simp [hg.mobile ht hr hs k h₁ h₂ hsec,omitLetter,hx',hxi]
    simp only [omitLetter,hx',hxi,ite_false]
    exact h k σ _ hsec
  simp [ha]

theorem ResidualBound.far (h : ResidualBound r g even M)
    (hg : Polar r g u) (ht : 0 < t) (hr : Joint t μ r) (hs : even = false → Silent g)
    (hi : Blank i) (f : X ↪ Cell) (z : Cell) (hz : z ∉ Set.range f) (he : Sector even a b) :
    residual r g even f a b ≤ M *
      (law (face r f) a + law (face r f) b - (jointEvent r f a i z + jointEvent r f b i z).re) := by
  have hh := h.remove hg ht hr hs hi (someSite X) (appendSite f z hz)
    (x := none) (by rintro ⟨j,hj⟩; cases hj) he
  rw [far_site] at hh
  change residual r g even f a b ≤ M *
    ((law (face r f) a - (jointEvent r f a i z).re) +
      (law (face r f) b - (jointEvent r f b i z).re)) at hh
  rw [Complex.add_re]
  linarith only [hh]

theorem sample_real_mul (L : ℕ) (a : ℝ) (v : Cell → ℝ) :
    sample L (fun z => a * v z) = a * sample L v := by
  simp only [sample,block,smul_eq_mul,Finset.mul_sum,mul_left_comm a]

theorem sample_ceiling {v : Cell → ℂ} {b : ℂ} {D M S : ℝ}
    (ht : Tendsto (fun L => sample L v) atTop (𝓝 b))
    (h : ∀ᶠ z in cofinite, D ≤ M * (S - (v z).re)) (h₀ : D ≤ M * S) :
    D ≤ M * (S - b.re) := by
  let v' := fun z => if D ≤ M * (S - (v z).re) then v z else 0
  have he : v' =ᶠ[cofinite] v := h.mono fun _ hz => ite_eq_left hz
  have hv : Tendsto (fun L => sample L v') atTop (𝓝 b) := by
    simpa using (sample_change he).add ht
  refine ge_of_tendsto ((tendsto_const_nhds (x := S)).sub (re_limit hv) |>.const_mul M)
    (Eventually.of_forall ?_)
  intro L
  have hf (z : Cell) : D ≤ M * (S - (v' z).re) := by
    unfold v'
    split
    · assumption
    · simpa using h₀
  have hh := sample_le L hf
  rwa [sample_const,sample_real_mul,sample_sub,sample_const,← sample_re] at hh

theorem ResidualBound.shrink (h : ResidualBound r g even M)
    (hg : Polar r g u) (ht : 0 < t) (hr : Joint t μ r) (hs : even = false → Silent g)
    (her : ErgodicTable layers r) (hi : Blank i) : ResidualBound r g even (M * (1-chance r i)) := by
  intro X _ f a b he
  have hv := (jointEvent_limit her f a i).add (jointEvent_limit her f b i)
  simp only [← sample_add] at hv
  have hh : ∀ᶠ z in cofinite, z ∉ Set.range f := by
    change ((Set.range f)ᶜ)ᶜ.Finite
    rw [compl_compl]
    exact Set.finite_range f
  have hf := sample_ceiling hv (hh.mono fun z hz => h.far hg ht hr hs hi f z hz he) (h f a b he)
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hf
  linarith only [hf]

theorem chance_le (hr : Valid r) (i : Tile) : chance r i ≤ 1 :=
  (Complex.re_le_norm _).trans (ensemble_bound (face_ensemble hr (single 0)) _)

theorem Polar.residual_zero (hg : Polar r g u) (ht : 0 < t) (hr : Joint t μ r)
    (hs : even = false → Silent g) (her : ErgodicTable layers r) (hi : Blank i)
    (hp : 0 < chance r i) (f : X ↪ Cell) (he : Sector even a b) : residual r g even f a b = 0 := by
  have hb (n : ℕ) : ResidualBound r g even ((1 - chance r i)^n) := by
    induction n with
    | zero => rw [pow_zero]; exact hg.bound_one even
    | succ n ih => rw [pow_succ]; exact ih.shrink hg ht hr hs her hi
  have hz := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr (chance_le hr.1.1 i))
    (sub_lt_self (1:ℝ) hp)
  have hl := hz.mul_const (law (face r f) a + law (face r f) b)
  rw [zero_mul] at hl
  exact le_antisymm (ge_of_tendsto hl (Eventually.of_forall fun n => hb n f a b he))
    (hg.residual_nonneg _ _ _ _)

end Shrink

section Sectors

open Tile

variable {X : Type} [Fintype X] {t μ : ℝ} {r g : Table Layers} {u : ℕ → ℕ} {ω : State}

theorem site_chance (hr : Stationary layers r) (x : Cell) (i : Tile) :
    law (face r (single x)) (mono i) = chance r i := by
  have he : moveFrame (single 0) x = single x := by
    ext j : 1
    exact add_zero _
  rw [← he,face_shift hr]
  rfl

theorem pattern_le (hr : Stationary layers r) (f : X ↪ Cell) (a : Row X) (x : X) :
    law (face r f) a ≤ chance r (a x) := by
  have hm : Rep (face r f) := ensemble_family (face_ensemble hr.1 f)
  rw [← site_chance hr (f x),show single (f x) = (single x).trans f by rfl,← face_pull hr.1,
    law_pull hm]
  refine le_trans ?_ (Finset.single_le_sum (fun σ _ => by split; exact law_nonneg hm _; exact le_rfl)
    (Finset.mem_univ a))
  rw [ite_eq_left (show a ∘ single x = mono (a x) from rfl)]

theorem move_mobile (v : Move) : Mobile (headPair v) ∨ Mobile (tailPair v) := by
  rcases v with ⟨a,b,c⟩
  cases b
  · cases c
    · exact Or.inl ⟨true,Or.inl rfl⟩
    · exact Or.inr ⟨false,Or.inl rfl⟩
  · exact Or.inl ⟨false,Or.inr rfl⟩

theorem kinetic_moves (hr : Valid r) (f : Bool ↪ Cell) :
    ∑ b, (corr (marginal r b) (f false) (f true)).re =
    ∑ v, (localAmp r f (headPair v) (tailPair v)).re := by
  have hm : Rep (face r f) := ensemble_family (face_ensemble hr f)
  have he := (layer_conduct (face r f) false true).trans
    (conduct_moment hm (Function.Embedding.refl Bool))
  have hφ : physical (face r f) = pull (both f) r := physical_folded (hr.rep _)
  simp only [hφ,jump,face_pull hr] at he
  exact he

theorem kinetic_pos (ht : 0 < t) (hμ : μ ∈ band t) (h : Minimizes t μ ω) :
    0 < ∑ a, (corr ω 0 (step a)).re := by
  obtain ⟨hp,hp'⟩ := pressure_lower ht hμ
  obtain ⟨hρ,hρ',_⟩ := interior_density ht hμ h
  have he := h.pressure
  rw [densityEnergy] at he
  have hl : μ * rho ω < pressure t μ := by
    rcases le_total μ 0 with h | h
    · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg h hρ.le) hp
    · exact lt_of_le_of_lt (mul_le_of_le_one_right h hρ'.le) hp'
  exact pos_of_mul_pos_right (a := 2 * t) (by linarith) (by positivity)

theorem Joint.blank (h : Joint t μ r) (ht : 0 < t) (hμ : μ ∈ band t) :
    ∃ i, Blank i ∧ 0 < chance r i := by
  by_contra! he
  have hz {a : Row Bool} (f : Bool ↪ Cell) (ha : Mobile a) : law (face r f) a = 0 := by
    obtain ⟨x,hx⟩ := ha
    exact le_antisymm ((pattern_le h.1 f a x).trans (he (a x) hx))
      (law_nonneg (ensemble_family (face_ensemble h.1.1 f)) a)
  have hs (f : Bool ↪ Cell) (v : Move) :
      (localAmp r f (headPair v) (tailPair v)).re = 0 := by
    have hb := panel_bound (ensemble_family (face_ensemble h.1.1 f)) (headPair v) (tailPair v)
    rcases move_mobile v with hh | hh <;> simp [hz f hh] at hb <;> simp [localAmp,hb]
  have hh (a : Bool) : ∑ b, (corr (marginal r b) 0 (step a)).re = 0 :=
    (kinetic_moves h.1.1 (pairEmb (step_ne a))).trans (Finset.sum_eq_zero fun v _ => hs _ v)
  have hp := Finset.sum_pos (s := Finset.univ)
    (fun b _ => kinetic_pos ht hμ (h.2 b)) Finset.univ_nonempty
  rw [Finset.sum_comm] at hp
  rw [Finset.sum_eq_zero (fun a _ => hh a)] at hp
  exact lt_irrefl _ hp

theorem Polar.even (hg : Polar r g u) (ht : 0 < t) (hμ : μ ∈ band t) (hr : Joint t μ r)
    (her : ErgodicTable layers r) (f : X ↪ Cell) (a b : Row X)
    (hn : totalN a = totalN b) (hp : parity a = parity b) :
    modAmp g f a b = (localAmp r f a b).re := by
  obtain ⟨i,hi,hc⟩ := hr.blank ht hμ
  have he := hg.residual_zero (even := true) ht hr (by simp) her hi hc f
    (a := a) (b := b) ⟨hn,by simp [hp]⟩
  simpa [residual,sub_eq_zero] using he

theorem Polar.odd (hg : Polar r g u) (ht : 0 < t) (hμ : μ ∈ band t) (hr : Joint t μ r)
    (her : ErgodicTable layers r) (hs : Silent g) (f : X ↪ Cell) (a b : Row X)
    (hn : totalN a = totalN b) (hp : parity a ≠ parity b) : localAmp r f a b = 0 := by
  obtain ⟨i,hi,hc⟩ := hr.blank ht hμ
  have he := hg.residual_zero (even := false) ht hr (fun _ => hs) her hi hc f
    (a := a) (b := b) ⟨hn,by simp [hp]⟩
  simp [residual] at he
  exact norm_le_zero_iff.mp ((hg.dominates f a b).trans_eq he)

end Sectors

section Flux

open Tile

variable {X : Type} [Fintype X] {t μ : ℝ} {r g : Table Layers} {u : ℕ → ℕ}
  {m : Table (X × Bool)}

theorem single_unit (x : X) (a b : Tile) :
    onSite x (ket a b) = embeddedUnit (single x) (mono a) (mono b) := by
  classical
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext α
  obtain ⟨σ,rfl⟩ := (bits X).surjective α
  have hf : σ ∘ single x = mono a ↔ σ x = a :=
    ⟨fun h => congrFun h (),fun h => funext fun _ => h⟩
  have hp : patch (single x) σ (mono b) = Function.update σ x b := by
    funext i
    by_cases hi : i = x
    · rw [hi,Function.update_self]; exact patch_in (single x) σ (mono b) ()
    rw [Function.update_of_ne hi,patch_out _ _ (show i ∉ Set.range (single x) from
      fun ⟨_,h⟩ => hi h.symm)]
  simp only [site_action,embedded_action,hf,hp]

theorem single_moment (hm : Rep m) (x : X) (a b : Tile) :
    moment m (onSite x (ket a b)) = panel (pull (both (single x)) m) (mono a) (mono b) := by
  rw [single_unit,embeddedUnit,hm.embed,panel_moment (hm.pulled _)]

def flux (x : X) : Op (X × Bool) := onSite x exchangeI

theorem flux_parts (x : X) : flux x = onSite x (ket c s) + onSite x (ket s c) :=
  extend_add _ _ _

theorem flux_square (x : X) : flux x * flux x = onSite x (ket c c) + onSite x (ket s s) := by
  have he : exchangeI * exchangeI = ket c c + ket s s := by
    simp [exchangeI,add_mul,mul_add,ket_mul,add_comm]
  rw [flux,onSite,← extend_mul,he,extend_add]
  rfl

theorem flux_adj (x : X) : (flux x)ᴴ = flux x := by
  simp only [flux,onSite,← extend_adj,exchangeI,Matrix.conjTranspose_add,ket_adj]
  rw [add_comm]

theorem modAmp_shift (hg : Stationary layers g) (f : X ↪ Cell) (x : Cell) (a b : Row X) :
    modAmp g (moveFrame f x) a b = modAmp g f a b := by
  have he := hg.2 x (relabel (both f) (matrixWord (bits X a) (bits X b)))
  rw [Shifts.word,relabel_comp] at he
  exact congrArg Complex.re he

def signal (g : Table Layers) := 2 * modAmp g (single 0) (mono s) (mono c)

theorem Polar.signal_eq (h : Polar r g u) (f : X ↪ Cell) (x : X) :
    (moment (pull (both f) g) (flux x)).re = signal g := by
  have he : (single x).trans f = moveFrame (single 0) (f x) := by
    ext i : 1
    exact (add_zero _).symm
  rw [flux_parts,moment_add,single_moment (h.target.1.rep _),single_moment (h.target.1.rep _),
    Complex.add_re,pull_comp,both_trans,he]
  change modAmp g _ _ _ + modAmp g _ _ _ = _
  rw [modAmp_shift h.target,modAmp_shift h.target,h.symm,signal,two_mul]

theorem Polar.pair_eq (h : Polar r g u) (ht : 0 < t) (hμ : μ ∈ band t) (hr : Joint t μ r)
    (her : ErgodicTable layers r) (f : X ↪ Cell) (j : Bool ↪ X)
    (a b i j' : Tile) (hn : totalN (domino a b) = totalN (domino i j'))
    (hp : parity (domino a b) = parity (domino i j')) :
    (moment (pull (both f) g) (onSite (j false) (ket a i) * onSite (j true) (ket b j'))).re =
    (moment (face r f) (onSite (j false) (ket a i) * onSite (j true) (ket b j'))).re := by
  rw [site_pair _ _ _ _ _ (h.target.1.rep _),
    site_pair _ _ _ _ _ (ensemble_family (face_ensemble h.source.1 f)),
    pull_comp,both_trans,face_pull h.source.1]
  exact h.even ht hμ hr her _ _ _ hn hp

theorem Polar.flux_eq (h : Polar r g u) (ht : 0 < t) (hμ : μ ∈ band t) (hr : Joint t μ r)
    (her : ErgodicTable layers r) (f : X ↪ Cell) (x y : X) :
    (moment (pull (both f) g) (flux x * flux y)).re =
    (moment (face r f) (flux x * flux y)).re := by
  by_cases he : x = y
  · subst y
    rw [flux_square,moment_add,moment_add,Complex.add_re,Complex.add_re]
    have hd (i : Tile) : (moment (pull (both f) g) (onSite x (ket i i))).re =
        (moment (face r f) (onSite x (ket i i))).re := by
      rw [single_moment (h.target.1.rep _),single_moment (ensemble_family (face_ensemble h.source.1 f)),
        pull_comp,both_trans,face_pull h.source.1]
      exact h.diag _ _
    rw [hd,hd]
  simp only [flux_parts,add_mul]
  simp only [mul_add,moment_add,Complex.add_re]
  have hp := h.pair_eq ht hμ hr her f (pairEmb he)
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) (congrArg₂ (· + ·) ?_ ?_)
  · exact hp c c s s (by simp [totalN,tileN]) (by simp [parity,signS])
  · exact hp c s s c (by simp [totalN,tileN]) (by simp [parity,signS])
  · exact hp s c c s (by simp [totalN,tileN]) (by simp [parity,signS])
  · exact hp s s c c (by simp [totalN,tileN]) (by simp [parity,signS])

end Flux

section Signal

open Tile

variable {X : Type} [Fintype X] {r g : Table Layers} {t μ : ℝ} {u : ℕ → ℕ}

def transferW (x : X) : Word (X × Bool) := [((x,false),true),((x,true),false)]

theorem mixI_word (x : X) :
    onSite x mixI = Complex.I • (wordOp (transferW x) - wordOp (adjW (transferW x))) := by
  rw [onSite,mixI,extend_smul,extend_sub,← hop_word,← hop_word,extend_word,extend_word]
  rfl

theorem link_sample_pair (h : Stationary layers r) (x y : Cell) :
    r (linkW x ++ adjW (linkW y)) + r (adjW (linkW x) ++ linkW y) -
      (r (linkW x ++ linkW y) + r (adjW (linkW x) ++ adjW (linkW y))) =
      linkSample r (y-x) := by
  have hx : layers.word x (linkW 0) = linkW x := by simp [Shifts.word,linkW,layers]
  have hy : layers.word x (linkW (y-x)) = linkW y := by simp [Shifts.word,linkW,layers]
  have he (w v : Word Layers) : r (w++v) = r (layers.word x w ++ layers.word x v) := by
    rw [← h.2 x (w++v),Shifts.word,relabel_append]
    rfl
  have hadj (w : Word Layers) : layers.word x (adjW w) = adjW (layers.word x w) :=
    relabel_adjW _ _
  rw [linkSample,he (linkW 0) (adjW _),he (adjW (linkW 0)) (linkW _),
    he (linkW 0) (linkW _),he (adjW (linkW 0)) (adjW _)]
  rw [hadj,hadj,hx,hy]

theorem face_flux (h : Stationary layers r) (f : X ↪ Cell) (x y : X) :
    moment (face r f) (flux x * flux y) = linkSample r (f y-f x) := by
  have he : ∀ z : X, flux z = foldOp (onSite z mixI) := fun z => (fold_flux z).symm
  rw [he,he,← fold_mul,face,folded_moment,unfold_fold,mixI_word,mixI_word,← link_sample_pair h]
  have hw (v w : Word (X × Bool)) :
      moment (pull (both f) r) (wordOp v * wordOp w) =
        r (relabel (both f) v ++ relabel (both f) w) := by
    rw [← wordOp_append,(h.1.rep _).word,pull_apply,relabel_append]
  have hf (z : X) : relabel (both f) (transferW z) = linkW (f z) := rfl
  simp only [Matrix.smul_mul,Matrix.mul_smul,moment_smul,sub_mul,mul_sub,moment_sub,
    hw,relabel_adjW,hf,← mul_assoc,Complex.I_mul_I]
  ring

theorem flux_variance (hg : Polar r g u) (ht : 0 < t) (hμ : μ ∈ band t) (hr : Joint t μ r)
    (her : ErgodicTable layers r) (f : X ↪ Cell) :
    ((Fintype.card X : ℝ) * signal g)^2 ≤
      ∑ x, ∑ y, (linkSample r (f y - f x)).re := by
  have hm : Rep (pull (both f) g) := hg.target.1.rep _
  have hv := hm.variance hg.target.1.unit (∑ x, flux x)
  have hh := (Complex.abs_re_le_norm (moment (pull (both f) g) (∑ x, flux x)))
  have hs := (sq_le_sq.mpr (hh.trans (le_abs_self _))).trans hv
  simp only [Matrix.conjTranspose_sum,flux_adj,Finset.sum_mul,Finset.mul_sum,
    moment_sum,Complex.re_sum,hg.signal_eq,hg.flux_eq ht hμ hr her,face_flux hr.1,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
  rw [Finset.sum_comm]
  exact hs

theorem signal_bound (hg : Polar r g u) (ht : 0 < t) (hμ : μ ∈ band t) (hr : Joint t μ r)
    (her : ErgodicTable layers r) (L : ℕ) :
    (signal g)^2 ≤ (sample L (linkSample r)).re := by
  have hv := volume_pos L
  have he := flux_variance hg ht hμ hr her (liftSite L)
  rw [sample_re,sample,block_formula]
  simp only [block_formula,← Finset.sum_div]
  rw [le_div_iff₀ hv,le_div_iff₀ hv]
  unfold volume at *
  nlinarith only [he]

theorem Polar.silent (hg : Polar r g u) (ht : 0 < t) (hμ : μ ∈ band t) (hr : Joint t μ r)
    (her : ErgodicTable layers r) (ha : Aligned r) : Silent g := by
  have hb := ge_of_tendsto (re_limit (ha.sample her))
    (Eventually.of_forall (signal_bound hg ht hμ hr her))
  rw [Complex.zero_re,signal] at hb
  intro x
  have he : single x = moveFrame (single 0) x := by
    ext i : 1
    exact (add_zero _).symm
  rw [he,modAmp_shift hg.target]
  nlinarith only [hb]

end Signal

section Sign

open Tile

variable {X : Type} [Fintype X]

def signedOp (A B : Op (X × Bool)) : Prop :=
  ∀ σ τ : Row X, parity σ * A (bits X σ) (bits X τ) = B (bits X σ) (bits X τ) * parity τ

theorem signedOp.mul {A B C D : Op (X × Bool)} (h : signedOp A B) (k : signedOp C D) :
    signedOp (A*C) (B*D) := by
  intro σ τ
  simp only [Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  obtain ⟨υ,rfl⟩ := (bits X).surjective p
  rw [← mul_assoc,h,mul_assoc,k,mul_assoc]

theorem signedOp.adj {A B : Op (X × Bool)} (h : signedOp A B) : signedOp Bᴴ Aᴴ := by
  intro σ τ
  have he := congrArg (starRingEnd ℂ) (h τ σ)
  simp only [map_mul,parity_real] at he
  simp only [Matrix.conjTranspose_apply,Complex.star_def]
  rw [mul_comm,← he,mul_comm]

theorem signedOp.symm {A B : Op (X × Bool)} (h : signedOp A B) : signedOp B A := by
  intro σ τ
  rw [← mul_left_inj' (parity_nonzero τ),mul_assoc,← h,← mul_assoc,parity_sq,one_mul,
    mul_assoc,parity_sq,mul_one]

theorem parity_ket (x : X) (a b : Tile) (σ τ : Row X) :
    parity σ * onSite x (ket a b) (bits X σ) (bits X τ) =
    signS a * signS b * (onSite x (ket a b) (bits X σ) (bits X τ) * parity τ) := by
  rw [single_unit,embedded_entry]
  split
  · rename_i h
    obtain ⟨he,rfl⟩ := h
    have hp := parity_patch (single x) σ (mono b)
    rw [he,show parity (mono b) = signS b by simp [parity,mono],
      show parity (mono a) = signS a by simp [parity,mono],mul_comm (signS b)] at hp
    rw [mul_one,one_mul,← hp,mul_right_comm,parity_sq,one_mul]
  · ring

theorem parity_pipe (x : X) (a : Tile) (σ τ : Row X) :
    parity σ * pipeAt x a (bits X σ) (bits X τ) =
    signS a * (pipeAt x a (bits X σ) (bits X τ) * parity τ) := by
  have he : pipeAt x a = onSite x (ket e a) + onSite x (ket a d) := extend_add _ _ _
  simp only [he,Matrix.add_apply,mul_add,add_mul,parity_ket,show signS e = 1 by rfl,
    show signS d = 1 by rfl,one_mul,mul_one]

theorem signed_destroy (x : X) :
    signedOp (foldOp (ladder (x,false) false)) (foldOp (ladder (x,true) false)) := by
  intro σ τ
  have hc := parity_pipe x c σ τ
  have hs := parity_pipe x s σ τ
  rw [show signS c = 1 by rfl, one_mul] at hc
  rw [show signS s = -1 by rfl,neg_one_mul] at hs
  simp only [fold_destroy,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,modeSign,
    Bool.false_eq_true,ite_false,ite_true]
  linear_combination rt * hc + rt * Complex.I * hs

theorem signed_ladder (x : X) (b : Bool) :
    signedOp (foldOp (ladder (x,false) b)) (foldOp (ladder (x,true) b)) := by
  cases b
  · exact signed_destroy x
  · have he := (signed_destroy x).adj.symm
    simp only [foldOp,← act_adj,ladder_adj,Bool.not_false] at he
    exact he

def layerOp (w : Word X) (b : Bool) := foldOp (wordOp (relabel (layer X b) w))

theorem signed_word (w : Word X) : signedOp (layerOp w false) (layerOp w true) := by
  induction w with
  | nil =>
    simp only [layerOp,relabel_nil,wordOp_nil,foldOp,(mixers_unit _).one]
    intro σ τ
    by_cases he : σ = τ <;> simp [Matrix.one_apply,he]
  | cons q w ih =>
    obtain ⟨x,b⟩ := q
    simp only [layerOp,relabel_cons,layer_apply,wordOp_cons,fold_mul]
    exact (signed_ladder x b).mul ih

theorem layer_eq (w : Word X) (a b : Row X) (hp : parity a = parity b) :
    layerOp w false (bits X a) (bits X b) = layerOp w true (bits X a) (bits X b) := by
  have h := signed_word w a b
  rw [hp,mul_comm] at h
  exact mul_right_cancel₀ (parity_nonzero b) h

end Sign

end XY

module

public import XY.SectorSigns

/-!
# Equality on neutral words and the longitudinal pair estimate
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY

section Neutral

variable {X : Type} [Fintype X] {r : Table Layers} {t μ : ℝ}

theorem layer_number (w : Word X) (h : diff w = 0) (q : Bool) (a b : Row X)
    (hn : totalN a ≠ totalN b) : layerOp w q (bits X a) (bits X b) = 0 := by
  have he := comm_num_word (relabel (layer X q) w)
  rw [diff_relabel,h,Int.cast_zero,zero_smul,sub_eq_zero] at he
  have hu := congrArg foldOp he
  rw [fold_mul,fold_mul,fold_number] at hu
  have hf := congrArg (fun A : Op (X × Bool) => A (bits X a) (bits X b)) hu
  simp only [rowDiag,Matrix.diagonal_mul,Matrix.mul_diagonal,Function.comp_apply,
    Equiv.symm_apply_apply] at hf
  have hz : (totalN a : ℂ) - totalN b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn)
  rw [mul_comm _ (totalN b : ℂ),← sub_eq_zero,← sub_mul] at hf
  exact (mul_eq_zero.mp hf).resolve_left hz

theorem layer_moment (hr : Valid r) (f : X ↪ Cell) (w : Word X) (q : Bool) :
    moment (face r f) (layerOp w q) = marginal r q (relabel f w) := by
  rw [face,layerOp,folded_moment,unfold_fold,(hr.rep _).word,
    marginal,pull_apply,pull_apply,relabel_comp,relabel_comp]
  rfl

theorem aligned_agree (ht : 0 < t) (hμ : μ ∈ band t) (hr : Joint t μ r)
    (her : ErgodicTable layers r) (ha : Aligned r) (f : X ↪ Cell) (w : Word X) (hw : diff w = 0) :
    marginal r false (relabel f w) = marginal r true (relabel f w) := by
  obtain ⟨g,u,hg⟩ := polar_exists hr.1
  have hs := hg.silent ht hμ hr her ha
  rw [← layer_moment hr.1.1,← layer_moment hr.1.1,moment_panel,moment_panel _ (layerOp w true)]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases hn : totalN a = totalN b
  · by_cases hp : parity a = parity b
    · rw [layer_eq w a b hp]
    · have hz : panel (face r f) a b = 0 := hg.odd ht hμ hr her hs f a b hn hp
      rw [hz,mul_zero,mul_zero]
  · rw [layer_number w hw _ _ _ hn,layer_number w hw _ _ _ hn,zero_mul]

theorem neutral_agreement (ht : 0 < t) (hμ : μ ∈ band t) : Agree t μ := by
  intro ω η h k w hw
  by_contra hn
  obtain ⟨r,hr,her,ha,hne⟩ := aligned_witness h k hw hn
  obtain ⟨v,hv⟩ := local_word (F := sites w) (w := w) (Finset.Subset.refl _)
  have hd : diff v = 0 := by
    rw [← diff_relabel (inPatch (sites w)) v,hv]
    exact hw
  have he := aligned_agree ht hμ hr her ha (inPatch (sites w)) v hd
  rw [hv] at he
  exact hne (sub_eq_zero.mpr he)

end Neutral

section Isotropy

variable {t μ : ℝ} {ω : State}

theorem unique_density (ht : 0 < t) : UniqueRho t :=
  unique_of_agree ht (fun _ => neutral_agreement ht)

theorem TI.number (h : TI ω) (x : Cell) :
    ω [(x,true),(x,false)] = (rho ω : ℂ) := by
  have hh := h.2 x [(0,true),(0,false)]
  simp only [relabel_cons,relabel_nil,add_zero] at hh
  rw [hh,rho]
  have he : conj (ω [(0,true),(0,false)]) = ω [(0,true),(0,false)] :=
    (h.1.valid.conj [(0,true),(0,false)]).symm
  obtain ⟨r,hr⟩ := Complex.conj_eq_iff_real.mp he
  rw [hr,Complex.ofReal_re]

theorem TI.corr_neg (h : TI ω) (x : Cell) :
    corr ω 0 (-x) = conj (corr ω 0 x) := by
  rw [corr,corr,← h.1.valid.conj,← h.2 x [(0,true),(-x,false)]]
  simp only [relabel_cons,relabel_nil,add_zero,add_neg_cancel]
  rfl

theorem TI.pull (h : TI ω) (e : Cell ↪ Cell) (ha : ∀ x y, e (x+y) = e x + e y) :
    TI (XY.pull e ω) := by
  refine ⟨h.1.valid.restrict e,?_⟩
  intro x w
  rw [pull_apply,relabel_comp,pull_apply,← h.2 (e x) (relabel e w),relabel_comp]
  simp only [Function.comp_def,ha]

def inversion : Cell ↪ Cell := ⟨Neg.neg,neg_injective⟩
def transposeCell : Cell ↪ Cell := (Equiv.prodComm ℤ ℤ).toEmbedding

theorem Minimizes.inversion (h : Minimizes t μ ω) : Minimizes t μ (pull XY.inversion ω) := by
  have he : densityEnergy t μ (pull XY.inversion ω) = densityEnergy t μ ω := by
    simp only [densityEnergy,corr,rho,pull_apply,relabel_cons,relabel_nil,XY.inversion,
      Function.Embedding.coeFn_mk,neg_zero]
    have hh (a : Bool) : (corr ω 0 (-step a)).re = (corr ω 0 (step a)).re := by
      rw [h.1.corr_neg,Complex.conj_re]
    unfold corr at hh
    simp only [hh]
  exact ⟨h.1.pull _ neg_add,fun η hη => he ▸ h.2 η hη⟩

theorem Minimizes.transpose (h : Minimizes t μ ω) :
    Minimizes t μ (pull transposeCell ω) := by
  have he : densityEnergy t μ (pull transposeCell ω) = densityEnergy t μ ω := by
    simp only [densityEnergy,Fintype.sum_bool,corr,pull_apply,relabel_cons,relabel_nil]
    rw [add_comm]
    rfl
  exact ⟨h.1.pull _ (by intros; rfl),fun η hη => he ▸ h.2 η hη⟩

theorem Minimizes.real (h : Minimizes t μ ω) (ht : 0 < t) (hμ : μ ∈ band t) (x : Cell) :
    ((corr ω 0 x).re : ℂ) = corr ω 0 x := by
  have hn := neutral_agreement ht hμ ω _ h h.inversion [(0,true),(x,false)] (by rfl)
  simp only [pull_apply,relabel_cons,relabel_nil,XY.inversion,Function.Embedding.coeFn_mk,
    neg_zero] at hn
  have hh : corr ω 0 x = corr ω 0 (-x) := hn
  rw [h.1.corr_neg] at hh
  obtain ⟨r,hr⟩ := Complex.conj_eq_iff_real.mp hh.symm
  rw [hr,Complex.ofReal_re]

theorem Minimizes.isotropic (h : Minimizes t μ ω) (ht : 0 < t) (hμ : μ ∈ band t) (a : Bool) :
    (corr ω 0 (step a)).re = G ω := by
  cases a
  · rfl
  exact congrArg Complex.re
    (neutral_agreement ht hμ ω _ h h.transpose [(0,true),(step true,false)] (by decide))

theorem Minimizes.energy_eq (h : Minimizes t μ ω) (ht : 0 < t) (hμ : μ ∈ band t) :
    XY.pressure t μ = 4*t*G ω + μ*rho ω := by
  have hh := h.pressure
  simp only [densityEnergy,Fintype.sum_bool,h.isotropic ht hμ] at hh
  linarith

theorem Minimizes.G_pos (h : Minimizes t μ ω) (ht : 0 < t) (hμ : μ ∈ band t) : 0 < G ω := by
  have he := kinetic_pos ht hμ h
  rw [Fintype.sum_bool,h.isotropic ht hμ,h.isotropic ht hμ] at he
  linarith

theorem Minimizes.half_le (h : Minimizes t μ ω) (ht : 0 < t) (hm : μ ≤ 0) :
    rho ω ≤ 1/2 := by
  rcases hm.eq_or_lt with rfl | hm
  · have h₀ := h.holes
    rw [neg_zero] at h₀
    have hd := (unique_density ht 0 ω h).trans ((unique_density ht 0 _ h₀).symm)
    rw [rho_holes h.1.1] at hd
    linarith
  · have he := h.monotone h.holes (by linarith)
    rw [rho_holes h.1.1] at he
    linarith

end Isotropy

section Crossed

open Tile

variable {X : Type} [Fintype X] {r : Table Layers} {t μ : ℝ}

theorem Joint.even_nonneg (hr : Joint t μ r) (ht : 0 < t) (hμ : μ ∈ band t)
    (f : X ↪ Cell) (a b : Row X) (hn : totalN a = totalN b) (hp : parity a = parity b) :
    0 ≤ (localAmp r f a b).re := by
  let F (p : Table Layers) := -(localAmp p f a b).re
  have hc : Continuous F := by
    unfold F localAmp panel face folded basisChange moment pull
    fun_prop
  have ha (p q u) (hm : Mid u p q) : F u = (F p + F q)/2 := by
    unfold F localAmp panel face folded basisChange moment pull
    unfold Mid at hm
    simp only [hm,← mul_div_assoc,mul_add,← Finset.sum_div,Finset.sum_add_distrib]
    simp
    ring
  obtain ⟨p,hj,he,hm⟩ := peak (compact_joint t μ) hr hc ha
  have her : ErgodicTable layers p := by
    refine ⟨hj.1,?_⟩
    intro q v hq hv hmid
    obtain ⟨hq',hv'⟩ := Joint.split hj hq hv hmid
    exact hm _ hq' _ hv' hmid
  obtain ⟨g,u,hg⟩ := polar_exists hj.1
  exact (hg.nonneg f a b).trans ((hg.even ht hμ hj her f a b hn hp).le.trans
    (neg_le_neg_iff.mp he))

def deltaN : Op Bool := hop false false - hop true true
def crossed : Op Bool := Complex.I • (ket c s - ket s c)
def imbalance (x : X) : Op (X × Bool) := onSite x crossed

theorem mixer_delta : act mixer deltaN = crossed := by
  have hh : deltaN = ket c c - ket s s := by
    rw [deltaN,hop,hop,← show (ladder false false)ᴴ = ladder false true from ladder_adj _ _,
      ← show (ladder true false)ᴴ = ladder true true from ladder_adj _ _]
    simp [ladder_rung, Matrix.conjTranspose_add, ket_adj,add_mul,mul_add,ket_mul]
  have hm : deltaN * mixer = mixer * crossed := by
    apply tile_ext
    intro i j
    rw [hh,Matrix.mul_apply,Matrix.mul_apply,sum_base,sum_base]
    cases i <;> cases j <;> simp [crossed,mixer_entry,ket_entry,uEntry] <;> ring_nf <;>
      norm_num [Complex.I_sq]
  rw [act,mul_assoc,hm,← mul_assoc,show mixerᴴ * mixer = 1 from mixer_isGate,one_mul]

theorem imbalance_parts (x : X) :
    imbalance x = Complex.I • (onSite x (ket c s) - onSite x (ket s c)) := by
  rw [imbalance,onSite,crossed,extend_smul,extend_sub]
  rfl

theorem Joint.cross_positive (hr : Joint t μ r) (ht : 0 < t) (hμ : μ ∈ band t)
    (f : Bool ↪ Cell) :
    0 ≤ (moment (face r f) (flux false * flux true) +
      moment (face r f) (imbalance false * imbalance true)).re := by
  have h (a b i j : Tile) (hn : totalN (domino a b) = totalN (domino i j))
      (hp : parity (domino a b) = parity (domino i j)) :
      0 ≤ (moment (face r f) (onSite false (ket a i) * onSite true (ket b j))).re := by
    let k := Function.Embedding.refl Bool
    change 0 ≤ (moment (face r f) (onSite (k false) _ * onSite (k true) _)).re
    rw [site_pair k _ _ _ _ (ensemble_family (face_ensemble hr.1.1 f)),face_pull hr.1.1]
    exact hr.even_nonneg ht hμ _ _ _ hn hp
  simp only [flux_parts,imbalance_parts,Matrix.smul_mul,Matrix.mul_smul,moment_smul,
    add_mul,sub_mul,mul_sub,mul_add,moment_add,moment_sub,← mul_assoc,Complex.I_mul_I,
    neg_one_mul,Complex.add_re,Complex.sub_re,Complex.neg_re]
  linarith only [h c s s c (by simp [totalN,tileN]) (by simp [parity,signS]),
    h s c c s (by simp [totalN,tileN]) (by simp [parity,signS])]

end Crossed

section Longitudinal

variable {t μ : ℝ} {ω : State} {x : Cell}

/-- Longitudinal spin correlation in the normalization σᶻ = 1 - 2n. -/
def longitudinal (ω : State) (x : Cell) :=
  1 - 4 * rho ω + 4 * (ω [(0,true),(0,false),(x,true),(x,false)]).re

def nw {X : Type} (x : X) : Word X := [(x,true),(x,false)]

theorem delta_word {X : Type} [Fintype X] (x : X) :
    onSite x deltaN = wordOp (nw (x,false)) - wordOp (nw (x,true)) := by
  rw [onSite,deltaN,extend_sub,← hop_word,← hop_word,extend_word,extend_word]
  rfl

theorem TI.imbalance (h : TI ω) (hx : 0 ≠ x) :
    (moment (face (productState ω ω) (pairEmb hx)) (XY.imbalance false * XY.imbalance true)).re =
    2 * ((ω [(0,true),(0,false),(x,true),(x,false)]).re - rho ω ^ 2) := by
  let f := pairEmb hx
  let r := productState ω ω
  have hm := (product_stationary h h).1.rep (both f)
  have he : ∀ z : Bool, XY.imbalance z = foldOp (onSite z deltaN) := by
    intro z
    rw [fold_site,mixer_delta]; rfl
  have hw (v w : Word (Bool × Bool)) :
      moment (XY.pull (both f) r) (wordOp v * wordOp w) =
        r (relabel (both f) v ++ relabel (both f) w) := by
    rw [← wordOp_append,hm.word,pull_apply,relabel_append]
  change (moment (face r f) _).re = _
  rw [he,he,← fold_mul,face,folded_moment,unfold_fold,delta_word,delta_word]
  simp only [sub_mul,mul_sub,moment_sub,hw]
  change (ω [(0,true),(0,false),(x,true),(x,false)] * ω [] -
    ω [(x,true),(x,false)] * ω [(0,true),(0,false)] -
    (ω [(0,true),(0,false)] * ω [(x,true),(x,false)] -
      ω [] * ω [(0,true),(0,false),(x,true),(x,false)])).re = _
  rw [h.1.valid.unit,h.number,h.number]
  simp
  ring

theorem Minimizes.link_sample (h : Minimizes t μ ω) (ht : 0 < t) (hμ : μ ∈ band t)
    (hs : Symmetric ω) (hx : 0 ≠ x) :
    (linkSample (productState ω ω) x).re = 2 * (corr ω 0 x).re ^ 2 := by
  have he : ω [(0,false),(x,true)] = conj (corr ω 0 x) := by
    rw [corr,← h.1.1.valid.conj]
    exact h.1.1.valid.swap (u := [(0,false)]) (v := [(x,true)]) (by simp [sites,hx])
  have hz := hs [(0,true),(x,true)] (by simp [charge])
  have hy := hs [(0,false),(x,false)] (by simp [charge])
  change (corr ω 0 x * ω [(0,false),(x,true)] + ω [(0,false),(x,true)] * corr ω 0 x -
    (ω [(0,true),(x,true)] * ω [(0,false),(x,false)] +
      ω [(0,false),(x,false)] * ω [(0,true),(x,true)])).re = _
  rw [he,hz,hy,← h.real ht hμ x]
  simp
  ring

theorem Minimizes.longitudinal_bound (h : Minimizes t μ ω) (ht : 0 < t)
    (hμ : μ ∈ band t) (hx : 0 ≠ x) :
    (1 - 2 * rho ω)^2 - 4 * (corr ω 0 x).re ^ 2 ≤ longitudinal ω x := by
  obtain ⟨η,k,hs⟩ := symmetric_exists t μ
  have hr := product_joint k k
  have hb := hr.cross_positive ht hμ (pairEmb hx)
  rw [Complex.add_re,face_flux hr.1,pairEmb_true,pairEmb_false,sub_zero,
    k.link_sample ht hμ hs hx,k.1.imbalance hx] at hb
  have ha := neutral_agreement ht hμ ω η h k
  rw [longitudinal,show rho ω = rho η from
    (unique_density ht μ ω h).trans (unique_density ht μ η k).symm,
    corr,ha _ (by rfl),ha [(0,true),(0,false),(x,true),(x,false)] (by rfl)]
  unfold corr at hb
  linarith

end Longitudinal

end XY

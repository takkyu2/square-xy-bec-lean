module

public import Mathlib.GroupTheory.Perm.ClosureSwap
public import XY.Comparison

/-!
# Finite connectivity in the folded basis
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY

section Polar

variable {X Y : Type} [Fintype X] [Fintype Y] {r g : Table Layers}
  {L : ℕ} {u : ℕ → ℕ}

def projectLayers (L : ℕ) (i : Layers) : Site L × Bool := (project L i.1,i.2)

def periodicRoot (r : Table Layers) (L : ℕ) : Table Layers :=
  fun w => rootState (boxLaw r L) (relabel (projectLayers L) w)

def localAmp (r : Table Layers) (f : X ↪ Cell) := panel (face r f)

def modAmp (g : Table Layers) (f : X ↪ Cell) (a b : Row X) :=
  (panel (pull (both f) g) a b).re

structure Polar (r g : Table Layers) (u : ℕ → ℕ) : Prop where
  source : Stationary layers r
  target : Stationary layers g
  large : Tendsto u atTop atTop
  converges : Tendsto (periodicRoot r ∘ u) atTop (𝓝 g)

theorem layer_project_inj (f : X ↪ Layers) :
    ∀ᶠ L in atTop, Function.Injective (projectLayers L ∘ f) := by
  have h : ∀ᶠ L in atTop, ∀ i j, project L (f i).1 = project L (f j).1 → (f i).1 = (f j).1 :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => project_eventually_eq _ _
  exact h.mono fun L hL i j hij =>
    f.injective (Prod.ext (hL i j (congrArg Prod.fst hij)) (congrArg (fun k : Site L × Bool => k.2) hij))

theorem boxRoot_mem (h : Valid r) (L : ℕ) :
    rootState (boxLaw r L) ∈ ensembles (Site L × Bool) :=
  root_ensemble (box_prob h L).nonneg (box_prob h L).mass

theorem periodicRoot_ti (h : Valid r) (L : ℕ) (x : Cell) (w : Word Layers) :
    periodicRoot r L (layers.word x w) = periodicRoot r L w := by
  have he : projectLayers L ∘ layers.τ x =
      both (Equiv.addLeft (project L x)).toEmbedding ∘ projectLayers L := by
    funext j
    change (project L (x+j.1),j.2) = (project L x + project L j.1,j.2)
    rw [project_add]
  rw [periodicRoot,Shifts.word,relabel_comp,he,← relabel_comp]
  exact congrFun ((torus_toric r L).root (ensemble_family (torus_mem h L)) (project L x)) _

theorem polar_exists (h : Stationary layers r) : ∃ g u, Polar r g u := by
  have hm (L) : periodicRoot r L ∈ unitTables Layers := by
    intro w _
    simpa [periodicRoot] using ensemble_bound (boxRoot_mem h.1 L) (relabel (projectLayers L) w)
  obtain ⟨g,_,u,hu,hg⟩ := (table_compact Layers).tendsto_subseq hm
  refine ⟨g,u,h,⟨?_,?_⟩,hu.tendsto_atTop,hg⟩
  · intro X _ f
    refine isClosed_closedConvexHull.mem_of_tendsto
      ((continuous_relabel f).continuousAt.tendsto.comp hg) ?_
    filter_upwards [hu.tendsto_atTop.eventually (layer_project_inj f)] with i hi
    change (fun w => periodicRoot r (u i) (relabel f w)) ∈ ensembles X
    simp only [periodicRoot,relabel_comp]
    exact pull_ensemble (boxRoot_mem h.1 (u i)) ⟨_,hi⟩
  · intro x w
    exact tendsto_nhds_unique_of_eventuallyEq (tendsto_pi_nhds.mp hg _)
      (tendsto_pi_nhds.mp hg w) (Eventually.of_forall fun i => periodicRoot_ti h.1 _ _ _)

omit [Fintype X] in
theorem periodicRoot_local (r : Table Layers) (L : ℕ) (f : X ↪ Cell) :
    pull (both f) (periodicRoot r L) = onTorus (rootState (boxLaw r L)) f := by
  ext w : 1
  rw [pull_apply,periodicRoot,relabel_comp]
  rfl

theorem periodicRoot_eq (r : Table Layers) (f : X ↪ Cell) (a b : Row X)
    (hi : Function.Injective (project L ∘ f)) :
    modAmp (periodicRoot r L) f a b = affinity (boxLaw r L) (reduction L f hi) a b := by
  rw [modAmp,periodicRoot_local,onTorus_eq _ _ hi,affinity_eq,Complex.ofReal_re]

theorem re_limit {v : ℕ → ℂ} {z : ℂ} (h : Tendsto v atTop (𝓝 z)) :
    Tendsto (fun n => (v n).re) atTop (𝓝 z.re) := Complex.continuous_re.continuousAt.tendsto.comp h

theorem Polar.amp_limit (h : Polar r g u) (f : X ↪ Cell) (a b : Row X) :
    Tendsto (fun n => modAmp (periodicRoot r (u n)) f a b) atTop (𝓝 (modAmp g f a b)) :=
  re_limit (tendsto_pi_nhds.mp h.converges (relabel (both f) (matrixWord (bits X a) (bits X b))))

theorem Polar.local_limit (h : Polar r g u) (f : X ↪ Cell) (a b : Row X) :
    Tendsto (fun n => panel (onTorus (torus r (u n)) f) a b) atTop (𝓝 (localAmp r f a b)) :=
  (onTorus_limit h.source f _).comp h.large

theorem Polar.dominates (h : Polar r g u) (f : X ↪ Cell) (a b : Row X) :
    ‖localAmp r f a b‖ ≤ modAmp g f a b := by
  refine le_of_tendsto_of_tendsto (h.local_limit f a b).norm (h.amp_limit f a b) ?_
  filter_upwards [h.large.eventually (project_eventually_injective f)] with n hi
  rw [periodicRoot_eq _ _ _ _ hi,onTorus_eq _ _ hi]
  exact panel_affinity (ensemble_family (torus_mem h.source.1 _)) _ _ _

theorem Polar.nonneg (h : Polar r g u) (f : X ↪ Cell) (a b : Row X) :
    0 ≤ modAmp g f a b := (norm_nonneg _).trans (h.dominates f a b)

theorem Polar.diag (h : Polar r g u) (f : X ↪ Cell) (a : Row X) :
    modAmp g f a a = law (face r f) a := by
  refine tendsto_nhds_unique_of_eventuallyEq (h.amp_limit f a a) (re_limit (h.local_limit f a a)) ?_
  filter_upwards [h.large.eventually (project_eventually_injective f)] with n hi
  rw [modAmp,periodicRoot_local,onTorus_eq _ _ hi,onTorus_eq _ _ hi]
  change law (pull _ _) a = law (pull _ _) a
  rw [law_pull (rep_root _),law_pull (ensemble_family (torus_mem h.source.1 _)),
    root_law (box_prob h.source.1 _).nonneg]
  rfl

end Polar

section Linked

variable {X Y : Type} {f : X ↪ Cell} {a b c : Row X} {t μ : ℝ}
  {r g : Table Layers} {u : ℕ → ℕ}

inductive Linked (f : X ↪ Cell) : Row X → Row X → Prop
  | refl (a : Row X) : Linked f a a
  | trans {a b c : Row X} : Linked f a b → Linked f b c → Linked f a c
  | step (e : Bool ↪ X) (d : Bool) (he : f (e true) = f (e false) + XY.step d) (v : Move)
      (a : Row X) : Linked f a (exchange e v a)

theorem Linked.symm (h : Linked f a b) : Linked f b a := by
  induction h with
  | refl => exact .refl _
  | trans _ _ ih ik => exact ik.trans ih
  | step e d he v a =>
    have hh := Linked.step (f := f) e d he v (exchange e v a)
    rwa [exchange_twice e v a] at hh

def MapsRow (j : X ↪ Y) (Q : Equiv.Perm (Row Y)) (a b : Row X) :=
  ∀ σ, σ ∘ j = a → Q σ = patch j σ b

theorem MapsRow.trans {j : X ↪ Y} {Q R : Equiv.Perm (Row Y)}
    (hq : MapsRow j Q a b) (hr : MapsRow j R b c) : MapsRow j (Q.trans R) a c := by
  intro σ h
  simp only [Equiv.trans_apply,hq σ h,hr _ (patch_comp _ _ _),patch_patch]

theorem maps_exchange (j : X ↪ Y) (e : Bool ↪ X) (v : Move) (a : Row X) :
    MapsRow j (exchange (e.trans j) v) a (exchange e v a) := by
  intro σ h
  apply (patch_iff ..).mpr
  refine ⟨(exchange_trans e j σ v).trans (by rw [h]),?_⟩
  intro i hi
  have he : i ∉ Set.range (e.trans j) := by
    rintro ⟨k,hk⟩
    exact hi ⟨e k,hk⟩
  exact (patch_out _ _ he).symm

theorem Linked.walk (h : Linked f a b) (ht : 0 < t) (hr : Joint t μ r) :
    ∃ T : PermSeq, Walk r T ∧ ∀ᶠ L in atTop, ∀ hi : Function.Injective (project L ∘ f),
      MapsRow (reduction L f hi) (T L) a b := by
  induction h with
  | refl a =>
    refine ⟨_,walk_id hr.1.1,Eventually.of_forall ?_⟩
    intro L hi σ he
    rw [← he,patch_id]
    rfl
  | trans _ _ ih ik =>
    obtain ⟨T,ht',he⟩ := ih
    obtain ⟨U,hu,hf⟩ := ik
    refine ⟨_,Walk.trans hr.1.1 ht' hu,?_⟩
    filter_upwards [he,hf] with L hL hL' hi
    exact (hL hi).trans (hL' hi)
  | step e d he v a =>
    refine ⟨_,walk_swaps ht hr (fun L => project L (f (e false))) d v,Eventually.of_forall ?_⟩
    intro L hi
    have hj : e.trans (reduction L f hi) = edge L (project L (f (e false))) d := by
      ext i : 1
      cases i
      · rfl
      · change project L (f (e true)) = project L (f (e false)) + project L (XY.step d)
        rw [he,project_add]
    simpa only [hj,swaps] using maps_exchange (reduction L f hi) e v a

variable [Fintype X] [Fintype Y]

theorem maps_error {m : Table (Y × Bool)} (h : Rep m) {j : X ↪ Y}
    {Q : Equiv.Perm (Row Y)} (hq : MapsRow j Q a b) :
    affinity (law m) j a b - (panel (pull (both j) m) a b).re ≤
      mean (travel (law m) Q) (fun σ => deviation m σ (Q σ)) := by
  rw [← pick_travel,← pick_panel h,← pick_sub,pick,mean]
  refine Finset.sum_le_sum fun σ _ => ?_
  split
  · rename_i he
    unfold travel
    rw [interchange_of_eq _ _ _ he,hq σ he]
    exact le_of_eq (deviation_product h _ _).symm
  · exact mul_nonneg (travel_nonneg _ _ _) (deviation_test h Q σ).1

theorem Polar.linked (hg : Polar r g u) (ht : 0 < t) (hr : Joint t μ r) (hp : Linked f a b) :
    modAmp g f a b = (localAmp r f a b).re := by
  obtain ⟨T,hw,hm⟩ := hp.walk ht hr
  have he := hw.2.travel (box_prob hr.1.1)
    (fun L => deviation_test (ensemble_family (torus_mem hr.1.1 L)) (T L)) T
  apply le_antisymm _ ((Complex.re_le_norm _).trans (hg.dominates f a b))
  apply sub_nonpos.mp
  refine le_of_tendsto_of_tendsto
    ((hg.amp_limit f a b).sub (re_limit (hg.local_limit f a b))) ((show Tendsto _ _ _ from he).comp hg.large) ?_
  filter_upwards [hg.large.eventually (project_eventually_injective f),
    hg.large.eventually hm] with n hi hn
  simp only [Function.comp_apply,periodicRoot_eq _ _ _ _ hi,onTorus_eq _ _ hi]
  exact maps_error (ensemble_family (torus_mem hr.1.1 _)) (hn hi)

end Linked

section Duo

open Tile

def Blank (i : Tile) : Prop := i = e ∨ i = d
def Mobile {X : Type} (σ : Row X) : Prop := ∃ i, Blank (σ i)

inductive Duo : Row Bool → Row Bool → Prop
  | refl (a : Row Bool) : Duo a a
  | symm {a b : Row Bool} : Duo a b → Duo b a
  | trans {a b c : Row Bool} : Duo a b → Duo b c → Duo a c
  | move (v : Move) : Duo (headPair v) (tailPair v)

theorem duo_same (b : Bool) : Duo (domino (lane b) (lane b)) (domino e d) :=
  .move (b,false,true)

theorem duo_ed : Duo (domino d e) (domino e d) :=
  (Duo.move (true,true,false)).trans (duo_same true)

theorem duo_blank {a b : Tile} (ha : Blank a) : Duo (domino a b) (domino b a) := by
  rcases ha with rfl | rfl <;> cases b
  · exact .refl _
  · exact (Duo.move (true,false,false)).symm
  · exact (Duo.move (false,false,false)).symm
  · exact duo_ed.symm
  · exact duo_ed
  · exact .move (true,true,true)
  · exact .move (false,true,true)
  · exact .refl _

variable {X : Type} {f : X ↪ Cell} {x y z w : X} {a b : Row Bool}

def Forward (f : X ↪ Cell) (x y : X) := ∃ d, f y = f x + step d
def Near (f : X ↪ Cell) (x y : X) := Forward f x y ∨ Forward f y x

theorem Near.symm (h : Near f x y) : Near f y x := Or.symm h

theorem Forward.ne (h : Forward f x y) : x ≠ y := by
  rintro rfl
  obtain ⟨d,he⟩ := h
  have hs : step d = 0 := add_left_cancel (he.symm.trans (add_zero _).symm)
  cases d <;> simp [step] at hs

theorem Near.ne (h : Near f x y) : x ≠ y := h.elim Forward.ne fun hh => hh.ne.symm

theorem Duo.link (h : Duo a b) (j : Bool ↪ X) (hf : Forward f (j false) (j true)) (σ : Row X) :
    Linked f (patch j σ a) (patch j σ b) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik
  | move v =>
    obtain ⟨d,hd⟩ := hf
    have he := Linked.step (f := f) j d hd v (patch j σ (headPair v))
    rw [exchange,interchange_of_eq _ _ _ (patch_comp ..),patch_patch] at he
    exact he

variable [DecidableEq X]

def flipAt (x y : X) (σ : Row X) : Row X := σ ∘ Equiv.swap x y

@[simp] theorem flip_left (σ : Row X) : flipAt x y σ x = σ y := by simp [flipAt]
@[simp] theorem flip_right (σ : Row X) : flipAt x y σ y = σ x := by simp [flipAt]
@[simp] theorem flip_flip (σ : Row X) : flipAt x y (flipAt x y σ) = σ := by
  ext i
  simp [flipAt]

theorem flip_far (σ : Row X) (hx : z ≠ x) (hy : z ≠ y) : flipAt x y σ z = σ z :=
  congrArg σ (Equiv.swap_apply_of_ne_of_ne hx hy)

theorem flip_symm (σ : Row X) (x y : X) : flipAt x y σ = flipAt y x σ := by
  rw [flipAt,Equiv.swap_comm]
  rfl

theorem flip_eq (σ : Row X) (h : σ x = σ y) : flipAt x y σ = σ := by
  ext i
  by_cases hi : i = x
  · rw [hi,flip_left,h]
  by_cases hj : i = y
  · rw [hj,flip_right,h]
  exact flip_far _ hi hj

theorem flip_patch (σ : Row X) (h : x ≠ y) :
    patch (pairEmb h) σ (domino (σ y) (σ x)) = flipAt x y σ := by
  rw [patch_domino,pairEmb_false,pairEmb_true]
  funext i
  by_cases hi : i = x
  · rw [hi,flip_left,Function.update_of_ne h,Function.update_self]
  by_cases hj : i = y
  · rw [hj,flip_right,Function.update_self]
  rw [flip_far _ hi hj,Function.update_of_ne hj,Function.update_of_ne hi]

theorem Forward.flip (h : Forward f x y) (σ : Row X)
    (hd : Duo (domino (σ x) (σ y)) (domino (σ y) (σ x))) : Linked f σ (flipAt x y σ) := by
  have hh := hd.link (pairEmb h.ne) h σ
  have he := (match_domino σ (pairEmb h.ne) (σ x) (σ y)).mpr ⟨rfl,rfl⟩
  rwa [← he,patch_id,flip_patch] at hh

theorem Near.blank (h : Near f x y) {σ : Row X} (hx : Blank (σ x)) :
    Linked f σ (flipAt x y σ) := by
  rcases h with h | h
  · exact h.flip σ (duo_blank hx)
  rw [flip_symm]
  exact h.flip σ (duo_blank hx).symm

theorem flip_comm (σ : Row X) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) :
    flipAt x y (flipAt z w σ) = flipAt z w (flipAt x y σ) := by
  funext i
  by_cases hi : i = x
  · rw [hi,flip_left,flip_far _ hyz hyw,flip_far _ hxz hxw,flip_left]
  by_cases hj : i = y
  · rw [hj,flip_right,flip_far _ hxz hxw,flip_far _ hyz hyw,flip_right]
  by_cases hk : i = z
  · rw [hk,flip_far _ hxz.symm hyz.symm,flip_left,flip_left,flip_far _ hxw.symm hyw.symm]
  by_cases hl : i = w
  · rw [hl,flip_far _ hxw.symm hyw.symm,flip_right,flip_right,flip_far _ hxz.symm hyz.symm]
  rw [flip_far _ hi hj,flip_far _ hk hl,flip_far _ hk hl,flip_far _ hi hj]

end Duo

section Swing

variable {X : Type} [DecidableEq X] {f : X ↪ Cell} {x y z w : X}

def Turns (f : X ↪ Cell) (x y z : X) :=
  ∀ σ : Row X, Blank (σ z) → Linked f σ (flipAt x y σ)

theorem Turns.slide (h : Turns f x y w) (hn : Near f z w)
    (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) : Turns f x y z := by
  intro σ hz
  have hh := h (flipAt z w σ) (by rwa [flip_right])
  rw [flip_comm σ hxz hxw hyz hyw] at hh
  have he : Blank (flipAt x y σ z) := by rwa [flip_far _ hxz.symm hyz.symm]
  exact (hn.blank hz).trans (hh.trans (hn.blank he).symm)

theorem cycle_eq (σ : Row X) (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) :
    flipAt w z (flipAt y w (flipAt x y (flipAt z x σ))) = flipAt y w (flipAt x y σ) := by
  funext i
  by_cases hi : i = x
  · rw [hi,flip_far _ hxw hxz,flip_far _ hxy hxw,flip_left,
      flip_far _ hyz hxy.symm,flip_far _ hxy hxw,flip_left]
  by_cases hj : i = y
  · rw [hj,flip_far _ hyw hyz,flip_left,flip_far _ hxw.symm hyw.symm,
      flip_far _ hzw.symm hxw.symm,flip_left,flip_far _ hxw.symm hyw.symm]
  by_cases hk : i = z
  · rw [hk,flip_right,flip_right,flip_right,flip_right,flip_far _ hyz.symm hzw,
      flip_far _ hxz.symm hyz.symm]
  by_cases hl : i = w
  · rw [hl,flip_left,flip_far _ hyz.symm hzw,flip_far _ hxz.symm hyz.symm,
      flip_left,flip_right,flip_right]
  simp only [flip_far _ hi hj,flip_far _ hj hl,flip_far _ hl hk,flip_far _ hk hi]

theorem square_cycle (hxy : Near f x y) (hyw : Near f y w) (hwz : Near f w z)
    (hzx : Near f z x) (hxw : x ≠ w) (hyz : y ≠ z) (σ : Row X) (hz : Blank (σ z)) :
    Linked f σ (flipAt y w (flipAt x y σ)) := by
  rw [← cycle_eq σ hxy.ne hzx.ne.symm hxw hyz hyw.ne hwz.ne.symm]
  have ha : Blank (flipAt z x σ x) := by rwa [flip_right]
  have hb : Blank (flipAt x y (flipAt z x σ) y) := by rwa [flip_right]
  have hc : Blank (flipAt y w (flipAt x y (flipAt z x σ)) w) := by rwa [flip_right]
  exact (((hzx.blank hz).trans (hxy.blank ha)).trans (hyw.blank hb)).trans (hwz.blank hc)

omit [DecidableEq X] in
theorem tile_alternatives (σ : Row X) (x y w : X) :
    Blank (σ x) ∨ Blank (σ y) ∨ Blank (σ w) ∨ σ x = σ y ∨ σ w = σ x ∨ σ w = σ y := by
  generalize σ x = i, σ y = j, σ w = k
  cases i <;> cases j <;> cases k <;> simp [Blank]

theorem square_turns (hxy : Near f x y) (hyw : Near f y w) (hwz : Near f w z)
    (hzx : Near f z x) (hxw : x ≠ w) (hyz : y ≠ z) : Turns f x y z := by
  intro σ hz
  have he := square_cycle hxy hyw hwz hzx hxw hyz σ hz
  rcases tile_alternatives σ x y w with h | h | h | h | h | h
  · exact hxy.blank h
  · rw [flip_symm]; exact hxy.symm.blank h
  · have hh : Blank (flipAt x y σ w) := by rwa [flip_far _ hxw.symm hyw.ne.symm]
    have hk := hyw.symm.blank hh
    rw [flip_symm _ w y] at hk
    exact he.trans hk.symm
  · rw [flip_eq _ h]; exact .refl _
  · rw [flip_eq (flipAt x y σ) (show flipAt x y σ y = flipAt x y σ w by
      rw [flip_right,flip_far _ hxw.symm hyw.ne.symm,h])] at he
    exact he
  · have hk := square_cycle hxy hyw hwz hzx hxw hyz (flipAt x y σ)
      (by rwa [flip_far _ hzx.ne hyz.symm])
    rw [flip_flip,flip_eq _ h.symm] at hk
    exact hk.symm

def flippable (f : X ↪ Cell) : Submonoid (Equiv.Perm X) where
  carrier := {q | ∀ σ, Mobile σ → Linked f σ (σ ∘ q)}
  one_mem' := fun _ _ => .refl _
  mul_mem' := by
    intro p q hp hq σ hm
    refine (hp σ hm).trans (hq (σ ∘ p) ?_)
    obtain ⟨z,hz⟩ := hm
    exact ⟨p.symm z,by simpa using hz⟩

theorem swap_mem (h : ∀ z, Turns f x y z) : Equiv.swap x y ∈ flippable f := by
  intro σ hm
  obtain ⟨z,hz⟩ := hm
  exact h z σ hz

end Swing

section Grid

abbrev Line (n : ℕ) := Fin (n + 2)
abbrev Grid (n : ℕ) := Line n × Line n

variable {n : ℕ}

def Adjacent (i j : Line n) := i.val+1 = j.val ∨ j.val+1 = i.val

theorem Adjacent.symm {i j : Line n} (h : Adjacent i j) : Adjacent j i := Or.symm h

theorem Adjacent.ne {i j : Line n} (h : Adjacent i j) : i ≠ j := by
  rintro rfl
  unfold Adjacent at h
  omega

theorem adjacent_exists (j : Line n) : ∃ i, Adjacent j i := by
  by_cases hj : j.val = 0
  · exact ⟨⟨1,by omega⟩,Or.inl (by simp [hj])⟩
  · exact ⟨⟨j.val-1,by omega⟩,Or.inr (by dsimp; omega)⟩

theorem line_induction (P : Line n → Prop) (i : Line n)
    (h : ∀ j, j ≠ i → Adjacent i j ∨ (∃ k, k ≠ i ∧ Adjacent k j ∧ P k) → P j)
    (j : Line n) (hj : j ≠ i) : P j := by
  by_cases he : Adjacent i j
  · exact h j hj (Or.inl he)
  unfold Adjacent at he
  have hn : j.val ≠ i.val := fun hs => hj (Fin.ext hs)
  by_cases hl : j.val < i.val
  · let k : Line n := ⟨j.val+1,by omega⟩
    have hk : k ≠ i := by intro e; have := congrArg Fin.val e; unfold k at this; dsimp at this; omega
    exact h j hj (Or.inr ⟨k,hk,Or.inr rfl,line_induction P i h k hk⟩)
  · let k : Line n := ⟨j.val-1,by omega⟩
    have hk : k ≠ i := by intro e; have := congrArg Fin.val e; unfold k at this; dsimp at this; omega
    exact h j hj (Or.inr ⟨k,hk,Or.inl (by dsimp [k]; omega),line_induction P i h k hk⟩)
termination_by (j.val - i.val) + (i.val - j.val)
decreasing_by all_goals omega

theorem line_all (P : Line n → Prop) (i : Line n) (hi : P i)
    (step : ∀ k j, Adjacent k j → P k → P j) (j : Line n) : P j := by
  by_cases he : j = i
  · rwa [he]
  refine line_induction P i ?_ j he
  rintro v _ (h | ⟨k,_,h,hk⟩)
  · exact step _ _ h hi
  · exact step _ _ h hk

variable {X : Type} [DecidableEq X] {f : X ↪ Cell}

structure Axes (n : ℕ) (f : X ↪ Cell) where
  atSite : Line n → Line n → X
  inj : ∀ {i j k l}, atSite i j = atSite k l → i = k ∧ j = l
  onto : ∀ z, ∃ i j, atSite i j = z
  row : ∀ ⦃i k⦄ j, Adjacent i k → Near f (atSite i j) (atSite k j)
  col : ∀ i ⦃j l⦄, Adjacent j l → Near f (atSite i j) (atSite i l)

def Axes.reverse (A : Axes n f) : Axes n f where
  atSite i j := A.atSite j i
  inj h := (A.inj h).symm
  onto z := by obtain ⟨i,j,h⟩ := A.onto z; exact ⟨j,i,h⟩
  row _ _ j h := A.col j h
  col i _ _ h := A.row i h

omit [DecidableEq X] in
theorem Axes.ne {i j k l : Line n} (A : Axes n f) (h : j ≠ l) :
    A.atSite i j ≠ A.atSite k l := fun he => h (A.inj he).2

theorem Axes.off_row (A : Axes n f) {i k : Line n} (h : Adjacent i k) (j l : Line n)
    (hl : l ≠ j) : ∀ m, Turns f (A.atSite i j) (A.atSite k j) (A.atSite m l) := by
  refine line_induction (fun u => ∀ m, Turns f (A.atSite i j) (A.atSite k j)
    (A.atSite m u)) j ?_ l hl
  rintro u hj' (hu | ⟨v,hv,hu,ht⟩)
  · refine line_all _ i ?_ ?_
    · exact square_turns (A.row _ h) (A.col _ hu) (A.row _ h.symm) (A.col _ hu.symm)
        (A.ne hu.ne) (A.ne hu.ne)
    · intro m w hm ht
      exact ht.slide (A.row u hm.symm) (A.ne hu.ne) (A.ne hu.ne) (A.ne hu.ne) (A.ne hu.ne)
  · intro m
    have hj := hj'.symm
    exact (ht m).slide (A.col m hu.symm) (A.ne hj) (A.ne hv.symm) (A.ne hj) (A.ne hv.symm)

theorem Axes.row_swap (A : Axes n f) {i k : Line n} (h : Adjacent i k) (j : Line n) :
    Equiv.swap (A.atSite i j) (A.atSite k j) ∈ flippable f := by
  apply swap_mem
  intro z
  obtain ⟨m,l,rfl⟩ := A.onto z
  by_cases hl : l = j
  · subst l
    by_cases hm : m = i
    · subst m
      exact fun _ hz => (A.row j h).blank hz
    by_cases hk : m = k
    · subst m
      intro σ hz
      rw [flip_symm]
      exact (A.row j h.symm).blank hz
    obtain ⟨v,hv⟩ := adjacent_exists j
    exact (A.off_row h j v hv.ne.symm m).slide (A.col _ hv)
      (fun he => hm (A.inj he).1.symm) (A.ne hv.ne) (fun he => hk (A.inj he).1.symm) (A.ne hv.ne)
  · exact A.off_row h j l hl m

theorem Axes.swap (A : Axes n f) (x y : X) : Equiv.swap x y ∈ flippable f := by
  obtain ⟨i,j,rfl⟩ := A.onto x
  obtain ⟨k,l,rfl⟩ := A.onto y
  have hr : Equiv.swap (A.atSite i j) (A.atSite k j) ∈ flippable f := by
    refine line_all (fun m => Equiv.swap (A.atSite i j) (A.atSite m j) ∈ flippable f) i ?_ ?_ k
    · rw [Equiv.swap_self]; exact (flippable f).one_mem
    · exact fun m v h hm => SubmonoidClass.swap_mem_trans _ hm (A.row_swap h j)
  refine SubmonoidClass.swap_mem_trans _ hr ?_
  refine line_all (fun m => Equiv.swap (A.atSite k j) (A.atSite k m) ∈ flippable f) j ?_ ?_ l
  · rw [Equiv.swap_self]; exact (flippable f).one_mem
  · exact fun m v h hm => SubmonoidClass.swap_mem_trans _ hm (A.reverse.row_swap h k)

theorem Axes.permute [Fintype X] (A : Axes n f) (q : Equiv.Perm X) (σ : Row X) (h : Mobile σ) :
    Linked f σ (σ ∘ q) := by
  have he : q ∈ flippable f := by
    induction q using Equiv.Perm.swap_induction_on with
    | one => exact (flippable f).one_mem
    | swap_mul q x y _ ih => exact (flippable f).mul_mem (A.swap x y) ih
  exact he σ h

end Grid

section Cover

open Tile

variable {n : ℕ} {X Y : Type} [Fintype X] [Fintype Y]

def squareGrid (n : ℕ) : Grid (n+n) ↪ Cell where
  toFun i := ((i.1.val:ℤ)-n,(i.2.val:ℤ)-n)
  inj' := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    simp only [Prod.mk.injEq,sub_left_inj,Int.ofNat_inj] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

def gridAxes (n : ℕ) : Axes (n+n) (squareGrid n) where
  atSite i j := (i,j)
  inj := fun h => Prod.mk.inj h
  onto z := ⟨z.1,z.2,rfl⟩
  row := by
    intro i k j h
    rcases h with h | h
    · exact Or.inl ⟨false,by simp [squareGrid,step]; omega⟩
    · exact Or.inr ⟨false,by simp [squareGrid,step]; omega⟩
  col := by
    intro i j l h
    rcases h with h | h
    · exact Or.inl ⟨true,by simp [squareGrid,step]; omega⟩
    · exact Or.inr ⟨true,by simp [squareGrid,step]; omega⟩

theorem grid_contains (f : X ↪ Cell) :
    ∃ (n : ℕ) (j : X ↪ Grid (n+n)), j.trans (squareGrid n) = f := by
  let w (x : X) := (f x).1.natAbs + (f x).2.natAbs
  let n := ∑ i, w i
  have h (x : X) : ∃ z, squareGrid n z = f x := by
    have hi : (f x).1.natAbs + (f x).2.natAbs ≤ n :=
      Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
    refine ⟨(⟨((f x).1+n).toNat,by omega⟩,⟨((f x).2+n).toNat,by omega⟩),?_⟩
    apply Prod.ext <;> simp [squareGrid] <;> omega
  choose g hg using h
  refine ⟨n,⟨g,fun {x y} he => f.injective ?_⟩,?_⟩
  · rw [← hg x,← hg y,he]
  · ext x : 1
    exact hg x

theorem parity_patch (f : X ↪ Y) (σ : Row Y) (a : Row X) :
    parity (patch f σ a) * parity σ = parity a * parity (σ ∘ f) := by
  simp only [parity,← Finset.prod_mul_distrib]
  let s := Finset.univ.image f
  rw [← Finset.prod_subset (Finset.subset_univ s) (fun i _ hi => by
    have he : i ∉ Set.range f := by simpa [s] using hi
    rw [patch_out _ _ he]
    unfold signS
    split <;> simp)]
  unfold s
  rw [Finset.prod_image f.injective.injOn]
  simp only [patch_in,Function.comp_apply]

theorem parity_nonzero (a : Row X) : parity a ≠ 0 :=
  left_ne_zero_of_mul_eq_one (parity_sq a)

theorem patch_parity {a b : Row X} {σ : Row Y} {f : X ↪ Y} (h : σ ∘ f = a) :
    parity (patch f σ b) = parity σ ↔ parity a = parity b := by
  rw [← mul_left_inj' (parity_nonzero σ)]
  rw [parity_patch,h,parity_sq,← parity_sq a]
  exact ⟨fun he => (mul_right_cancel₀ (parity_nonzero _) he).symm,fun he => by rw [he]⟩

theorem patch_count {a b : Row X} {σ : Row Y} {f : X ↪ Y} (h : σ ∘ f = a)
    (he : totalN a = totalN b) : totalN (patch f σ b) = totalN σ :=
  sub_eq_zero.mp ((sum_patch f tileN σ _).trans
    (sub_eq_zero.mpr (show totalN b = totalN (σ ∘ f) by rw [h,he])))

omit [Fintype X] in
theorem permutation_two [DecidableEq X] {x y z w : X} (h : x ≠ y) (k : z ≠ w) :
    ∃ q : Equiv.Perm X, q x = z ∧ q y = w := by
  let p := Equiv.swap x z
  have hp : p x = z := Equiv.swap_apply_left _ _
  have hy : z ≠ p y := fun he => h (p.injective (hp.trans he))
  refine ⟨p.trans (Equiv.swap (p y) w),?_,Equiv.swap_apply_left _ _⟩
  rw [Equiv.trans_apply,hp,Equiv.swap_apply_of_ne_of_ne hy k]

end Cover

section Inventory

open Tile

variable {X Y : Type} [Fintype X] [Fintype Y] {σ τ : Row X}

def tally (σ : Row X) (a : Tile) := (Finset.univ.filter (fun x => σ x = a)).card

def Reduced (σ : Row X) := tally σ c ≤ 1 ∧ tally σ s ≤ 1

theorem tally_sum (σ : Row X) (a : Tile) :
    (tally σ a : ℤ) = ∑ i, (if σ i = a then (1:ℤ) else 0) := by
  rw [← Finset.sum_filter]
  simp [tally]

theorem tally_card (σ : Row X) :
    (tally σ e : ℤ) + tally σ c + tally σ s + tally σ d = Fintype.card X := by
  rw [← tile_sum (fun a => (tally σ a : ℤ))]
  simp only [tally_sum]
  rw [Finset.sum_comm]
  simp

theorem tally_charge (σ : Row X) : (tally σ c : ℤ) + tally σ s + 2 * tally σ d = totalN σ := by
  simp only [tally_sum,totalN,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by cases σ i <;> norm_num [tileN]

theorem tally_parity (σ : Row X) : (-1:ℂ) ^ tally σ s = parity σ := by
  rw [parity]
  simp only [signS,← Finset.prod_filter,Finset.prod_const,tally]

theorem tally_perm (σ : Row X) (q : Equiv.Perm X) (a : Tile) : tally (σ ∘ q) a = tally σ a := by
  apply (Nat.cast_injective (R := ℤ))
  rw [tally_sum,tally_sum]
  exact Equiv.sum_comp q (fun x => if σ x = a then (1:ℤ) else 0)

theorem tally_fiber (σ : Row X) (a : Tile) : tally σ a = Fintype.card {x // σ x = a} := by
  rw [Fintype.card_subtype,tally]

theorem matching_perm (h : ∀ a, tally σ a = tally τ a) : ∃ q : Equiv.Perm X, σ ∘ q = τ := by
  let e (a : Tile) : {x // τ x = a} ≃ {x // σ x = a} :=
    Fintype.equivOfCardEq (by rw [← tally_fiber,← tally_fiber,h])
  exact ⟨Equiv.ofFiberEquiv e,funext (Equiv.ofFiberEquiv_map e)⟩

theorem reduced_perm (hs : Reduced σ) (ht : Reduced τ) (hn : totalN σ = totalN τ)
    (hp : parity σ = parity τ) : ∃ q : Equiv.Perm X, σ ∘ q = τ := by
  have he : tally σ s = tally τ s := by
    rw [← tally_parity,← tally_parity] at hp
    have h₁ := hs.2
    have h₂ := ht.2
    rcases (show tally σ s = 0 ∨ tally σ s = 1 by omega) with h | h <;>
      rcases (show tally τ s = 0 ∨ tally τ s = 1 by omega) with k | k <;>
      first | exact h.trans k.symm | norm_num [h,k] at hp
  have h₁ := hs.1
  have h₂ := ht.1
  have h₃ := tally_charge σ
  have h₄ := tally_charge τ
  have h₅ := tally_card σ
  have h₆ := tally_card τ
  apply matching_perm
  intro a
  cases a <;> omega

theorem repeat_tile {a : Tile} (ha : 1 < tally σ a) :
    ∃ x y, x ≠ y ∧ σ x = a ∧ σ y = a := by
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp ha
  exact ⟨x,y,hxy,(Finset.mem_filter.mp hx).2,(Finset.mem_filter.mp hy).2⟩

theorem repeat_lane (h : ¬ Reduced σ) :
    ∃ b x y, x ≠ y ∧ σ x = lane b ∧ σ y = lane b := by
  by_cases he : tally σ c ≤ 1
  · exact ⟨false,repeat_tile (lt_of_not_ge (fun hs => h ⟨he,hs⟩))⟩
  · exact ⟨true,repeat_tile (lt_of_not_ge he)⟩

theorem tally_patch (f : X ↪ Y) (σ : Row Y) (a : Row X) (b : Tile) :
    (tally (patch f σ a) b : ℤ) - tally σ b = (tally a b : ℤ) - tally (σ ∘ f) b := by
  simp only [tally_sum]
  exact sum_patch f (fun i => if i = b then 1 else 0) σ a

theorem drop_pair (j : Bool ↪ X) (b : Bool) (h : σ ∘ j = domino (lane b) (lane b)) :
    tally (patch j σ (domino e d)) c + tally (patch j σ (domino e d)) s <
      tally σ c + tally σ s := by
  have hc := tally_patch j σ (domino e d) c
  have hs := tally_patch j σ (domino e d) s
  have he (i : Tile) (x y : Tile) : (tally (domino x y) i : ℤ) =
      (if y = i then 1 else 0) + (if x = i then 1 else 0) := by
    rw [tally_sum,Fintype.sum_bool,domino_true,domino_false]
  cases b <;> simp only [h,he,lane] at hc hs <;> norm_num at hc hs <;> omega

end Inventory

section Connectivity

open Tile

variable {X : Type} {f : X ↪ Cell} {n : ℕ} {σ τ : Row X}

theorem Axes.pair (A : Axes n f) : ∃ j : Bool ↪ X, Forward f (j false) (j true) := by
  let i : Line n := ⟨0,by omega⟩
  obtain ⟨k,hk⟩ := adjacent_exists i
  rcases A.row i hk with h | h
  · exact ⟨pairEmb h.ne,h⟩
  · exact ⟨pairEmb h.ne,h⟩

variable [Fintype X] [DecidableEq X]

theorem Axes.reduce_step (A : Axes n f) (hm : Mobile σ) (h : ¬ Reduced σ) :
    ∃ τ, Mobile τ ∧ Linked f σ τ ∧ totalN τ = totalN σ ∧ parity τ = parity σ ∧
      tally τ c + tally τ s < tally σ c + tally σ s := by
  obtain ⟨j,hj⟩ := A.pair
  obtain ⟨b,x,y,hxy,hx,hy⟩ := repeat_lane h
  obtain ⟨q,hq,hq'⟩ := permutation_two hj.ne hxy
  have he : (σ ∘ q) ∘ j = domino (lane b) (lane b) :=
    (match_domino _ _ _ _).mpr ⟨by simp [hq,hx],by simp [hq',hy]⟩
  let ρ := patch j (σ ∘ q) (domino e d)
  have hn : totalN (domino (lane b) (lane b)) = totalN (domino e d) :=
    move_charge (b,false,true)
  have hp : parity (domino (lane b) (lane b)) = parity (domino e d) := by
    cases b <;> norm_num [parity,Fintype.prod_bool,lane,signS]
  have hl := (duo_same b).link j hj (σ ∘ q)
  rw [← he,patch_id] at hl
  refine ⟨ρ,⟨j false,Or.inl (patch_in ..)⟩,(A.permute q σ hm).trans hl,
    (patch_count he hn).trans ?_,((patch_parity he).mpr hp).trans ?_,?_⟩
  · exact Equiv.sum_comp q (fun i => tileN (σ i))
  · exact Equiv.prod_comp q (fun i => signS (σ i))
  · simpa only [tally_perm] using drop_pair j b he

theorem Axes.reduce (A : Axes n f) (σ : Row X) (hm : Mobile σ) :
    ∃ τ, Mobile τ ∧ Reduced τ ∧ Linked f σ τ ∧ totalN τ = totalN σ ∧ parity τ = parity σ := by
  by_cases h : Reduced σ
  · exact ⟨σ,hm,h,.refl _,rfl,rfl⟩
  obtain ⟨τ,hτ,hl,hn,hp,hw⟩ := A.reduce_step hm h
  obtain ⟨η,hη,he,hg,hk,hu⟩ := Axes.reduce A τ hτ
  exact ⟨η,hη,he,hl.trans hg,hk.trans hn,hu.trans hp⟩
termination_by tally σ c + tally σ s

theorem Axes.connect (A : Axes n f) (hs : Mobile σ) (ht : Mobile τ)
    (hn : totalN σ = totalN τ) (hp : parity σ = parity τ) : Linked f σ τ := by
  obtain ⟨a,ha,ha',h₁,hn₁,hp₁⟩ := A.reduce σ hs
  obtain ⟨b,_,hb',h₂,hn₂,hp₂⟩ := A.reduce τ ht
  obtain ⟨q,rfl⟩ := reduced_perm ha' hb' (by rw [hn₁,hn₂,hn]) (by rw [hp₁,hp₂,hp])
  exact (h₁.trans (A.permute q a ha)).trans h₂.symm

end Connectivity

section Zero

open Real

variable {r g : Table Layers} {X Y : Type} [Fintype X] [Fintype Y] {p : Row Y → ℝ}
  {a b c : Row X} {u : ℕ → ℕ} {Q : Equiv.Perm (Row Y)} {f : X ↪ Y} {T : PermSeq}

def chooseTest (p : Row Y → ℝ) (f : X ↪ Y) (c b : Row X) (σ : Row Y) : ℝ :=
  if σ ∘ f = c ∧ p σ ≤ p (interchange f c b σ) then 1 else 0

omit [Fintype Y] in
theorem choose_bounded (p : Row Y → ℝ) (f : X ↪ Y) (c b : Row X) : Test (chooseTest p f c b) := by
  intro σ
  unfold chooseTest
  split <;> constructor <;> norm_num

theorem choose_le (hp : ProbLaw p) (f : X ↪ Y) (c b : Row X) :
    mean p (chooseTest p f c b) ≤ affinity p f c b := by
  refine Finset.sum_le_sum fun σ _ => ?_
  unfold chooseTest
  split
  · rename_i he
    rw [mul_one,ite_eq_left he.1]
    simpa [mul_self_sqrt (hp.nonneg σ)] using
      mul_le_mul_of_nonneg_left (sqrt_le_sqrt he.2) (sqrt_nonneg (p σ))
  · rw [mul_zero]
    split <;> positivity

theorem choose_bound (hp : ProbLaw p) (hq : MapsRow f Q a c) (b : Row X) :
    affinity p f a b ≤ √(mean p (chooseTest p f c b ∘ Q)) * √2 + √(affinity p f c b) := by
  let P := interchange f a b
  let k := chooseTest p f c b ∘ Q
  let h (σ : Row Y) := if σ ∘ f = a ∧ k σ = 0 then p (P σ) else 0
  have hn (σ) : 0 ≤ h σ := by unfold h; split; exact hp.nonneg _; exact le_rfl
  have hh : ∑ σ, h σ ≤ affinity p f c b := by
    rw [← pick_travel,pick]
    conv => rhs; rw [← Equiv.sum_comp Q]
    refine Finset.sum_le_sum fun σ _ => ?_
    unfold h
    split
    · rename_i he
      have heq : Q σ ∘ f = c := by rw [hq σ he.1,patch_comp]
      have he' : interchange f c b (Q σ) = P σ := by
        unfold P
        rw [interchange_of_eq _ _ _ heq,hq σ he.1,patch_patch,interchange_of_eq _ _ _ he.1]
      have ht : p (P σ) ≤ p (Q σ) := by
        by_contra! ht
        have ho : k σ = 1 := ite_eq_left ⟨heq,by rw [he']; exact ht.le⟩
        exact zero_ne_one (he.2.symm.trans ho)
      rw [ite_eq_left heq,travel,he',affinityAt]
      simpa [mul_self_sqrt (hp.nonneg (P σ))] using
        mul_le_mul_of_nonneg_right (sqrt_le_sqrt ht) (sqrt_nonneg (p (P σ)))
    · split
      · exact travel_nonneg _ _ _
      · exact le_rfl
  have hb := sum_sqrt_mul_sqrt_le Finset.univ hp.nonneg hn
  rw [hp.mass,sqrt_one,one_mul] at hb
  refine le_trans ?_ (add_le_add (mean_cs hp (show Test k from fun σ => choose_bounded p f c b (Q σ)) P)
    (hb.trans (sqrt_le_sqrt hh)))
  rw [← pick_travel,pick,mean,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun σ _ => ?_
  have hk := (show Test k from fun σ => choose_bounded p f c b (Q σ)) σ
  split
  · rename_i he
    by_cases he' : k σ = 0
    · simp only [he',mul_zero,zero_add,h,he,true_and,ite_true]; exact le_rfl
    · have ht : k σ = 1 := by
        unfold k Function.comp chooseTest at he' ⊢
        split <;> simp_all
      rw [ht,mul_one]
      exact le_add_of_nonneg_right (by positivity)
  · exact add_nonneg (mul_nonneg (travel_nonneg _ _ _) hk.1) (by positivity)

theorem Walk.subseq (ht : Walk r T) (hu : Tendsto u atTop atTop) (k : LawSeq)
    (hk : ∀ L, Test (k L))
    (hz : Tendsto (fun n => mean (boxLaw r (u n)) (k (u n))) atTop (𝓝 0)) :
    Tendsto (fun n => mean (boxLaw r (u n)) (k (u n) ∘ T (u n))) atTop (𝓝 0) := by
  let k' : LawSeq := fun L => if L ∈ Set.range u then k L else fun _ => 0
  have ht' (L) : Test (k' L) := by
    unfold k'
    split
    · exact hk _
    · intro σ; constructor <;> norm_num
  have hv : Vanish (boxLaw r) k' := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hz ε he)
    filter_upwards [eventually_gt_atTop (∑ i ∈ Finset.range N, u i)] with L hL
    by_cases h : L ∈ Set.range u
    · obtain ⟨i,rfl⟩ := h
      have hi : N ≤ i := by
        by_contra! hi
        exact (not_le.mpr hL) (Finset.single_le_sum (f := u)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi))
      simpa [k',Set.mem_range_self] using hN i hi
    · have hz' : k' L = fun _ => 0 := ite_eq_right h
      simpa [hz',mean] using he
  have hh := ht.1 _ ht' hv
  unfold Vanish at hh
  simpa only [Function.comp_def,k',Set.mem_range_self,ite_true] using hh.comp hu

variable {t μ : ℝ} {j : X ↪ Cell}

def splitTest (r : Table Layers) (j : X ↪ Cell) (c b : Row X) : LawSeq :=
  fun L => if hi : Function.Injective (project L ∘ j) then
    chooseTest (boxLaw r L) (reduction L j hi) c b else fun _ => 0

theorem Polar.transfer_zero (hg : Polar r g u) (ht : 0 < t) (hr : Joint t μ r)
    (hp : Linked j a c) (hz : modAmp g j c b = 0) : modAmp g j a b = 0 := by
  obtain ⟨T,ht',hm⟩ := hp.walk ht hr
  let k := splitTest r j c b
  have hk (L) : Test (k L) := by
    unfold k splitTest
    split
    · exact choose_bounded _ _ _ _
    · intro σ; constructor <;> norm_num
  have hc := hg.amp_limit j c b
  rw [hz] at hc
  have he := hg.large.eventually (project_eventually_injective j)
  have hv : Tendsto (fun n => mean (boxLaw r (u n)) (k (u n))) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n =>
      mean_nonneg (box_prob hr.1.1 _).nonneg (hk (u n))) ?_ hc
    filter_upwards [he] with n hi
    rw [periodicRoot_eq _ _ _ _ hi]
    simp only [k,splitTest,dite_eq_left hi]
    exact choose_le (box_prob hr.1.1 _) _ _ _
  have hs := ((ht'.subseq hg.large k hk hv).sqrt.mul_const (√2)).add hc.sqrt
  rw [sqrt_zero,zero_mul,add_zero] at hs
  refine le_antisymm (le_of_tendsto_of_tendsto (hg.amp_limit j a b) hs ?_) (hg.nonneg j a b)
  filter_upwards [he,hg.large.eventually hm] with n hi hn
  simp only [periodicRoot_eq _ _ _ _ hi,k,splitTest,dite_eq_left hi]
  exact choose_bound (box_prob hr.1.1 _) (hn hi) b

theorem Polar.symm (hg : Polar r g u) (j : X ↪ Cell) (a b : Row X) :
    modAmp g j a b = modAmp g j b a := by
  unfold modAmp
  rw [← panel_conj (hg.target.1.rep _),Complex.conj_re]

theorem Polar.pair_zero (hg : Polar r g u) (ht : 0 < t) (hr : Joint t μ r)
    {d : Row X} (hp : Linked j a c) (hq : Linked j b d)
    (hz : modAmp g j c d = 0) : modAmp g j a b = 0 := by
  apply hg.transfer_zero ht hr hp
  rw [hg.symm]
  apply hg.transfer_zero ht hr hq
  rwa [hg.symm]

end Zero

end XY

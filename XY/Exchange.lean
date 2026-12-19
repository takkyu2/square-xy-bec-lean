module

public import XY.Fold

/-!
# Local exchanges and the energy cost of replacing amplitudes by their moduli
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY

section Panel

open Tile

variable {X Y : Type} [Fintype X] [Fintype Y] {m : Table (X × Bool)}

def rowUnit (σ τ : Row X) : Op (X × Bool) := wordOp (matrixWord (bits X σ) (bits X τ))

def panel (m : Table (X × Bool)) (σ τ : Row X) : ℂ :=
  m (matrixWord (bits X σ) (bits X τ))

def law (m : Table (X × Bool)) (σ : Row X) := (panel m σ σ).re

theorem panel_moment (h : Rep m) (σ τ : Row X) :
    panel m σ τ = moment m (rowUnit σ τ) := (h.word _).symm

theorem moment_panel (m : Table (X × Bool)) (A : Op (X × Bool)) :
    moment m A = ∑ σ, ∑ τ, A (bits X σ) (bits X τ) * panel m σ τ := by
  rw [moment,← (bits X).sum_comp]
  exact Finset.sum_congr rfl fun σ _ => ((bits X).sum_comp
    (fun τ => A (bits X σ) τ * m (matrixWord (bits X σ) τ))).symm

theorem panel_pure (ψ : Wave (X × Bool)) (σ τ : Row X) :
    panel (pureMoments ψ) σ τ = conj (ψ (bits X σ)) * ψ (bits X τ) := by
  simp [panel,pureMoments,ev,unit_action,mul_ite]

theorem panel_family {ι : Type} [Fintype ι] (ψ : ι → Wave (X × Bool)) (σ τ : Row X) :
    panel (family ψ) σ τ = ∑ i, conj (ψ i (bits X σ)) * ψ i (bits X τ) := by
  change family ψ _ = _
  rw [family,Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => panel_pure _ _ _

theorem law_family {ι : Type} [Fintype ι] (ψ : ι → Wave (X × Bool)) (σ : Row X) :
    law (family ψ) σ = ∑ i, ‖ψ i (bits X σ)‖ ^ 2 := by
  simp only [law,panel_family,Complex.re_sum,Complex.conj_mul',← Complex.ofReal_pow,
    Complex.ofReal_re]

theorem law_nonneg (h : Rep m) (σ : Row X) : 0 ≤ law m σ := by
  obtain ⟨ψ,rfl⟩ := h
  rw [law_family]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

theorem law_complex (h : Rep m) (σ : Row X) : (law m σ : ℂ) = panel m σ σ := by
  obtain ⟨ψ,rfl⟩ := h
  simp only [law_family,panel_family,Complex.conj_mul',Complex.ofReal_sum,Complex.ofReal_pow]

theorem panel_conj (h : Rep m) (σ τ : Row X) : conj (panel m σ τ) = panel m τ σ := by
  obtain ⟨ψ,rfl⟩ := h
  simp only [panel_family,map_sum,map_mul,starRingEnd_self_apply,mul_comm]

theorem law_sum (h : m ∈ ensembles (X × Bool)) : ∑ σ, law m σ = 1 := by
  obtain ⟨ψ,rfl⟩ := ensemble_family h
  have he := ensemble_empty h
  rw [family_empty] at he
  have hw : ∑ i, mass (ψ i) = 1 := by exact_mod_cast he
  simp only [law_family]
  rw [Finset.sum_comm, ← hw]
  exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp (bits X) (fun α => ‖ψ i α‖^2)

theorem panel_bound (h : Rep m) (σ τ : Row X) :
    ‖panel m σ τ‖ ≤ Real.sqrt (law m σ) * Real.sqrt (law m τ) := by
  obtain ⟨ψ,rfl⟩ := h
  rw [panel_family,law_family,law_family]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,Complex.norm_conj]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

theorem rowUnit_entry (σ τ i j : Row X) :
    rowUnit σ τ (bits X i) (bits X j) = if i=σ ∧ j=τ then 1 else 0 := by
  simp only [rowUnit,unit_entry,(bits X).injective.eq_iff]

theorem rowUnit_adj (σ τ : Row X) : (rowUnit σ τ)ᴴ = rowUnit τ σ := by
  ext α β
  simp [Matrix.conjTranspose_apply,rowUnit,unit_entry,and_comm]

def rootWave (p : Row X → ℝ) : Wave (X × Bool) :=
  fun α => Real.sqrt (p ((bits X).symm α))

def rootState (p : Row X → ℝ) := pureMoments (rootWave p)

theorem root_panel (p : Row X → ℝ) (σ τ : Row X) :
    panel (rootState p) σ τ = ((Real.sqrt (p σ) * Real.sqrt (p τ) : ℝ) : ℂ) := by
  simp [rootState,panel_pure,rootWave]

theorem root_law {p : Row X → ℝ} (hp : ∀ σ, 0 ≤ p σ) : law (rootState p) = p := by
  funext σ
  rw [law,root_panel,Complex.ofReal_re,Real.mul_self_sqrt (hp σ)]

theorem root_mass {p : Row X → ℝ} (hp : ∀ σ, 0 ≤ p σ) : mass (rootWave p) = ∑ σ, p σ := by
  rw [mass,← (bits X).sum_comp]
  simp [rootWave,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (hp _)]

theorem root_ensemble {p : Row X → ℝ} (hp : ∀ σ, 0 ≤ p σ) (hu : ∑ σ, p σ = 1) :
    rootState p ∈ ensembles (X × Bool) := pure_ensemble ((root_mass hp).trans hu)

end Panel

section Patch

variable {X Y Z : Type}

def patch (f : X ↪ Y) (σ : Row Y) (a : Row X) : Row Y :=
  fun y => if h : ∃ x, f x = y then a h.choose else σ y

@[simp] theorem patch_in (f : X ↪ Y) (σ : Row Y) (a : Row X) (i : X) :
    patch f σ a (f i) = a i := by
  have h : ∃ j, f j = f i := ⟨i,rfl⟩
  simp only [patch,dite_eq_left h,f.injective h.choose_spec]

theorem patch_out {f : X ↪ Y} (σ : Row Y) (a : Row X) {i} (hi : i ∉ Set.range f) :
    patch f σ a i = σ i := dite_eq_right hi

@[simp] theorem patch_comp (f : X ↪ Y) (σ : Row Y) (a : Row X) : patch f σ a ∘ f = a :=
  funext (patch_in f σ a)

@[simp] theorem patch_id (f : X ↪ Y) (σ : Row Y) : patch f σ (σ ∘ f) = σ := by
  funext i
  by_cases hi : i ∈ Set.range f
  · obtain ⟨x,rfl⟩ := hi
    rw [patch_in]; rfl
  exact patch_out σ _ hi

@[simp] theorem patch_patch (f : X ↪ Y) (σ : Row Y) (a b : Row X) :
    patch f (patch f σ a) b = patch f σ b := by
  funext i
  unfold patch
  split <;> rfl

theorem patch_commute {f : X ↪ Z} {g : Y ↪ Z} (h : ∀ i j, f i ≠ g j)
    (σ : Row Z) (a : Row X) (b : Row Y) :
    patch f (patch g σ b) a = patch g (patch f σ a) b := by
  funext k
  by_cases hk : k ∈ Set.range f
  · obtain ⟨i,rfl⟩ := hk
    rw [patch_in,patch_out _ _ (show f i ∉ Set.range g from fun ⟨j,he⟩ => h i j he.symm),
      patch_in]
  by_cases hl : k ∈ Set.range g
  · obtain ⟨j,rfl⟩ := hl
    rw [patch_out _ _ hk,patch_in,patch_in]
  rw [patch_out _ _ hk,patch_out _ _ hl,patch_out _ _ hl,patch_out _ _ hk]

theorem patch_away {f : X ↪ Z} {g : Y ↪ Z} (h : ∀ i j, f i ≠ g j)
    (σ : Row Z) (a : Row X) : patch f σ a ∘ g = σ ∘ g :=
  funext fun j => patch_out σ a (fun ⟨i,he⟩ => h i j he)

def localPerm (f : X ↪ Y) (p : Equiv.Perm (Row X)) : Equiv.Perm (Row Y) where
  toFun σ := patch f σ (p (σ ∘ f))
  invFun σ := patch f σ (p.symm (σ ∘ f))
  left_inv σ := by simp
  right_inv σ := by simp

@[simp] theorem localPerm_comp (f : X ↪ Y) (p : Equiv.Perm (Row X)) (σ) :
    localPerm f p σ ∘ f = p (σ ∘ f) := patch_comp _ _ _

theorem localPerm_away {f : X ↪ Z} {g : Y ↪ Z} (h : ∀ i j, f i ≠ g j)
    (p : Equiv.Perm (Row X)) (σ : Row Z) : localPerm f p σ ∘ g = σ ∘ g :=
  patch_away h _ _

theorem localPerm_comm {f : X ↪ Z} {g : Y ↪ Z} (h : ∀ i j, f i ≠ g j)
    (p : Equiv.Perm (Row X)) (q : Equiv.Perm (Row Y)) (σ : Row Z) :
    localPerm f p (localPerm g q σ) = localPerm g q (localPerm f p σ) := by
  change patch f (localPerm g q σ) (p (localPerm g q σ ∘ f)) =
    patch g (localPerm f p σ) (q (localPerm f p σ ∘ g))
  rw [localPerm_away h,localPerm_away (fun j i => Ne.symm (h i j))]
  exact patch_commute h _ _ _

def interchange (f : X ↪ Y) (a b : Row X) := localPerm f (Equiv.swap a b)

theorem interchange_of_eq (f : X ↪ Y) (a b : Row X) {σ} (h : σ ∘ f = a) :
    interchange f a b σ = patch f σ b := by
  simp [interchange,localPerm,h]

theorem interchange_fixed (f : X ↪ Y) (a b : Row X) {σ} (h : σ ∘ f ≠ a) (k : σ ∘ f ≠ b) :
    interchange f a b σ = σ := by
  simp [interchange,localPerm,Equiv.swap_apply_of_ne_of_ne h k]

theorem interchange_involutive (f : X ↪ Y) (a b : Row X) :
    Function.Involutive (interchange f a b) := by
  intro σ
  simp [interchange,localPerm]

theorem interchange_symm (f : X ↪ Y) (a b : Row X) :
    interchange f a b = interchange f b a := by rw [interchange,interchange,Equiv.swap_comm]

theorem bits_out_iff (f : X ↪ Y) (σ τ : Row Y) :
    (splitConfig (both f) (bits Y σ)).1 = (splitConfig (both f) (bits Y τ)).1 ↔
    ∀ i, i ∉ Set.range f → σ i = τ i := by
  constructor
  · intro he i hi
    apply base.injective
    funext b
    have hz : (i,b) ∉ Set.range (both f) := by
      rintro ⟨z,hz⟩
      exact hi ⟨z.1,congrArg Prod.fst hz⟩
    exact congrFun he ⟨(i,b),hz⟩
  · intro he
    funext i
    have hi : i.val.1 ∉ Set.range f := by
      rintro ⟨j,hj⟩
      exact i.property ⟨(j,i.val.2),Prod.ext hj rfl⟩
    exact congrFun (congrArg base (he _ hi)) i.val.2

theorem patch_iff (f : X ↪ Y) (σ τ : Row Y) (b : Row X) :
    τ = patch f σ b ↔ τ ∘ f = b ∧ ∀ i, i ∉ Set.range f → σ i = τ i := by
  constructor
  · rintro rfl
    exact ⟨patch_comp _ _ _,fun _ hi => (patch_out _ _ hi).symm⟩
  rintro ⟨hu,he⟩
  funext i
  by_cases hi : i ∈ Set.range f
  · obtain ⟨j,rfl⟩ := hi
    rw [patch_in]
    exact congrFun hu j
  rw [patch_out _ _ hi,he _ hi]

end Patch

section Affinity

variable {X Y : Type} [Fintype X] [Fintype Y] {m : Table (Y × Bool)}

theorem Rep.pulled {n : Table Y} (h : Rep n) (f : X ↪ Y) : Rep (pull f n) :=
  h.restrict f

theorem Rep.embed {n : Table Y} (h : Rep n) (f : X ↪ Y) (A : Op X) :
    moment n (extendOp f A) = moment (pull f n) A := h.embedded _ _

theorem rep_root (p : Row X → ℝ) : Rep (rootState p) := rep_pure _

def embeddedUnit (f : X ↪ Y) (a b : Row X) := extendOp (both f) (rowUnit a b)

theorem embedded_entry (f : X ↪ Y) (a b : Row X) (σ τ : Row Y) :
    embeddedUnit f a b (bits Y σ) (bits Y τ) =
    if σ ∘ f = a ∧ τ = patch f σ b then 1 else 0 := by
  simp only [embeddedUnit,extendOp,Matrix.of_apply,bits_both,rowUnit_entry]
  simp only [bits_out_iff,patch_iff]
  split_ifs <;> tauto

theorem embedded_commutes (f : X ↪ Y) (a b : Row X) (σ τ : Row Y) :
    embeddedUnit f a b (bits Y σ) (bits Y τ) =
    if σ ∘ f = a ∧ τ = interchange f a b σ then 1 else 0 := by
  rw [embedded_entry]
  by_cases h : σ ∘ f = a
  · rw [interchange_of_eq _ _ _ h]
  · simp [h]

theorem panel_pull (h : Rep m) (f : X ↪ Y) (a b : Row X) :
    panel (pull (both f) m) a b =
    ∑ σ, if σ ∘ f = a then panel m σ (patch f σ b) else 0 := by
  rw [panel_moment (h.pulled (both f)),← h.embed,moment_panel]
  change (∑ σ, ∑ τ, embeddedUnit f a b (bits Y σ) (bits Y τ) * panel m σ τ) = _
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases he : σ ∘ f = a <;> simp [embedded_entry,he,ite_mul]

theorem panel_pull_swap (h : Rep m) (f : X ↪ Y) (a b : Row X) :
    panel (pull (both f) m) a b =
    ∑ σ, if σ ∘ f = a then panel m σ (interchange f a b σ) else 0 := by
  rw [panel_pull h]
  exact Finset.sum_congr rfl fun σ _ => by
    by_cases he : σ ∘ f = a
    · rw [interchange_of_eq _ _ _ he]
    · simp [he]

theorem law_pull (h : Rep m) (f : X ↪ Y) (a : Row X) :
    law (pull (both f) m) a = ∑ σ, if σ ∘ f = a then law m σ else 0 := by
  rw [law,panel_pull h,Complex.re_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases he : σ ∘ f = a
  · subst a; simp [law]
  · simp [he]

theorem panel_complete (h : Rep m) (f : X ↪ Y) (hf : Function.Surjective f) (a b : Row Y) :
    panel (pull (both f) m) (a ∘ f) (b ∘ f) = panel m a b := by
  rw [panel_pull h]
  have he (σ : Row Y) : σ ∘ f = a ∘ f ↔ σ = a := (hf.injective_comp_right.eq_iff)
  have hb : patch f a (b ∘ f) = b := ((patch_iff _ _ _ _).mpr
    ⟨rfl,fun i hi => False.elim (hi (hf i))⟩).symm
  simp [he,hb]

def affinity (p : Row Y → ℝ) (f : X ↪ Y) (a b : Row X) :=
  ∑ σ, if σ ∘ f = a then Real.sqrt (p σ) * Real.sqrt (p (interchange f a b σ)) else 0

theorem affinity_nonneg (p : Row Y → ℝ) (f : X ↪ Y) (a b : Row X) : 0 ≤ affinity p f a b :=
  Finset.sum_nonneg fun _ _ => by split <;> positivity

theorem affinity_eq (p : Row Y → ℝ) (f : X ↪ Y) (a b : Row X) :
    panel (pull (both f) (rootState p)) a b = (affinity p f a b : ℂ) := by
  rw [panel_pull_swap (rep_root _)]
  simp only [affinity,root_panel,Complex.ofReal_sum,apply_ite Complex.ofReal,Complex.ofReal_zero]

theorem panel_affinity (h : Rep m) (f : X ↪ Y) (a b : Row X) :
    ‖panel (pull (both f) m) a b‖ ≤ affinity (law m) f a b := by
  rw [panel_pull_swap h]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  split <;> first | exact panel_bound h _ _ | simp

theorem affinity_symm (p : Row Y → ℝ) (f : X ↪ Y) (a b : Row X) :
    affinity p f a b = affinity p f b a := by
  apply Complex.ofReal_injective
  rw [← affinity_eq,← affinity_eq]
  have he := panel_conj ((rep_root p).pulled (both f)) a b
  rw [← he,affinity_eq,Complex.conj_ofReal]

end Affinity

section Domino

open Tile

variable {X Y : Type}

def domino (a b : Tile) : Row Bool := fun t => if t then b else a

def pairEmb {x y : X} (h : x ≠ y) : Bool ↪ X :=
  ⟨fun t => if t then y else x, by
    intro i j he
    cases i <;> cases j <;> simp_all [Ne.symm h]⟩

@[simp] theorem pairEmb_false {x y : X} (h : x ≠ y) : pairEmb h false = x := rfl
@[simp] theorem pairEmb_true {x y : X} (h : x ≠ y) : pairEmb h true = y := rfl
@[simp] theorem domino_false (a b : Tile) : domino a b false = a := rfl
@[simp] theorem domino_true (a b : Tile) : domino a b true = b := rfl

theorem match_domino (σ : Row X) (f : Bool ↪ X) (a b : Tile) :
    σ ∘ f = domino a b ↔ σ (f false) = a ∧ σ (f true) = b := by
  simp [funext_iff,Bool.forall_bool]

theorem patch_domino [DecidableEq X] (σ : Row X) (f : Bool ↪ X) (a b : Tile) :
    patch f σ (domino a b) =
    Function.update (Function.update σ (f false) a) (f true) b := by
  funext i
  by_cases hi : i ∈ Set.range f
  · obtain ⟨j,rfl⟩ := hi
    cases j <;> simp
  have h₀ : i ≠ f false := fun he => hi ⟨_,he.symm⟩
  have h₁ : i ≠ f true := fun he => hi ⟨_,he.symm⟩
  rw [patch_out _ _ hi,Function.update_of_ne h₁,Function.update_of_ne h₀]

theorem glue_rung [DecidableEq X] (x : X) (σ : Row X) (a : Tile) :
    glue (rung x) (splitConfig (rung x) (bits X σ)).1 (base a) =
    bits X (Function.update σ x a) := by
  funext i
  obtain ⟨y,b⟩ := i
  by_cases he : y = x
  · subst y
    change glue (rung x) _ _ (rung x b) = base (Function.update σ x a x) b
    rw [glue_in,Function.update_self]
  have ht : (y,b) ∉ Set.range (rung x) := fun ⟨_,h⟩ => he (congrArg Prod.fst h.symm)
  change glue (rung x) _ _ _ = base (Function.update σ x a y) b
  rw [Function.update_of_ne he]
  exact glue_out (rung x) _ (base a) ⟨(y,b),ht⟩

variable [Fintype X] [Fintype Y]

theorem embedded_action (f : X ↪ Y) (a b : Row X) (ψ : Wave (Y × Bool)) (σ : Row Y) :
    (embeddedUnit f a b *ᵥ ψ) (bits Y σ) =
    if σ ∘ f = a then ψ (bits Y (patch f σ b)) else 0 := by
  rw [Matrix.mulVec,dotProduct,← (bits Y).sum_comp]
  by_cases he : σ ∘ f = a <;> simp [embedded_entry,he,ite_mul]

theorem site_action [DecidableEq X] (x : X) (a b : Tile) (ψ : Wave (X × Bool)) (σ : Row X) :
    (onSite x (ket a b) *ᵥ ψ) (bits X σ) =
      if σ x = a then ψ (bits X (Function.update σ x b)) else 0 := by
  have he : glue (rung x) (splitConfig (rung x) (bits X σ)).1 (base (σ x)) = bits X σ :=
    (splitConfig (rung x)).symm_apply_apply (bits X σ)
  conv_lhs => rw [← he]
  rw [onSite,extend_mulVec,ket,unit_action,slice,glue_rung]
  simp only [base.injective.eq_iff]

theorem edge_site (f : Bool ↪ X) (a b i j : Tile) :
    onSite (f false) (ket a i) * onSite (f true) (ket b j) =
      embeddedUnit f (domino a b) (domino i j) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext α
  obtain ⟨σ,rfl⟩ := (bits X).surjective α
  rw [← Matrix.mulVec_mulVec,site_action,site_action,embedded_action,
    patch_domino,Function.update_of_ne (f.injective.ne (by decide : true ≠ false))]
  simp only [match_domino,ite_and]

theorem site_pair (f : Bool ↪ X) (a b i j : Tile) {m : Table (X × Bool)} (h : Rep m) :
    moment m (onSite (f false) (ket a i) * onSite (f true) (ket b j)) =
    panel (pull (both f) m) (domino a b) (domino i j) := by
  rw [edge_site,embeddedUnit,h.embed,← panel_moment (h.pulled _)]

end Domino

section Moves

open Tile

abbrev Move := Bool × Bool × Bool

def lane (b : Bool) := if b then c else s

def headPair (u : Move) : Row Bool :=
  domino (if u.2.1 then d else lane u.1) (if u.2.2 then lane u.1 else e)

def tailPair (u : Move) : Row Bool :=
  domino (if u.2.1 then lane u.1 else e) (if u.2.2 then d else lane u.1)

theorem move_diff (u : Move) : headPair u ≠ tailPair u := by
  rintro he
  have h := congrFun he false
  rcases u with ⟨_|_,_|_,_|_⟩ <;> simp [headPair,tailPair,lane] at h

theorem move_charge (u : Move) : totalN (headPair u) = totalN (tailPair u) := by
  rcases u with ⟨_|_,_|_,_|_⟩ <;> norm_num [totalN,Fintype.sum_bool,headPair,tailPair,lane,tileN]

variable {X : Type} [Fintype X] {m : Table (X × Bool)}

theorem conduct_moves (f : Bool ↪ X) :
    conduct (f false) (f true) =
      ∑ u : Move, embeddedUnit f (headPair u) (tailPair u) := by
  have he (a b d : Bool) :
      edgePipe (f false) (f true) (lane a) b d =
        embeddedUnit f (headPair (a,b,d)) (tailPair (a,b,d)) := by
    cases b <;> cases d <;> exact edge_site _ _ _ _ _
  rw [conduct,pipe_expand,pipe_expand]
  conv_rhs => rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [Fintype.sum_prod_type,← he]
  rfl

def jump (m : Table (X × Bool)) (f : Bool ↪ X) (u : Move) : ℝ :=
  (panel (pull (both f) m) (headPair u) (tailPair u)).re

theorem conduct_moment (h : Rep m) (f : Bool ↪ X) :
    (moment m (conduct (f false) (f true))).re = ∑ u, jump m f u := by
  simp only [conduct_moves f,moment_sum,Complex.re_sum,embeddedUnit,h.embed,
    ← panel_moment (h.pulled _),jump]

def rowDiag (v : Row X → ℂ) : Op (X × Bool) := Matrix.diagonal (v ∘ (bits X).symm)

theorem diag_bits (v : Row X → ℂ) (σ τ : Row X) :
    rowDiag v (bits X σ) (bits X τ) = if σ = τ then v σ else 0 := by
  simp [rowDiag,Matrix.diagonal_apply]

theorem diag_act (v : Row X → ℂ) (ψ : Wave (X × Bool)) (σ : Row X) :
    (rowDiag v *ᵥ ψ) (bits X σ) = v σ * ψ (bits X σ) := by
  simp [rowDiag,Matrix.mulVec_diagonal]

theorem diag_moment (h : Rep m) (v : Row X → ℂ) :
    moment m (rowDiag v) = ∑ σ, v σ * (law m σ : ℂ) := by
  rw [moment_panel]
  simp [diag_bits,ite_mul,law_complex h]

def tileValue (v : Tile → ℂ) := ∑ a, v a • ket a a

theorem site_value (x : X) (v : Tile → ℂ) :
    onSite x (tileValue v) = rowDiag (fun σ => v (σ x)) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext α
  obtain ⟨σ,rfl⟩ := (bits X).surjective α
  have he (a : Tile) : (onSite x (ket a a) *ᵥ ψ) (bits X σ) =
      if σ x = a then ψ (bits X σ) else 0 := by
    rw [site_action]
    split
    · rename_i ha
      subst a
      rw [Function.update_eq_self]
    · rfl
  rw [diag_act,onSite,tileValue,extend_sum]
  simp only [extend_smul]
  simp only [← show ∀ A, onSite x A = extendOp (rung x) A from fun _ => rfl,
    Matrix.sum_mulVec,Finset.sum_apply,Matrix.smul_mulVec,Pi.smul_apply,he,smul_eq_mul]
  simp [mul_ite]

theorem number_diagonal (x : X) :
    conduct x x = rowDiag (fun σ => (tileN (σ x) : ℂ)) := by
  have ht : tileNum = tileValue (fun a => (tileN a : ℂ)) := by
    simp [tileNum,tileValue,tile_sum,tileN,two_smul]
  rw [conduct_diag,ht,site_value]

theorem fold_number (X : Type) [Fintype X] :
    foldOp (numOp (X × Bool)) = rowDiag (fun σ => (totalN σ : ℂ)) := by
  have he : numOp (X × Bool) = ∑ x : X, duplex x x := by rw [numOp,Fintype.sum_prod_type]; rfl
  rw [he,show foldOp (∑ x : X, duplex x x) = ∑ x, foldOp (duplex x x) from act_sum _ _ _]
  simp_rw [fold_duplex,number_diagonal]
  ext α β
  obtain ⟨σ,rfl⟩ := (bits X).surjective α
  obtain ⟨τ,rfl⟩ := (bits X).surjective β
  by_cases hh : σ = τ <;> simp [Matrix.sum_apply,diag_bits,hh,totalN]

end Moves

section Bill

abbrev BoxTable (L : ℕ) := Table (Site L × Bool)
abbrev Law (L : ℕ) := Row (Site L) → ℝ

def edge (L : ℕ) (x : Site L) (a : Bool) := pairEmb (neighbor_ne L x a)
def valN {X : Type} [Fintype X] (p : Row X → ℝ) : ℝ := ∑ σ, totalN σ * p σ
def score {L : ℕ} (m : BoxTable L) := ∑ x, ∑ a, ∑ u, jump m (edge L x a) u

def doubleEnergy (t μ : ℝ) {L : ℕ} (m : BoxTable L) :=
  -2*t*score m - μ*valN (law m)

variable {X : Type} [Fintype X] {t μ : ℝ} {L : ℕ} {m : BoxTable L} {r : Table Layers}

theorem layer_conduct (m : Table (X × Bool)) (x y : X) :
    ∑ b : Bool, pair (pull (layer X b) (physical m)) x y = (moment m (conduct x y)).re := by
  rw [← fold_duplex,duplex,foldOp,act_sum,moment_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [pair,pull_apply,relabel_cons,relabel_nil,layer_apply,physical,basisChange,hop_word]

theorem number_value {n : Table (X × Bool)} (h : Rep n) :
    ∑ x, (moment n (conduct x x)).re = valN (law n) := by
  simp only [number_diagonal,diag_moment h,Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp [totalN,Finset.sum_mul]

theorem double_eq (t μ : ℝ) (h : Rep m) :
    doubleEnergy t μ m = ∑ b, total t μ L (pull (layer (Site L) b) (physical m)) := by
  have he (x : Site L) (a) : (moment m (conduct x (x + project L (step a)))).re =
      ∑ u, jump m (edge L x a) u := conduct_moment h (edge L x a)
  rw [doubleEnergy,← number_value h]
  simp only [total,Finset.sum_sub_distrib,← Finset.mul_sum]
  have h₁ : ∀ f : Bool → Site L → Bool → ℝ,
      ∑ b, ∑ x, ∑ a, f b x a = ∑ x, ∑ a, ∑ b, f b x a := by
    intro f
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
  rw [h₁,Finset.sum_comm (s := Finset.univ (α := Bool)) (t := Finset.univ (α := Site L))]
  simp only [layer_conduct,he,score]

theorem pull_ensemble {Y : Type} [Fintype Y] {n : Table X} (h : n ∈ ensembles X) (f : Y ↪ X) :
    pull f n ∈ ensembles Y := by
  have hr : Rep n := ensemble_family h
  exact (hr.pulled f).normal (by rw [pull_apply,relabel_nil,ensemble_empty h])

theorem double_lower (t μ : ℝ) (h : m ∈ ensembles (Site L × Bool)) :
    -(2*volume L)*boxPressure t μ L ≤ doubleEnergy t μ m := by
  obtain ⟨ψ,hψ⟩ := exists_ground t μ L
  have he : ∑ _b : Bool, energy t μ L ψ = -(2*volume L)*boxPressure t μ L := by
    rw [Fintype.sum_bool,hψ.pressure]
    have hv := (volume_pos L).ne'
    field_simp
    ring
  rw [← he,double_eq t μ (ensemble_family h)]
  exact Finset.sum_le_sum fun b _ => hψ.le_total (pull_ensemble (physical_ensemble h) _)

theorem face_energy (h : Joint t μ r) (f : Site L ↪ Cell) :
    doubleEnergy t μ (face r f) = ∑ b, total t μ L (pull f (marginal r b)) := by
  rw [double_eq t μ (ensemble_family (face_ensemble h.1.1 f)),face,physical_folded (h.1.1.rep _)]
  apply Finset.sum_congr rfl
  intro b _
  rw [marginal,pull_comp,pull_comp]
  rfl

theorem face_upper (h : Joint t μ r) (L : ℕ) :
    doubleEnergy t μ (face r (liftSite L)) ≤ 2 * (volume L * (-pressure t μ) +
      8 * |t| * (L+3:ℝ)) := by
  have he (b) : total t μ L (pull (liftSite L) (marginal r b)) ≤ volume L * (-pressure t μ) +
      8 * |t| * (L+3:ℝ) := by
    rw [← (h.2 b).pressure]
    exact seam_total t μ L (h.2 b).1
  rw [face_energy h,Fintype.sum_bool,two_mul]
  exact add_le_add (he _) (he _)

theorem jump_root (p : Row X → ℝ) (f : Bool ↪ X) (u : Move) :
    jump (rootState p) f u = affinity p f (headPair u) (tailPair u) := by
  rw [jump,affinity_eq,Complex.ofReal_re]

theorem jump_dominate {n : Table (X × Bool)} (h : Rep n) (f : Bool ↪ X) (u : Move) :
    jump n f u ≤ jump (rootState (law n)) f u := by
  rw [jump_root]
  exact (Complex.re_le_norm _).trans (panel_affinity h _ _ _)

theorem score_dominate (h : Rep m) : score m ≤ score (rootState (law m)) :=
  Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
    jump_dominate h _ _

end Bill

section Torus

variable {X Y : Type} [Fintype X] [Fintype Y] {t μ : ℝ} {L : ℕ}
  {m : BoxTable L} {r : Table Layers}

def translateBox (z : Site L) (m : BoxTable L) :=
  pull (both (Equiv.addLeft z).toEmbedding) m

def Toric (m : BoxTable L) : Prop := ∀ z, translateBox z m = m

def torus (r : Table Layers) (L : ℕ) : BoxTable L :=
  block L fun z => translateBox z (face r (liftSite L))

theorem torus_mem (h : Valid r) (L : ℕ) : torus r L ∈ ensembles (Site L × Bool) :=
  block_mem convex_closedConvexHull L _ fun _ => pull_ensemble (face_ensemble h _) _

omit [Fintype X] in
theorem block_apply (L : ℕ) (f : Site L → Table X) (w : Word X) :
    block L f w = block L (fun z => f z w) := by
  simp only [block,Finset.sum_apply,Pi.smul_apply]

theorem torus_toric (r : Table Layers) (L : ℕ) : Toric (torus r L) := by
  intro z
  funext w
  rw [translateBox,pull_apply,torus,block_apply,block_apply]
  refine Fintype.sum_equiv (Equiv.addRight z) _ _ (fun i => ?_)
  simp only [Equiv.coe_addRight,translateBox,pull_apply,relabel_comp]
  have he : (both (Equiv.addLeft i).toEmbedding ∘ both (Equiv.addLeft z).toEmbedding) =
      ⇑(both (Equiv.addLeft (i+z)).toEmbedding) := by
    funext j
    change (i + (z + j.1),j.2) = (i + z + j.1,j.2)
    rw [add_assoc]
  rw [he]

theorem edge_translate (z x : Site L) (a : Bool) :
    (edge L x a).trans (Equiv.addLeft z).toEmbedding = edge L (z+x) a := by
  ext i : 1
  cases i
  · rfl
  · exact (add_assoc _ _ _).symm

theorem jump_translate (m : BoxTable L) (z x : Site L) (a : Bool) (u : Move) :
    jump (translateBox z m) (edge L x a) u = jump m (edge L (z+x) a) u := by
  rw [jump,translateBox,pull_comp,both_trans,edge_translate]
  rfl

theorem Toric.jump (h : Toric m) (x : Site L) (a : Bool) (u : Move) :
    XY.jump m (edge L x a) u = XY.jump m (edge L 0 a) u := by
  simpa only [h x,add_zero] using (jump_translate m x 0 a u).symm

def rowPerm (e : Equiv.Perm X) : Equiv.Perm (Row X) := Equiv.arrowCongr e.symm (Equiv.refl _)

theorem valN_perm {n : Table (X × Bool)} (hm : Rep n) (e : Equiv.Perm X) :
    valN (law (pull (both e.toEmbedding) n)) = valN (law n) := by
  rw [valN,valN,← (rowPerm e).symm.sum_comp (fun σ => (totalN σ : ℝ) * law n σ)]
  apply Finset.sum_congr rfl
  intro σ _
  have hh : σ ∘ e.symm ∘ e = σ := by ext; simp
  have hN : totalN σ = totalN (σ ∘ e.symm) := by
    unfold totalN
    exact Fintype.sum_equiv e _ _ fun i => by simp
  have hp := panel_complete hm e.toEmbedding e.surjective (σ ∘ e.symm) (σ ∘ e.symm)
  simp only [Equiv.coe_toEmbedding,Function.comp_assoc,hh] at hp
  unfold law
  rw [hp,hN]
  rfl

theorem valN_translate (hm : Rep m) (z : Site L) :
    valN (law (translateBox z m)) = valN (law m) := valN_perm hm (Equiv.addLeft z)

theorem double_translate (t μ : ℝ) (hm : Rep m) (z : Site L) :
    doubleEnergy t μ (translateBox z m) = doubleEnergy t μ m := by
  have hs : score (translateBox z m) = score m :=
    Fintype.sum_equiv (Equiv.addLeft z) _ _ fun x => by simp only [jump_translate,Equiv.coe_addLeft]
  rw [doubleEnergy,doubleEnergy,hs,valN_translate hm]

theorem block_sum {ι : Type} [Fintype ι] (f : Site L → ι → ℝ) :
    ∑ i, block L (fun z => f z i) = block L (fun z => ∑ i, f z i) := by
  simp only [block,Finset.smul_sum]
  rw [Finset.sum_comm]

theorem block_mul (c : ℝ) (f : Site L → ℝ) :
    c * block L f = block L (fun z => c * f z) := by
  simp only [block,smul_eq_mul,Finset.mul_sum,mul_left_comm c]

theorem double_block (t μ : ℝ) (f : Site L → BoxTable L) :
    doubleEnergy t μ (block L f) = block L (fun z => doubleEnergy t μ (f z)) := by
  have he (w : Word (Site L × Bool)) :
      (block L f w).re = block L (fun z => (f z w).re) := by
    rw [block_apply]
    simp only [block,Complex.re_sum,Complex.smul_re]
  simp only [doubleEnergy,score,jump,valN,law,panel,pull_apply,he,block_mul,block_sum]
  simp only [block,smul_sub,Finset.sum_sub_distrib]

theorem torus_upper (h : Joint t μ r) (L : ℕ) :
    doubleEnergy t μ (torus r L) ≤ 2 * (volume L * (-pressure t μ) +
      8 * |t| * (L+3:ℝ)) := by
  rw [torus,double_block]
  simp only [double_translate t μ (ensemble_family (face_ensemble h.1.1 _)),block_const]
  exact face_upper h L

end Torus

section Seams

variable {X : Type} [Fintype X] {L : ℕ} {r : Table Layers}

def seamCost (L : ℕ) (x : Cell) (z : Site L) : ℝ :=
  if liftSite L (z + project L x) = liftSite L z + x then 0 else 2

theorem seamCost_nonneg (L : ℕ) (x : Cell) (z : Site L) : 0 ≤ seamCost L x z := by
  unfold seamCost
  split <;> norm_num

theorem seamCost_step (L : ℕ) (a : Bool) (x : Cell) (z : Site L) :
    |seamCost L (x+step a) z - seamCost L x z| ≤
      if seam L (z+project L x) a then 2 else 0 := by
  split
  · unfold seamCost
    split <;> split <;> norm_num
  · rename_i h
    simp only [seamCost,project_add,← add_assoc,off_seam _ _ h,add_left_inj,
      sub_self,abs_zero,le_refl]

theorem seamCost_change (a : Bool) (x : Cell) (L : ℕ) :
    |block L (seamCost L (x+step a)) - block L (seamCost L x)| ≤ 2 / (L+3:ℝ) := by
  have he : ∑ z, (if seam L (z+project L x) a then (2:ℝ) else 0) = (L+3:ℝ)*2 :=
    (Equiv.sum_comp (Equiv.addRight (project L x))
      (fun z => if seam L z a then (2:ℝ) else 0)).trans (seam_sum a 2)
  rw [block_formula,block_formula,← sub_div,← Finset.sum_sub_distrib,abs_div,
    abs_of_pos (volume_pos L)]
  refine (div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun z _ => seamCost_step L a x z).trans_eq he))
    (volume_pos L).le).trans_eq ?_
  rw [volume_eq]
  field_simp

theorem seamCost_limit (x : Cell) : Tendsto (fun L => block L (seamCost L x)) atTop (𝓝 0) := by
  let good (y : Cell) := Tendsto (fun L => block L (seamCost L y)) atTop (𝓝 0)
  have hg (a : Bool) (y : Cell) : good (y+step a) = good y := by
    have ht : Tendsto (fun L : ℕ => 2 / (L+3:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 3 tendsto_natCast_atTop_atTop)
    have hd : Tendsto (fun L => block L (seamCost L (y+step a)) - block L (seamCost L y))
        atTop (𝓝 0) := squeeze_zero_norm (seamCost_change a y) ht
    exact propext ⟨fun h => by simpa [good] using (show Tendsto _ _ _ from
      Tendsto.sub (show Tendsto (fun L => block L (seamCost L (y+step a))) atTop (𝓝 0) from h) hd),
      fun h => by simpa [good] using hd.add h⟩
  change good x
  rw [constant_of_steps good hg x]
  have h0 (L : ℕ) : seamCost L 0 = fun _ => 0 := by ext; simp [seamCost]
  simp [good,h0,block_const]

def reduction (L : ℕ) (f : X ↪ Cell) (hi : Function.Injective (project L ∘ f)) :
    X ↪ Site L := ⟨_,hi⟩

def onTorus (m : BoxTable L) (f : X ↪ Cell) : Table (X × Bool) :=
  fun w => m (relabel (fun k => (project L (f k.1), k.2)) w)

omit [Fintype X] in
theorem onTorus_eq (m : BoxTable L) (f : X ↪ Cell) (hi : Function.Injective (project L ∘ f)) :
    onTorus m f = pull (both (reduction L f hi)) m := rfl

def frameAt (L : ℕ) (f : X ↪ Cell) (hi : Function.Injective (project L ∘ f))
    (z : Site L) := ((reduction L f hi).trans (Equiv.addLeft z).toEmbedding).trans (liftSite L)

theorem torus_formula (h : Valid r) (f : X ↪ Cell) (hi : Function.Injective (project L ∘ f))
    (w : Word (X × Bool)) :
    onTorus (torus r L) f w = block L (fun z => face r (frameAt L f hi z) w) := by
  rw [onTorus_eq _ _ hi,pull_apply,torus,block_apply]
  congr 1
  funext z
  change pull (both (reduction L f hi)) (translateBox z (face r (liftSite L))) w = _
  rw [translateBox,pull_comp,both_trans,face_pull h]
  rfl

theorem torus_error (h : Stationary layers r) (f : X ↪ Cell)
    (hi : Function.Injective (project L ∘ f)) (w : Word (X × Bool)) :
    ‖onTorus (torus r L) f w - face r f w‖ ≤ ∑ i, block L (seamCost L (f i)) := by
  rw [torus_formula h.1 f hi,block_sum (fun z i => seamCost L (f i) z)]
  have eq : ∀ (g : Site L → ℂ) (a : ℂ), block L g - a = block L (fun z => g z - a) := by
    intro g a
    conv => lhs; rhs; rw [← block_const L a]
    simp only [block,smul_sub,Finset.sum_sub_distrib]
  rw [eq]
  refine (norm_block L _).trans (block_le L ?_)
  intro z
  by_cases he : ∀ i, liftSite L (z + project L (f i)) = liftSite L z + f i
  · have hf : frameAt L f hi z = moveFrame f (liftSite L z) := by
      ext i : 1
      exact he i
    rw [hf,face_shift h,sub_self,norm_zero]
    exact Finset.sum_nonneg fun i _ => seamCost_nonneg _ _ _
  push Not at he
  obtain ⟨i,hi'⟩ := he
  refine (norm_sub_le _ _).trans ((add_le_add (ensemble_bound (face_ensemble h.1 _) _)
    (ensemble_bound (face_ensemble h.1 _) _)).trans ?_)
  refine le_trans ?_ (Finset.single_le_sum (f := fun j => seamCost L (f j) z)
    (fun j _ => seamCost_nonneg _ _ _) (Finset.mem_univ i))
  norm_num [seamCost,hi']

theorem onTorus_limit (h : Stationary layers r) (f : X ↪ Cell) (w : Word (X × Bool)) :
    Tendsto (fun L => onTorus (torus r L) f w) atTop (𝓝 (face r f w)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hz : Tendsto (fun L => ∑ i, block L (seamCost L (f i))) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun i _ => seamCost_limit (f i))
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ((project_eventually_injective f).mono fun _ hi => torus_error h f hi w) hz

end Seams

section Slack

variable {X : Type} [Fintype X] {t μ : ℝ} {L : ℕ}
  {m : BoxTable L} {r : Table Layers}

theorem panel_ext {n n' : Table (X × Bool)} (hn : Rep n) (hn' : Rep n')
    (he : ∀ σ τ, panel n σ τ = panel n' σ τ) : n = n' := by
  funext w
  rw [← hn.word,← hn'.word,moment_panel,moment_panel n']
  simp only [he]

theorem root_perm_eq {p q : Row X → ℝ} (e : Equiv.Perm X)
    (h : ∀ σ, q (σ ∘ e) = p σ) :
    pull (both e.toEmbedding) (rootState p) = rootState q := by
  apply panel_ext ((rep_root p).pulled _) (rep_root q)
  intro σ τ
  obtain ⟨a,rfl⟩ := (rowPerm e).surjective σ
  obtain ⟨b,rfl⟩ := (rowPerm e).surjective τ
  change panel _ (a ∘ e.toEmbedding) (b ∘ e.toEmbedding) = panel _ (a ∘ e) (b ∘ e)
  rw [panel_complete (rep_root p) _ e.surjective,root_panel,root_panel,h,h]

theorem Toric.law (h : Toric m) (hm : Rep m) (z : Site L) (σ : Row (Site L)) :
    XY.law m (σ ∘ Equiv.addLeft z) = XY.law m σ := by
  have he := panel_complete hm (Equiv.addLeft z).toEmbedding (Equiv.addLeft z).surjective σ σ
  change panel (translateBox z m) _ _ = _ at he
  rw [h z] at he
  exact congrArg Complex.re he

theorem Toric.root (h : Toric m) (hm : Rep m) : Toric (rootState (XY.law m)) :=
  fun z => root_perm_eq _ (h.law hm z)

def slack (t μ : ℝ) (L : ℕ) := (boxPressure t μ L - pressure t μ + 8*|t|/(L+3:ℝ))/t

theorem slack_zero (t μ : ℝ) : Tendsto (slack t μ) atTop (𝓝 0) := by
  have ht := (((box_pressure_limit t μ).sub (tendsto_const_nhds (x := pressure t μ))).add
    (boundary_zero t)).div_const t
  simpa only [sub_self,add_zero,zero_div] using! ht

structure ProbLaw {X : Type} [Fintype X] (p : Row X → ℝ) : Prop where
  nonneg : ∀ σ, 0 ≤ p σ
  mass : ∑ σ, p σ = 1

theorem prob_law {n : Table (X × Bool)} (h : n ∈ ensembles (X × Bool)) : ProbLaw (law n) :=
  ⟨law_nonneg (ensemble_family h),law_sum h⟩

theorem score_upper (ht : 0 < t) (h : Joint t μ r) {q : Law L} (hq : ProbLaw q)
    (hn : valN q = valN (law (torus r L))) :
    score (rootState q) - score (torus r L) ≤ volume L * slack t μ L := by
  have hl := double_lower (L := L) t μ (root_ensemble hq.nonneg hq.mass)
  have hu := torus_upper h L
  rw [doubleEnergy,root_law hq.nonneg,hn] at hl
  rw [doubleEnergy] at hu
  rw [slack,← mul_div_assoc,le_div_iff₀ ht,mul_add,← mul_div_assoc]
  have he : volume L * (8*|t|)/(L+3:ℝ) = 8*|t| *(L+3:ℝ) := by
    rw [volume_eq]
    field_simp
  rw [he]
  linarith only [hl,hu]

theorem score_gain (ht : 0 < t) (h : Joint t μ r) {q : Law L} (hq : ProbLaw q)
    (hn : valN q = valN (law (torus r L))) :
    score (rootState q) - score (rootState (law (torus r L))) ≤ volume L * slack t μ L :=
  le_trans (sub_le_sub_left (score_dominate (ensemble_family (torus_mem h.1.1 L))) _)
    (score_upper ht h hq hn)

theorem jump_gap (ht : 0 < t) (h : Joint t μ r) (x : Site L) (a : Bool) (u : Move) :
    jump (rootState (law (torus r L))) (edge L x a) u - jump (torus r L) (edge L x a) u ≤
    slack t μ L := by
  let n := torus r L
  have hm := torus_mem h.1.1 L
  have hv : Rep n := ensemble_family hm
  have hi := torus_toric r L
  let d (z : Site L) (b : Bool) (v : Move) :=
    jump (rootState (law n)) (edge L z b) v - jump n (edge L z b) v
  have hd (z b v) : 0 ≤ d z b v := sub_nonneg.mpr (jump_dominate hv _ _)
  have he (z : Site L) : d x a u = d z a u := by
    unfold d n
    rw [hi.jump x,hi.jump z,(hi.root hv).jump x,(hi.root hv).jump z]
  rw [← mul_le_mul_iff_right₀ (volume_pos L)]
  have hs : volume L * d x a u ≤ score (rootState (law n)) - score n := by
    unfold score
    simp only [← Finset.sum_sub_distrib]
    rw [show volume L * d x a u = ∑ _z : Site L, d x a u by simp [volume]]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [he z]
    exact le_trans (Finset.single_le_sum (f := d z a) (fun v _ => hd z a v) (Finset.mem_univ u))
      (Finset.single_le_sum (f := fun b => ∑ v, d z b v)
        (fun b _ => Finset.sum_nonneg fun v _ => hd z b v) (Finset.mem_univ a))
  exact hs.trans (score_upper ht h (prob_law hm) rfl)

end Slack

end XY

module

public import Mathlib.Analysis.Matrix.Order
public import XY.Pressure

/-!
# Matrix units, density matrices and local changes of basis
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY

section Tables

abbrev Table (X : Type) := Word X → ℂ

def Valid {X : Type} (m : Table X) : Prop :=
  ∀ (Y : Type) [Fintype Y] (f : Y ↪ X), (fun w => m (relabel f w)) ∈ ensembles Y

structure Shifts (X : Type) where
  τ : Cell → X → X
  zero : ∀ i, τ 0 i = i
  add : ∀ x y i, τ x (τ y i) = τ (x+y) i
  free : ∀ i, Function.Injective (fun x => τ x i)

def plane : Shifts Cell where
  τ x i := x+i
  zero := zero_add
  add := fun x y i => (add_assoc x y i).symm
  free := fun _ _ _ => add_right_cancel

abbrev Layers := Cell × Bool

def layers : Shifts Layers where
  τ x i := (x+i.1,i.2)
  zero := by rintro ⟨x,b⟩; simp
  add := by intros; simp [add_assoc]
  free := fun _ _ _ h => add_right_cancel (congrArg Prod.fst h)

variable {X Y : Type} {m n : Table X} {S : Shifts X}

def Shifts.word (S : Shifts X) (x : Cell) (w : Word X) := relabel (S.τ x) w

theorem Shifts.inj (S : Shifts X) (x : Cell) : Function.Injective (S.τ x) := by
  intro i j he
  simpa only [S.add,neg_add_cancel,S.zero] using congrArg (S.τ (-x)) he

theorem Shifts.comp (S : Shifts X) (x y : Cell) (w : Word X) :
    S.word x (S.word y w) = S.word (x+y) w := by
  simp only [Shifts.word,relabel_comp,Function.comp_def,S.add]

@[simp] theorem Shifts.nil (S : Shifts X) (x : Cell) : S.word x [] = [] := rfl

@[simp] theorem Shifts.origin (S : Shifts X) (w : Word X) : S.word 0 w = w := by
  have he : S.τ 0 = id := funext S.zero
  rw [Shifts.word,he,relabel_id]

def Stationary (S : Shifts X) (m : Table X) : Prop :=
  Valid m ∧ ∀ x w, m (S.word x w) = m w

def ErgodicTable (S : Shifts X) (m : Table X) : Prop :=
  Stationary S m ∧ ∀ u v, Stationary S u → Stationary S v →
    (∀ w, m w = (u w + v w)/2) → u = v

theorem Local.valid {ω : State} (h : Local ω) : Valid ω := h
theorem TI.stationary {ω : State} (h : TI ω) : Stationary plane ω := h

def sites (w : Word X) := (w.map Prod.fst).toFinset

theorem mem_sites {z : X × Bool} {w : Word X} (hz : z ∈ w) : z.1 ∈ sites w :=
  List.mem_toFinset.mpr (List.mem_map.mpr ⟨z,hz,rfl⟩)

def inPatch (F : Finset X) : F ↪ X := Function.Embedding.subtype _

theorem local_word {F : Finset X} {w : Word X} (h : sites w ⊆ F) :
    ∃ v, relabel (inPatch F) v = w :=
  lift_word (inPatch F) w (fun z hz => ⟨⟨z.1,h (mem_sites hz)⟩,rfl⟩)

theorem Valid.bound (h : Valid m) (w : Word X) : ‖m w‖ ≤ 1 := by
  obtain ⟨v,hv⟩ := local_word (w := w) (Finset.Subset.refl _)
  rw [← hv]
  exact ensemble_bound (h _ _) v

theorem ensemble_empty [Fintype X] (h : m ∈ ensembles X) : m [] = 1 := by
  refine ensemble_induction h (fun m => m [] = 1)
    (isClosed_eq (continuous_apply _) continuous_const) ?_ ?_
  · intro u hu v hv a b _ _ hab
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, hu, hv, mul_one,
      ← Complex.ofReal_add, hab, Complex.ofReal_one]
  · intro ψ hψ
    simp [pureMoments,ev_one,hψ]

theorem Valid.unit (h : Valid m) : m [] = 1 :=
  ensemble_empty (m := fun w => m (relabel (inPatch (∅ : Finset X)) w)) (h _ (inPatch ∅))

theorem Valid.restrict (h : Valid m) (f : Y ↪ X) :
    Valid (fun w => m (relabel f w)) := by
  intro Z _ g
  simp only [relabel_comp]
  exact h Z (g.trans f)

theorem valid_closed : IsClosed {m : Table X | Valid m} := by
  unfold Valid
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun f =>
    isClosed_closedConvexHull.preimage (continuous_relabel f)

theorem stationary_closed (S : Shifts X) : IsClosed {m | Stationary S m} := by
  unfold Stationary
  rw [Set.ofPred_and]
  refine valid_closed.inter ?_
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun w =>
    isClosed_eq (continuous_apply _) (continuous_apply _)

def unitTables (X : Type) := Set.univ.pi fun _ : Word X => Metric.closedBall (0 : ℂ) 1

theorem table_compact (X : Type) : IsCompact (unitTables X) :=
  isCompact_univ_pi fun _ => isCompact_closedBall _ _

theorem Valid.mem (h : Valid m) : m ∈ unitTables X := by
  intro w _
  simpa using h.bound w

theorem stationary_compact (S : Shifts X) : IsCompact {m | Stationary S m} :=
  (table_compact X).of_isClosed_subset (stationary_closed S) fun _ h => h.1.mem

theorem valid_convex : Convex ℝ {m : Table X | Valid m} := by
  intro u hu v hv a b ha hb hab Y _ f
  exact convex_closedConvexHull (hu Y f) (hv Y f) ha hb hab

theorem stationary_convex (S : Shifts X) : Convex ℝ {m | Stationary S m} := by
  intro u hu v hv a b ha hb hab
  refine ⟨valid_convex hu.1 hv.1 ha hb hab,?_⟩
  intro x w
  simp only [Pi.add_apply, Pi.smul_apply, hu.2 x w, hv.2 x w]

end Tables

section Ensembles

open scoped ComplexOrder MatrixOrder
open Matrix

variable {X Y ι κ : Type} [Fintype X] [Fintype ι] [Fintype κ] {m : Table X}

def family (ψ : ι → Wave X) : Table X := ∑ i, pureMoments (ψ i)

theorem family_apply (ψ : ι → Wave X) (w : Word X) : family ψ w = ∑ i, ev (ψ i) (wordOp w) :=
  Finset.sum_apply _ _ _

theorem family_empty (ψ : ι → Wave X) : family ψ [] = (∑ i, mass (ψ i) : ℝ) := by
  simp [family_apply,ev_one]

theorem family_add (ψ : ι → Wave X) (φ : κ → Wave X) :
    family (Sum.elim ψ φ) = family ψ + family φ := by simp [family,Fintype.sum_sum_type]

theorem family_scale (ψ : ι → Wave X) {c : ℝ} (hc : 0 ≤ c) :
    family (fun i => (Real.sqrt c : ℂ) • ψ i) = c • family ψ := by
  funext w
  simp only [family_apply, ev_scale, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hc, Pi.smul_apply, Finset.smul_sum]

theorem family_normal (ψ : ι → Wave X) (h : family ψ [] = 1) : family ψ ∈ ensembles X := by
  choose φ hφ he using fun i => pure_normalize (ψ i)
  have hw : ∑ i, mass (ψ i) = 1 := by rw [family_empty] at h; exact_mod_cast h
  rw [family]
  simp_rw [he]
  exact convex_closedConvexHull.sum_mem (fun i _ => mass_nonneg _) hw
    (fun i _ => pure_ensemble (hφ i))

theorem family_gram (ψ : ι → Wave X) (w : Word X) :
    family ψ w = ∑ σ, ∑ τ, (((Matrix.of ψ)ᴴ * Matrix.of ψ) σ τ * wordOp w σ τ) := by
  simp only [family_apply,ev,Matrix.mulVec,dotProduct,Matrix.mul_apply,
    Matrix.conjTranspose_apply, of_apply, starRingEnd_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem compress (ψ : ι → Wave X) : ∃ φ : Config X → Wave X, family ψ = family φ := by
  obtain ⟨A,hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (posSemidef_conjTranspose_mul_self (Matrix.of ψ)).nonneg
  refine ⟨fun i => A i,?_⟩
  funext w
  rw [family_gram,family_gram,hA]
  rfl

theorem family_compact (X : Type) [Fintype X] :
    IsCompact (family '' {ψ : Config X → Wave X | family ψ [] = 1}) := by
  have hc : Continuous (family (ι := Config X) (X := X)) := by
    refine continuous_pi fun w => ?_
    simp only [family_apply]
    exact continuous_finsetSum _ fun i _ => (continuous_ev _).comp (continuous_apply i)
  refine IsCompact.image ?_ hc
  refine (isCompact_univ_pi fun _ : Config X =>
    isCompact_univ_pi fun _ : Config X => isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
    (isClosed_eq ((continuous_apply _).comp hc) continuous_const) ?_
  intro ψ h i _ σ _
  have hw : ∑ j, mass (ψ j) = 1 := by
    change family ψ [] = 1 at h
    rw [family_empty] at h; exact_mod_cast h
  have hi := Finset.single_le_sum (s := Finset.univ) (f := fun j => mass (ψ j))
    (fun _ _ => mass_nonneg _) (Finset.mem_univ i)
  have hs := Finset.single_le_sum (s := Finset.univ) (f := fun τ => ‖ψ i τ‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ σ)
  rw [Metric.mem_closedBall, dist_zero_right]
  change ‖ψ i σ‖ ^ 2 ≤ mass (ψ i) at hs
  nlinarith

theorem ensemble_family (h : m ∈ ensembles X) : ∃ ψ : Config X → Wave X, m = family ψ := by
  suffices m ∈ family '' {ψ : Config X → Wave X | family ψ [] = 1} by
    obtain ⟨ψ,_,he⟩ := this
    exact ⟨ψ,he.symm⟩
  refine ensemble_induction h
    (fun u => u ∈ family '' {ψ : Config X → Wave X | family ψ [] = 1})
    (family_compact X).isClosed ?_ ?_
  · rintro _ ⟨ψ,hψ,rfl⟩ _ ⟨φ,hφ,rfl⟩ a b ha hb hab
    obtain ⟨ξ,he⟩ := compress (Sum.elim (fun i => (Real.sqrt a : ℂ) • ψ i)
      (fun i => (Real.sqrt b : ℂ) • φ i))
    rw [family_add,family_scale ψ ha,family_scale φ hb] at he
    refine ⟨ξ,?_,he.symm⟩
    change family ξ [] = 1
    change family ψ [] = 1 at hψ
    change family φ [] = 1 at hφ
    simp [← he, hψ, hφ, Complex.real_smul, ← Complex.ofReal_add, hab]
  · intro ψ hψ
    obtain ⟨φ,he⟩ := compress (fun _ : Unit => ψ)
    have ha : family φ = pureMoments ψ := by rw [← he]; simp [family]
    exact ⟨φ,show family φ [] = 1 by rw [ha,ensemble_empty (pure_ensemble hψ)],ha⟩

def Rep (m : Table X) : Prop := ∃ ψ : Config X → Wave X, m = family ψ

theorem rep_family (ψ : ι → Wave X) : Rep (family ψ) := compress ψ

theorem Rep.normal (h : Rep m) (hn : m [] = 1) : m ∈ ensembles X := by
  obtain ⟨ψ,rfl⟩ := h
  exact family_normal ψ hn

theorem Rep.add {n : Table X} (h : Rep m) (k : Rep n) : Rep (m+n) := by
  obtain ⟨ψ,rfl⟩ := h
  obtain ⟨φ,rfl⟩ := k
  rw [← family_add]
  exact rep_family _

theorem Rep.scale (h : Rep m) {c : ℝ} (hc : 0 ≤ c) : Rep (c • m) := by
  obtain ⟨ψ,rfl⟩ := h
  rw [← family_scale _ hc]
  exact rep_family _

theorem rep_pure (ψ : Wave X) : Rep (pureMoments ψ) := by
  simpa [family] using rep_family (fun _ : Unit => ψ)

theorem Rep.restrict [Fintype Y] (h : Rep m) (f : Y ↪ X) :
    Rep (fun w => m (relabel f w)) := by
  obtain ⟨ψ,rfl⟩ := h
  let φ : (Config X × Config (Exterior f)) → Wave Y := fun p => slice f (ψ p.1) p.2
  have he : (fun w => family ψ (relabel f w)) = family φ := by
    funext w
    simp only [family, Finset.sum_apply, pure_slice f, Fintype.sum_prod_type, φ]
  rw [he]
  exact rep_family _

theorem Rep.sum {f : ι → Table X} (h : ∀ i, Rep (f i)) : Rep (∑ i, f i) := by
  choose ψ hψ using h
  have he : ∑ i, f i = family (fun p : ι × Config X => ψ p.1 p.2) := by
    simp_rw [hψ, family, Fintype.sum_prod_type]
  rw [he]
  exact rep_family _

end Ensembles

section Words

variable {X Y Z : Type} {m : Table X}

def adjW (w : Word X) := flipW w.reverse

@[simp] theorem adjW_adjW (w : Word X) : adjW (adjW w) = w := by
  simp [adjW,flipW, List.map_reverse,Function.comp_def]

@[simp] theorem adjW_nil : adjW ([] : Word X) = [] := rfl

@[simp] theorem relabel_append (f : X → Y) (w v : Word X) :
    relabel f (w++v) = relabel f w ++ relabel f v := List.map_append

@[simp] theorem adjW_append (w v : Word X) :
    adjW (w ++ v) = adjW v ++ adjW w := by simp [adjW, flipW]

theorem relabel_adjW (f : X → Y) (w : Word X) :
    relabel f (adjW w) = adjW (relabel f w) := by
  simp [adjW,flipW,relabel,List.map_reverse,Function.comp_def]

@[simp] theorem sites_append (w v : Word X) : sites (w ++ v) = sites w ∪ sites v := by
  simp [sites]

@[simp] theorem sites_adjW (w : Word X) : sites (adjW w) = sites w := by
  ext i
  simp [sites, adjW, flipW, Function.comp_def]

theorem sites_relabel (f : X → Y) (w : Word X) :
    sites (relabel f w) = (sites w).image f := by
  ext i
  simp [sites,relabel,Function.comp_def]

variable [Fintype X]

theorem word_adjW (w : Word X) : wordOp (adjW w) = (wordOp w)ᴴ := by
  induction w with
  | nil => simp
  | cons z w ih =>
    obtain ⟨x,b⟩ := z
    rw [show adjW ((x,b)::w) = adjW w ++ [(x,!b)] by simp [adjW, flipW]]
    simp [wordOp_append, ih, ladder_adj]

theorem ladder_word {x : X} (b : Bool) {w : Word X} (h : x ∉ sites w) :
    Commute (ladder x b) (wordOp w) := by
  induction w with
  | nil => simp
  | cons z w ih =>
    obtain ⟨y,c⟩ := z
    have he : x ≠ y ∧ x ∉ sites w := by simpa [sites] using h
    rw [wordOp_cons]
    exact Commute.mul_right (ladder_commute he.1 _ _) (ih he.2)

theorem separated_words {w v : Word X} (h : Disjoint (sites w) (sites v)) :
    Commute (wordOp w) (wordOp v) := by
  induction w with
  | nil => simp
  | cons z w ih =>
    obtain ⟨x,b⟩ := z
    rw [show sites ((x,b)::w) = insert x (sites w) by simp [sites],
      Finset.disjoint_insert_left] at h
    rw [wordOp_cons]
    exact Commute.mul_left (ladder_word b h.1) (ih h.2)

theorem ev_post (ψ : Wave X) (A B : Op X) :
    ev (A *ᵥ ψ) B = ev ψ (Aᴴ * B * A) := by
  rw [ev,ev,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  generalize hz : B *ᵥ (A *ᵥ ψ) = φ
  simp only [Matrix.mulVec,dotProduct,Matrix.conjTranspose_apply,Complex.star_def,
    Finset.mul_sum,map_sum,map_mul,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_comm,mul_left_comm]

theorem Rep.conj (h : Rep m) (w : Word X) : m (adjW w) = (starRingEnd ℂ) (m w) := by
  obtain ⟨ψ,rfl⟩ := h
  simp only [family_apply,word_adjW,ev_adjoint,map_sum]

theorem Rep.swap (h : Rep m) {u v : Word X} (hd : Disjoint (sites u) (sites v)) :
    m (u++v) = m (v++u) := by
  obtain ⟨ψ,rfl⟩ := h
  simp only [family_apply,wordOp_append,(separated_words hd).eq]

omit [Fintype X] in
theorem Valid.conj (h : Valid m) (w : Word X) : m (adjW w) = (starRingEnd ℂ) (m w) := by
  obtain ⟨v,hv⟩ := local_word (w := w) (Finset.Subset.refl _)
  rw [← hv, ← relabel_adjW]
  exact Rep.conj (ensemble_family (h _ _)) v

omit [Fintype X] in
theorem Valid.swap (h : Valid m) {u v : Word X} (hd : Disjoint (sites u) (sites v)) :
    m (u++v) = m (v++u) := by
  let F := sites u ∪ sites v
  obtain ⟨w,hw⟩ := local_word (F := F) (w := u) Finset.subset_union_left
  obtain ⟨z,hz⟩ := local_word (F := F) (w := v) Finset.subset_union_right
  rw [← hw,← hz,← relabel_append,← relabel_append]
  rw [← hw,← hz,sites_relabel,sites_relabel] at hd
  have h' : Disjoint (sites w) (sites z) := by
    exact Finset.disjoint_left.mpr fun i hi hj => Finset.disjoint_left.mp hd
      (Finset.mem_image_of_mem _ hi) (Finset.mem_image_of_mem _ hj)
  exact Rep.swap (ensemble_family (h _ (inPatch F))) h'

end Words

section Units

variable {X : Type} [Fintype X]

def letter {X : Type} (x : X) (a b : Bool) : Word X :=
  if a = b then [(x,a),(x,!a)] else [(x,a)]

theorem letter_action (x : X) (a b : Bool) (ψ : Wave X) (σ : Config X) :
    (wordOp (letter x a b) *ᵥ ψ) σ = if σ x = a then ψ (Function.update σ x b) else 0 := by
  cases a <;> cases b <;> simp [letter,← Matrix.mulVec_mulVec,ladder_apply]

def matrixList {X : Type} (σ τ : Config X) (l : List X) : Word X :=
  l.flatMap fun x => letter x (σ x) (τ x)

def matrixWord (σ τ : Config X) := matrixList σ τ (Finset.univ.toList)

theorem matrixList_action (σ τ : Config X) (ψ : Wave X) (α : Config X)
    (l : List X) (hl : l.Nodup) :
    (wordOp (matrixList σ τ l) *ᵥ ψ) α =
      if ∀ i ∈ l, α i = σ i then ψ (fun i => if i ∈ l then τ i else α i) else 0 := by
  induction l generalizing α with
  | nil => simp [matrixList]
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp hl
    rw [show matrixList σ τ (x::l) = letter x (σ x) (τ x) ++ matrixList σ τ l by
      simp [matrixList],wordOp_append, ← Matrix.mulVec_mulVec, letter_action,ih _ hl]
    have he : (∀ i ∈ l, Function.update α x (τ x) i = σ i) ↔ ∀ i ∈ l, α i = σ i := by
      apply forall_congr'
      intro i
      by_cases hi : i ∈ l
      · simp [hi,Function.update_of_ne (show i ≠ x by rintro rfl; contradiction)]
      · simp [hi]
    have hu : (fun i => if i ∈ l then τ i else Function.update α x (τ x) i) =
        (fun i => if i ∈ x::l then τ i else α i) := by
      funext i
      by_cases hi : i = x <;> simp [hi,Function.update_of_ne]
    rw [hu]
    simp only [he, List.forall_mem_cons, ← ite_and]

theorem unit_action (σ τ : Config X) (ψ : Wave X) (α : Config X) :
    (wordOp (matrixWord σ τ) *ᵥ ψ) α = if α = σ then ψ τ else 0 := by
  rw [matrixWord,matrixList_action _ _ _ _ _ (Finset.nodup_toList _)]
  simp [funext_iff]

theorem unit_entry (σ τ α β : Config X) :
    wordOp (matrixWord σ τ) α β = if α = σ ∧ β = τ then 1 else 0 := by
  have he := unit_action σ τ (Pi.single β 1) α
  simpa [Matrix.mulVec_single,Pi.single_apply,eq_comm,ite_and] using he

theorem matrix_expansion (A : Op X) :
    A = ∑ σ, ∑ τ, A σ τ • wordOp (matrixWord σ τ) := by
  ext α β
  simp [Matrix.sum_apply,unit_entry,ite_and,mul_ite]

theorem diff_add {Y : Type} (u v : Word Y) : diff (u++v) = diff u + diff v := by
  simp [diff]

def deltaBit (b : Bool) : ℤ := if b then 1 else 0

theorem diff_letter {Y : Type} (x : Y) (a b : Bool) :
    diff (letter x a b) = deltaBit a - deltaBit b := by
  cases a <;> cases b <;> norm_num [letter, deltaBit, diff]

def countBits (σ : Config X) : ℤ := ∑ x, deltaBit (σ x)

theorem diff_matrixWord (σ τ : Config X) :
    diff (matrixWord σ τ) = countBits σ - countBits τ := by
  have he (l : List X) :
      diff (matrixList σ τ l) = (l.map (fun i => deltaBit (σ i) - deltaBit (τ i))).sum := by
    induction l with
    | nil => simp [matrixList,diff]
    | cons i l ih =>
      rw [show matrixList σ τ (i::l) = letter i (σ i) (τ i) ++ matrixList σ τ l by
        simp [matrixList],diff_add,diff_letter,ih,List.map_cons,List.sum_cons]
  simp [matrixWord,he,countBits,Finset.sum_sub_distrib]

end Units

section Extension

open Matrix

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

def extendOp (f : X ↪ Y) (A : Op X) : Op Y :=
  Matrix.of fun σ τ => if (splitConfig f σ).1 = (splitConfig f τ).1 then A (σ ∘ f) (τ ∘ f) else 0

omit [Fintype X] [Fintype Y] in
theorem split_glue (f : X ↪ Y) (u : Config (Exterior f)) (σ : Config X) :
    splitConfig f (glue f u σ) = (u,σ) := (splitConfig f).apply_symm_apply (u,σ)

omit [Fintype X] [Fintype Y] in
@[simp] theorem glue_comp (f : X ↪ Y) (u : Config (Exterior f)) (σ : Config X) :
    glue f u σ ∘ f = σ := funext (glue_in f u σ)

theorem extend_entry (f : X ↪ Y) (A : Op X) (u v : Config (Exterior f)) (σ τ : Config X) :
    extendOp f A (glue f u σ) (glue f v τ) = if u=v then A σ τ else 0 := by
  simp only [extendOp,Matrix.of_apply,split_glue,glue_comp]

theorem extend_mulVec (f : X ↪ Y) (A : Op X) (ψ : Wave Y) (u : Config (Exterior f)) (σ : Config X) :
    (extendOp f A *ᵥ ψ) (glue f u σ) = (A *ᵥ slice f ψ u) σ := by
  rw [Matrix.mulVec,dotProduct,sum_slice f]
  simp [extend_entry,ite_mul,Matrix.mulVec,dotProduct,slice]

theorem extend_ev (f : X ↪ Y) (A : Op X) (ψ : Wave Y) :
    ev ψ (extendOp f A) = ∑ u, ev (slice f ψ u) A := by
  rw [ev,sum_slice f]
  simp only [extend_mulVec,ev,slice]

omit [Fintype X] in
theorem ext_glue {A B : Op Y} (f : X ↪ Y)
    (h : ∀ ψ u σ, (A *ᵥ ψ) (glue f u σ) = (B *ᵥ ψ) (glue f u σ)) : A = B := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext σ
  obtain ⟨⟨u,τ⟩,rfl⟩ := (splitConfig f).symm.surjective σ
  exact h ψ u τ

theorem extend_word (f : X ↪ Y) (w : Word X) :
    extendOp f (wordOp w) = wordOp (relabel f w) := by
  apply ext_glue f
  intro ψ u σ
  rw [extend_mulVec,word_slice]

@[simp] theorem extend_one (f : X ↪ Y) : extendOp f 1 = 1 := by
  simpa using extend_word f []

@[simp] theorem extend_zero (f : X ↪ Y) : extendOp f 0 = 0 := by
  ext; simp [extendOp]

theorem extend_mul (f : X ↪ Y) (A B : Op X) :
    extendOp f (A * B) = extendOp f A * extendOp f B := by
  apply ext_glue f
  intro ψ u σ
  have he : slice f (extendOp f B *ᵥ ψ) u = B *ᵥ slice f ψ u := funext (extend_mulVec f B ψ u)
  rw [extend_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,extend_mulVec,he]

theorem extend_add (f : X ↪ Y) (A B : Op X) :
    extendOp f (A+B) = extendOp f A + extendOp f B := by
  ext σ τ; simp [extendOp]; split <;> simp

theorem extend_sub (f : X ↪ Y) (A B : Op X) :
    extendOp f (A-B) = extendOp f A - extendOp f B := by
  ext σ τ; simp [extendOp]; split <;> simp

theorem extend_smul (f : X ↪ Y) (c : ℂ) (A : Op X) :
    extendOp f (c • A) = c • extendOp f A := by
  ext σ τ; simp [extendOp, mul_ite]

theorem extend_adj (f : X ↪ Y) (A : Op X) :
    extendOp f Aᴴ = (extendOp f A)ᴴ := by
  ext σ τ
  by_cases he : (splitConfig f σ).1 = (splitConfig f τ).1
  · simp [extendOp,he]
  · simp [extendOp,he,Ne.symm he]

theorem extend_sum {ι : Type} (f : X ↪ Y) (s : Finset ι) (A : ι → Op X) :
    extendOp f (∑ i ∈ s, A i) = ∑ i ∈ s, extendOp f (A i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, extend_add,ih]

end Extension

section Moment

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] {m : Table X}

theorem extend_comp (f : X ↪ Y) (g : Y ↪ Z) (A : Op X) :
    extendOp g (extendOp f A) = extendOp (f.trans g) A := by
  conv_lhs => rw [matrix_expansion A]
  conv_rhs => rw [matrix_expansion A]
  simp only [extend_sum,extend_smul,extend_word,relabel_comp]
  rfl

theorem extend_commutes (f : X ↪ Y) (A : Op X) (w : Word Y)
    (hs : ∀ i, f i ∉ sites w) :
    Commute (extendOp f A) (wordOp w) := by
  conv_lhs => rw [matrix_expansion A]
  simp only [extend_sum,extend_smul,extend_word]
  apply Commute.sum_left
  intro σ _
  apply Commute.sum_left
  intro τ _
  apply Commute.smul_left
  apply separated_words
  rw [sites_relabel,Finset.disjoint_left]
  intro i hi
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
  exact hs j

theorem disjoint_commute (f : X ↪ Z) (g : Y ↪ Z) (A : Op X) (B : Op Y)
    (hs : ∀ i j, f i ≠ g j) :
    Commute (extendOp f A) (extendOp g B) := by
  conv_rhs => rw [matrix_expansion B]
  simp only [extend_sum,extend_smul,extend_word]
  apply Commute.sum_right
  intro σ _
  apply Commute.sum_right
  intro τ _
  apply Commute.smul_right
  apply extend_commutes
  intro i
  rw [sites_relabel]
  rintro hi
  obtain ⟨j,_,he⟩ := Finset.mem_image.mp hi
  exact hs _ _ he.symm

def moment (m : Table X) (A : Op X) := ∑ σ, ∑ τ, A σ τ * m (matrixWord σ τ)

theorem moment_add (m : Table X) (A B : Op X) :
    moment m (A+B) = moment m A + moment m B := by
  simp [moment, add_mul, Finset.sum_add_distrib]

theorem moment_sub (m : Table X) (A B : Op X) :
    moment m (A-B) = moment m A - moment m B := by
  simp [moment, sub_mul, Finset.sum_sub_distrib]

theorem moment_smul (m : Table X) (z : ℂ) (A : Op X) :
    moment m (z • A) = z * moment m A := by
  simp [moment,mul_assoc, Finset.mul_sum]

theorem moment_sum {ι : Type} (m : Table X) (s : Finset ι) (A : ι → Op X) :
    moment m (∑ i ∈ s, A i) = ∑ i ∈ s, moment m (A i) := by
  induction s using Finset.induction_on with
  | empty => simp [moment]
  | @insert i s h ih => rw [Finset.sum_insert h,Finset.sum_insert h,moment_add,ih]

theorem moment_family {ι : Type} [Fintype ι] (ψ : ι → Wave X) (A : Op X) :
    moment (family ψ) A = ∑ i, ev (ψ i) A := by
  conv_rhs => enter [2,i]; rw [matrix_expansion A]
  simp only [moment,family_apply,ev_sum,ev_smul,Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := ι))]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem moment_pure (ψ : Wave X) (A : Op X) : moment (pureMoments ψ) A = ev ψ A := by
  simpa [family] using moment_family (fun _ : Unit => ψ) A

theorem Rep.word (h : Rep m) (w : Word X) : moment m (wordOp w) = m w := by
  obtain ⟨ψ,rfl⟩ := h
  rw [moment_family,family_apply]

theorem Rep.adj (h : Rep m) (A : Op X) : moment m Aᴴ = conj (moment m A) := by
  obtain ⟨ψ,rfl⟩ := h
  simp only [moment_family,ev_adjoint,map_sum]

theorem Rep.square (h : Rep m) (A : Op X) : 0 ≤ (moment m (Aᴴ * A)).re := by
  obtain ⟨ψ,rfl⟩ := h
  simp only [moment_family,ev_square,Complex.re_sum,Complex.ofReal_re]
  exact Finset.sum_nonneg fun _ _ => mass_nonneg _

theorem Rep.embedded (h : Rep m) (f : Y ↪ X) (A : Op Y) :
    moment m (extendOp f A) = moment (fun w => m (relabel f w)) A := by
  conv_lhs => rw [matrix_expansion A]
  simp only [extend_sum,extend_smul,extend_word,moment_sum,moment_smul,h.word]
  rfl

theorem Rep.post (h : Rep m) (A : Op X) : Rep (fun w => moment m (Aᴴ * wordOp w * A)) := by
  obtain ⟨ψ,rfl⟩ := h
  have he : (fun w => moment (family ψ) (Aᴴ * wordOp w * A)) =
      family (fun i => A *ᵥ ψ i) := by
    funext w
    simp only [family_apply,moment_family,ev_post]
  rw [he]
  exact rep_family _

end Moment

section Gates

variable {X ι : Type} [Fintype X]

def IsGate (U : Op X) := Uᴴ * U = 1

def act (U A : Op X) := Uᴴ * A * U

theorem IsGate.rev {U : Op X} (h : IsGate U) : U * Uᴴ = 1 :=
  mul_eq_one_comm.mp h

theorem IsGate.adj {U : Op X} (h : IsGate U) : IsGate Uᴴ := by
  rw [IsGate, Matrix.conjTranspose_conjTranspose, h.rev]

theorem IsGate.mul {U V : Op X} (h : IsGate U) (k : IsGate V) : IsGate (U * V) := by
  rw [IsGate,Matrix.conjTranspose_mul,mul_assoc,← mul_assoc Uᴴ,show Uᴴ * U = 1 from h,one_mul]
  exact k

theorem act_comp (U V A : Op X) : act (U*V) A = act V (act U A) := by
  simp only [act,Matrix.conjTranspose_mul,mul_assoc]

theorem IsGate.fixed {U A : Op X} (h : IsGate U) (he : Commute A U) :
    act U A = A := by rw [act,mul_assoc,he.eq,← mul_assoc,show Uᴴ * U = 1 from h,one_mul]

theorem IsGate.one {U : Op X} (h : IsGate U) : act U 1 = 1 := h.fixed (Commute.one_left _)

theorem IsGate.act_mul {U : Op X} (h : IsGate U) (A B : Op X) :
    act U (A*B) = act U A * act U B := by
  unfold act
  simp only [mul_assoc]
  rw [← mul_assoc U Uᴴ,h.rev,one_mul]

theorem act_add (U A B : Op X) : act U (A+B) = act U A + act U B := by
  simp [act,mul_add,add_mul]

theorem act_sub (U A B : Op X) : act U (A-B) = act U A - act U B := by
  simp [act,mul_sub,sub_mul]

theorem act_smul (U A : Op X) (c : ℂ) : act U (c • A) = c • act U A := by
  simp [act]

theorem act_adj (U A : Op X) : act U Aᴴ = (act U A)ᴴ := by
  simp [act,Matrix.conjTranspose_mul,mul_assoc]

theorem act_sum (U : Op X) (s : Finset ι) (A : ι → Op X) :
    act U (∑ i ∈ s, A i) = ∑ i ∈ s, act U (A i) := by
  simp only [act,Finset.mul_sum,Finset.sum_mul]

theorem act_norm {U : Op X} (h : IsGate U) (ψ : Wave X) : mass (U *ᵥ ψ) = mass ψ := by
  apply Complex.ofReal_injective
  rw [← ev_square,show Uᴴ * U = 1 from h,ev_one]

theorem pack_gates (U : ι → Op X) (hu : ∀ i, IsGate (U i)) (s : Finset ι) :
    ∃ V : Op X, IsGate V ∧ ∀ i A,
      (∀ j, j ≠ i → Commute A (U j) ∧ Commute (act (U i) A) (U j)) →
      act V A = if i ∈ s then act (U i) A else A := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp [IsGate],by simp [act]⟩
  | @insert j s hj ih =>
    obtain ⟨V,hv,he⟩ := ih
    refine ⟨V*U j,hv.mul (hu _),?_⟩
    intro i A ha
    rw [act_comp,he i A ha]
    by_cases heq : i = j
    · subst i; simp [hj]
    · obtain ⟨ha,hb⟩ := ha j (Ne.symm heq)
      by_cases hi : i ∈ s <;> simp [hi,heq,(hu j).fixed ha,(hu j).fixed hb]

theorem isGate_extend {Y : Type} [Fintype Y] (f : X ↪ Y) {U : Op X} (h : IsGate U) :
    IsGate (extendOp f U) := by
  rw [IsGate,← extend_adj,← extend_mul,show Uᴴ * U = 1 from h,extend_one]

theorem act_extend {Y : Type} [Fintype Y] (f : X ↪ Y) (U A : Op X) :
    act (extendOp f U) (extendOp f A) = extendOp f (act U A) := by
  rw [act,← extend_adj,← extend_mul,← extend_mul]; rfl

end Gates

end XY

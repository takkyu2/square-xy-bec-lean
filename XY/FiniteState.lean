module

public import XY.Model

/-!
# Vector states, finite restrictions and the variational principle
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY

section Basic

variable {X : Type} [Fintype X] {ψ φ : Wave X}

theorem ev_add (ψ : Wave X) (A B : Op X) : ev ψ (A + B) = ev ψ A + ev ψ B := by
  simp [ev, Matrix.add_mulVec, mul_add, Finset.sum_add_distrib]

theorem ev_sub (ψ : Wave X) (A B : Op X) : ev ψ (A - B) = ev ψ A - ev ψ B := by
  simp [ev, Matrix.sub_mulVec, mul_sub, Finset.sum_sub_distrib]

theorem ev_smul (ψ : Wave X) (c : ℂ) (A : Op X) : ev ψ (c • A) = c * ev ψ A := by
  simp [ev, Matrix.smul_mulVec, Finset.mul_sum, mul_left_comm]

theorem ev_sum {ι : Type} (ψ : Wave X) (s : Finset ι) (A : ι → Op X) :
    ev ψ (∑ i ∈ s, A i) = ∑ i ∈ s, ev ψ (A i) := by
  simp only [ev, Matrix.sum_mulVec, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem ev_adjoint (ψ : Wave X) (A : Op X) : ev ψ Aᴴ = conj (ev ψ A) := by
  simp only [ev, Matrix.mulVec, dotProduct, Finset.mul_sum, Matrix.conjTranspose_apply,
    map_sum, map_mul, starRingEnd_self_apply, Complex.star_def]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem ev_one (ψ : Wave X) : ev ψ 1 = mass ψ := by
  simp [ev, mass, Complex.conj_mul']

theorem ev_square (ψ : Wave X) (A : Op X) : ev ψ (Aᴴ * A) = mass (A *ᵥ ψ) := by
  rw [← ev_one, ev, ev, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Complex.star_def,
    Finset.mul_sum, map_sum, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.sum_comm]
  simp only [mul_comm, mul_assoc, mul_left_comm]

theorem ev_bound (ψ : Wave X) (A : Op X) :
    ‖ev ψ A‖ ≤ (mass ψ + mass (A *ᵥ ψ)) / 2 := by
  unfold ev mass
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  rw [norm_mul, Complex.norm_conj]
  nlinarith [sq_nonneg (‖ψ σ‖ - ‖(A *ᵥ ψ) σ‖)]

theorem mass_nonneg (ψ : Wave X) : 0 ≤ mass ψ := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem continuous_mass : Continuous (mass (X := X)) := by unfold mass; fun_prop

theorem continuous_ev (A : Op X) : Continuous (fun ψ => ev ψ A) := by
  simp only [ev, Matrix.mulVec, dotProduct]
  fun_prop

theorem unit_compact (X : Type) [Fintype X] :
    IsCompact {ψ : Wave X | mass ψ = 1} := by
  apply (isCompact_univ_pi (fun _ : Config X => isCompact_closedBall (0 : ℂ) 1)
    ).of_isClosed_subset (isClosed_eq continuous_mass continuous_const)
  intro ψ h σ _
  rw [Metric.mem_closedBall, dist_zero_right]
  have hσ : ‖ψ σ‖ ^ 2 ≤ mass ψ := Finset.single_le_sum
    (f := fun τ => ‖ψ τ‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ σ)
  change mass ψ = 1 at h
  nlinarith

theorem unit_nonempty (X : Type) [Fintype X] : {ψ : Wave X | mass ψ = 1}.Nonempty := by
  let σ₀ : Config X := fun _ => false
  refine ⟨fun σ => if σ = σ₀ then 1 else 0, ?_⟩
  simp [mass, apply_ite (fun z : ℂ => ‖z‖), ite_pow]

theorem exists_ground (t μ : ℝ) (L : ℕ) : ∃ ψ, Ground t μ L ψ := by
  obtain ⟨ψ, hψ, hmin⟩ := (unit_compact (Site L)).exists_isMinOn (unit_nonempty _)
    (Complex.continuous_re.comp (continuous_ev (hamiltonian t μ L))).continuousOn
  exact ⟨ψ, hψ, fun _ hφ => hmin hφ⟩

@[simp] theorem wordOp_nil : wordOp (X := X) [] = 1 := rfl

@[simp] theorem wordOp_cons (x : X) (c : Bool) (w : Word X) :
    wordOp ((x,c)::w) = ladder x c * wordOp w := rfl

theorem wordOp_append (u v : Word X) : wordOp (u ++ v) = wordOp u * wordOp v := by
  simp [wordOp]

theorem ladder_apply (x : X) (c : Bool) (ψ : Wave X) (σ : Config X) :
    (ladder x c *ᵥ ψ) σ = if σ x = c then ψ (Function.update σ x (!c)) else 0 := by
  by_cases h : σ x = c <;> simp [Matrix.mulVec, dotProduct, ladder, h]

def toggle {X : Type} (x : X) (σ : Config X) := Function.update σ x (!(σ x))

omit [Fintype X] in
theorem toggle_twice (x : X) : Function.Involutive (toggle x) := by
  intro σ
  simp [toggle]

def flipPerm {X : Type} (x : X) : Equiv.Perm (Config X) :=
  ⟨toggle x, toggle x, toggle_twice x, toggle_twice x⟩

theorem ladder_contracts (x : X) (c : Bool) (ψ : Wave X) :
    mass (ladder x c *ᵥ ψ) ≤ mass ψ := by
  calc
    _ ≤ ∑ σ, ‖ψ (flipPerm x σ)‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro σ _
      rw [ladder_apply]
      change _ ≤ ‖ψ (toggle x σ)‖ ^ 2
      split
      · rename_i h; simp [toggle, h]
      · simp
    _ = _ := Equiv.sum_comp (flipPerm x) (fun τ => ‖ψ τ‖ ^ 2)

theorem word_contracts (w : Word X) (ψ : Wave X) :
    mass (wordOp w *ᵥ ψ) ≤ mass ψ := by
  induction w with
  | nil => simp
  | cons z w ih =>
    obtain ⟨x,c⟩ := z
    rw [wordOp_cons, ← Matrix.mulVec_mulVec]
    exact (ladder_contracts x c _).trans ih

theorem moment_bound (w : Word X) (ψ : Wave X) :
    ‖pureMoments ψ w‖ ≤ mass ψ :=
  (ev_bound _ _).trans (by linarith [word_contracts w ψ])

theorem inBox_bound {L : ℕ} {ψ : Wave (Site L)} (hψ : mass ψ = 1) (w : Word Cell) :
    ‖inBox L ψ w‖ ≤ 1 := (moment_bound _ ψ).trans_eq hψ

def bounded : Set State := Set.univ.pi (fun _ => Metric.closedBall (0 : ℂ) 1)

theorem bounded_compact : IsCompact bounded :=
  isCompact_univ_pi (fun _ => isCompact_closedBall _ _)

theorem mem_bounded {ω : State} : ω ∈ bounded ↔ ∀ w, ‖ω w‖ ≤ 1 := by
  simp [bounded, Set.mem_pi, Metric.mem_closedBall]

theorem bulk_subseq {t μ : ℝ} (L : ℕ → ℕ) (ψ : ∀ n, Wave (Site (L n)))
    (hL : Tendsto L atTop atTop) (h : ∀ n, Ground t μ (L n) (ψ n)) :
    ∃ ω : State, Bulk t μ ω ∧ ∃ u : ℕ → ℕ, StrictMono u ∧
      Tendsto (fun n => inBox (L (u n)) (ψ (u n))) atTop (𝓝 ω) := by
  obtain ⟨ω, _, u, hu, hω⟩ := bounded_compact.tendsto_subseq
    (x := fun n => inBox (L n) (ψ n)) (fun n => mem_bounded.mpr (inBox_bound (h n).1))
  exact ⟨ω, ⟨L ∘ u, fun n => ψ (u n), hL.comp hu.tendsto_atTop, fun n => h _, hω⟩, u, hu, hω⟩

theorem exists_bulk (t μ : ℝ) : ∃ ω, Bulk t μ ω := by
  choose ψ h using exists_ground t μ
  obtain ⟨ω,hω,_⟩ := bulk_subseq id ψ tendsto_id h
  exact ⟨ω,hω⟩

end Basic

section Restrict

variable {X Y Z : Type}

@[simp] theorem relabel_nil (f : X → Y) : relabel f [] = [] := rfl

@[simp] theorem relabel_cons (f : X → Y) (x : X) (c : Bool) (w : Word X) :
    relabel f ((x,c)::w) = (f x,c)::relabel f w := rfl

theorem relabel_comp (g : Y → Z) (f : X → Y) (w : Word X) :
    relabel g (relabel f w) = relabel (g ∘ f) w := by
  simp [relabel, Function.comp_def]

@[simp] theorem relabel_id (w : Word X) : relabel id w = w := by simp [relabel]

abbrev Exterior (f : X ↪ Y) := {y : Y // y ∉ Set.range f}

def glue (f : X ↪ Y) (τ : Config (Exterior f)) (σ : Config X) : Config Y :=
  fun y => if h : ∃ i, f i = y then σ h.choose else τ ⟨y, h⟩

@[simp] theorem glue_in (f : X ↪ Y) (τ : Config (Exterior f)) (σ : Config X) (x : X) :
    glue f τ σ (f x) = σ x := by
  have h : ∃ i, f i = f x := ⟨x, rfl⟩
  simp only [glue, dite_eq_left h, f.injective h.choose_spec]

@[simp] theorem glue_out (f : X ↪ Y) (τ : Config (Exterior f)) (σ : Config X) (y : Exterior f) :
    glue f τ σ y = τ y := by
  unfold glue
  split
  · exact (y.property (by assumption)).elim
  · rfl

def splitConfig (f : X ↪ Y) : Config Y ≃ Config (Exterior f) × Config X where
  toFun σ := (fun y => σ y, σ ∘ f)
  invFun s := glue f s.1 s.2
  left_inv σ := by
    funext y
    by_cases h : y ∈ Set.range f
    · obtain ⟨x,rfl⟩ := h
      exact glue_in f _ _ x
    · exact glue_out f (fun z => σ z) (σ ∘ f) ⟨y,h⟩
  right_inv s := by
    ext <;> simp

theorem glue_update (f : X ↪ Y) (τ : Config (Exterior f)) (σ : Config X) (x : X) (b : Bool) :
    Function.update (glue f τ σ) (f x) b = glue f τ (Function.update σ x b) := by
  funext y
  by_cases h : y ∈ Set.range f
  · obtain ⟨i,rfl⟩ := h
    simp [Function.update_apply]
  · have hn : y ≠ f x := fun he => h ⟨x,he.symm⟩
    rw [Function.update_of_ne hn]
    exact (glue_out f τ σ ⟨y,h⟩).trans (glue_out f τ _ ⟨y,h⟩).symm

def slice (f : X ↪ Y) (ψ : Wave Y) (τ : Config (Exterior f)) : Wave X :=
  fun σ => ψ (glue f τ σ)

variable [Fintype X] [Fintype Y]

theorem word_slice (f : X ↪ Y) (ψ : Wave Y) (τ : Config (Exterior f)) (w : Word X)
    (σ : Config X) :
    (wordOp (relabel f w) *ᵥ ψ) (glue f τ σ) = (wordOp w *ᵥ slice f ψ τ) σ := by
  induction w generalizing σ with
  | nil => simp [slice]
  | cons z w ih =>
    obtain ⟨x,c⟩ := z
    rw [relabel_cons, wordOp_cons, wordOp_cons, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ladder_apply, ladder_apply, glue_in, glue_update, ih]

theorem sum_slice {A : Type} [AddCommMonoid A] (f : X ↪ Y) (p : Config Y → A) :
    ∑ σ, p σ = ∑ τ, ∑ σ, p (glue f τ σ) := by
  rw [← Equiv.sum_comp (splitConfig f).symm p, Fintype.sum_prod_type]
  rfl

theorem pure_slice (f : X ↪ Y) (ψ : Wave Y) (w : Word X) :
    pureMoments ψ (relabel f w) = ∑ τ, pureMoments (slice f ψ τ) w := by
  unfold pureMoments ev
  rw [sum_slice f]
  simp only [word_slice, slice]

theorem mass_slice (f : X ↪ Y) (ψ : Wave Y) :
    ∑ τ, mass (slice f ψ τ) = mass ψ :=
  (sum_slice f (fun σ => ‖ψ σ‖ ^ 2)).symm

theorem mass_smul (z : ℂ) (ψ : Wave X) : mass (z • ψ) = ‖z‖ ^ 2 * mass ψ := by
  simp [mass, mul_pow, Finset.mul_sum]

theorem ev_scale (z : ℂ) (ψ : Wave X) (A : Op X) :
    ev (z • ψ) A = (‖z‖ ^ 2 : ℝ) • ev ψ A := by
  simp only [ev, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, map_mul,
    Complex.real_smul, Complex.ofReal_pow, ← Complex.conj_mul', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  ring

theorem pure_normalize (ψ : Wave X) :
    ∃ φ : Wave X, mass φ = 1 ∧ pureMoments ψ = mass ψ • pureMoments φ := by
  by_cases h : mass ψ = 0
  · obtain ⟨φ,hφ⟩ := unit_nonempty X
    refine ⟨φ,hφ,?_⟩
    rw [h, zero_smul]
    funext w
    exact norm_le_zero_iff.mp ((moment_bound w ψ).trans_eq h)
  have hs : 0 < mass ψ := (mass_nonneg _).lt_of_ne (Ne.symm h)
  let z : ℂ := ((Real.sqrt (mass ψ))⁻¹ : ℝ)
  have hz : ‖z‖ ^ 2 = (mass ψ)⁻¹ := by
    simp [z, Real.sqrt_nonneg, abs_of_nonneg, inv_pow, Real.sq_sqrt hs.le]
  refine ⟨z • ψ, by rw [mass_smul, hz, inv_mul_cancel₀ h], ?_⟩
  funext w
  rw [Pi.smul_apply, pureMoments, pureMoments, ev_scale, hz, smul_smul, mul_inv_cancel₀ h, one_smul]

def ensembles (X : Type) [Fintype X] : Set (Word X → ℂ) :=
  closedConvexHull ℝ {m | ∃ ψ : Wave X, mass ψ = 1 ∧ m = pureMoments ψ}

theorem pure_ensemble {ψ : Wave X} (h : mass ψ = 1) : pureMoments ψ ∈ ensembles X :=
  subset_closedConvexHull ⟨ψ,h,rfl⟩

theorem pure_restrict (f : X ↪ Y) (ψ : Wave Y) (h : mass ψ = 1) :
    (fun w => pureMoments ψ (relabel f w)) ∈ ensembles X := by
  choose φ hφ he using fun τ => pure_normalize (slice f ψ τ)
  have hsum : (fun w => pureMoments ψ (relabel f w)) =
      ∑ τ, mass (slice f ψ τ) • pureMoments (φ τ) := by
    funext w
    rw [pure_slice, Finset.sum_apply]
    simp_rw [he]
  rw [hsum]
  exact convex_closedConvexHull.sum_mem (fun _ _ => mass_nonneg _)
    ((mass_slice f ψ).trans h) (fun τ _ => pure_ensemble (hφ τ))

theorem ensemble_induction {m : Word X → ℂ} (hm : m ∈ ensembles X)
    (P : (Word X → ℂ) → Prop) (hc : IsClosed {x | P x})
    (hadd : ∀ x, P x → ∀ y, P y → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      P (a • x + b • y))
    (hp : ∀ ψ, mass ψ = 1 → P (pureMoments ψ)) : P m := by
  refine (closedConvexHull_min (t := {x | P x}) ?_ ?_ hc) hm
  · rintro _ ⟨ψ,h,rfl⟩
    exact hp _ h
  · exact fun x hx y hy a b ha hb hab => hadd x hx y hy a b ha hb hab

theorem ensemble_bound {m : Word X → ℂ} (hm : m ∈ ensembles X) (w : Word X) : ‖m w‖ ≤ 1 := by
  refine ensemble_induction hm (fun x => ‖x w‖ ≤ 1) (isClosed_le (by fun_prop) continuous_const)
    ?_ (fun ψ h => (moment_bound w ψ).trans_eq h)
  intro x hx y hy a b ha hb hab
  change ‖x w‖ ≤ 1 at hx
  change ‖y w‖ ≤ 1 at hy
  change ‖a • x w + b • y w‖ ≤ 1
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
  nlinarith

end Restrict

section Local

variable {X Y : Type} {ω : State}

theorem lift_word (f : X → Y) (w : Word Y) (h : ∀ z ∈ w, z.1 ∈ Set.range f) :
    ∃ v : Word X, relabel f v = w := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons z w ih =>
    obtain ⟨i,hi⟩ := h z List.mem_cons_self
    obtain ⟨v,rfl⟩ := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    exact ⟨(i,z.2)::v, by simp [hi]⟩

theorem Local.bound (h : Local ω) (w : Word Cell) : ‖ω w‖ ≤ 1 := by
  let F := (w.map Prod.fst).toFinset
  let f : F ↪ Cell := Function.Embedding.subtype _
  have hw : ∀ z ∈ w, z.1 ∈ Set.range f := fun z hz =>
    ⟨⟨z.1, List.mem_toFinset.mpr (List.mem_map.mpr ⟨z,hz,rfl⟩)⟩, rfl⟩
  obtain ⟨v,hv⟩ := lift_word f w hw
  rw [← hv]
  exact ensemble_bound (h _ f) v

theorem continuous_relabel (f : X → Y) :
    Continuous (fun m : Word Y → ℂ => fun w => m (relabel f w)) :=
  continuous_pi fun _ => continuous_apply _

def Invariant (ω : State) : Prop :=
  ∀ x : Cell, ∀ w, ω (relabel (x + ·) w) = ω w

theorem limit_invariant {ι : Type} {l : Filter ι} [l.NeBot] {m : ι → State}
    (h : Tendsto m l (𝓝 ω)) (hi : ∀ᶠ i in l, Invariant (m i)) : Invariant ω := by
  intro x w
  exact tendsto_nhds_unique_of_eventuallyEq (tendsto_pi_nhds.mp h _)
    (tendsto_pi_nhds.mp h w) (hi.mono fun i hi => hi x w)

theorem limit_local {ι : Type} {l : Filter ι} [l.NeBot] {m : ι → State}
    (h : Tendsto m l (𝓝 ω)) (hl : ∀ (X : Type) [Fintype X] (f : X ↪ Cell),
    ∀ᶠ i in l, (fun w => m i (relabel f w)) ∈ ensembles X) : Local ω := by
  intro X inst f
  exact isClosed_closedConvexHull.mem_of_tendsto ((continuous_relabel f).continuousAt.tendsto.comp h)
    (hl X f)

theorem limit_ti {ι : Type} {l : Filter ι} [l.NeBot] {m : ι → State}
    (h : Tendsto m l (𝓝 ω)) (ht : ∀ᶠ i in l, TI (m i)) : TI ω :=
  ⟨limit_local h (fun X _ f => ht.mono fun _ hh => hh.1 X f),
   limit_invariant h (ht.mono fun _ hh => hh.2)⟩

theorem ti_subseq {m : ℕ → State} (ht : ∀ n, TI (m n)) :
    ∃ (ω : State) (u : ℕ → ℕ), TI ω ∧ StrictMono u ∧ Tendsto (m ∘ u) atTop (𝓝 ω) := by
  obtain ⟨ω,_,u,hu,he⟩ := bounded_compact.tendsto_subseq
    (x := m) (fun i => mem_bounded.mpr (ht i).1.bound)
  exact ⟨ω,u,limit_ti he (Eventually.of_forall fun n => ht _),hu,he⟩

@[simp] theorem project_add (L : ℕ) (x y : Cell) :
    project L (x + y) = project L x + project L y := by
  ext <;> simp [project]

@[simp] theorem project_zero (L : ℕ) : project L 0 = 0 := by
  ext <;> simp [project]

theorem project_eventually_eq (x y : Cell) :
    ∀ᶠ L in atTop, project L x = project L y → x = y := by
  filter_upwards [eventually_ge_atTop (max (x.1-y.1).natAbs (x.2-y.2).natAbs)] with L hL he
  have aux (a b : ℤ) (hab : (a-b).natAbs ≤ L) (he : (a : Coord L) = b) : a = b := by
    have hz : ((a-b : ℤ) : Coord L) = 0 := by rw [Int.cast_sub, he, sub_self]
    exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz) (by rw [Int.natAbs_natCast]; omega))
  exact Prod.ext (aux _ _ (le_of_max_le_left hL) (congrArg Prod.fst he))
    (aux _ _ (le_of_max_le_right hL) (congrArg Prod.snd he))

theorem project_eventually_injective [Fintype X] (f : X ↪ Cell) :
    ∀ᶠ L in atTop, Function.Injective (project L ∘ f) := by
  have h : ∀ᶠ L in atTop, ∀ i j, project L (f i) = project L (f j) → f i = f j :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => project_eventually_eq _ _
  exact h.mono fun L hL i j hij => f.injective (hL i j hij)

theorem bulk_local {t μ : ℝ} (h : Bulk t μ ω) : Local ω := by
  obtain ⟨L,ψ,hL,hψ,hw⟩ := h
  apply limit_local hw
  intro X _ f
  filter_upwards [hL.eventually (project_eventually_injective f)] with n hn
  simp only [inBox, relabel_comp]
  exact pure_restrict ⟨_, hn⟩ (ψ n) (hψ n).1

theorem volume_eq (L : ℕ) : volume L = (L + 3 : ℝ) ^ 2 := by
  simp [volume, Site, Coord, Fintype.card_prod, ZMod.card, sq]

theorem volume_pos (L : ℕ) : 0 < volume L := by rw [volume_eq]; positivity

def shiftMap (L : ℕ) (x : Site L) (y : Cell) := x + project L y

def averaged (L : ℕ) (ψ : Wave (Site L)) : State :=
  ∑ x : Site L, (volume L)⁻¹ • (fun w => pureMoments ψ (relabel (shiftMap L x) w))

theorem averaged_eq (L : ℕ) (ψ : Wave (Site L)) (w : Word Cell) :
    averaged L ψ w = (volume L : ℂ)⁻¹ * ∑ x, pureMoments ψ (relabel (shiftMap L x) w) := by
  simp [averaged, Finset.sum_apply, Complex.real_smul, Finset.mul_sum]

theorem sum_weight (L : ℕ) : ∑ _x : Site L, (volume L)⁻¹ = 1 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (volume_pos L).ne'

theorem averaged_invariant (L : ℕ) (ψ : Wave (Site L)) : Invariant (averaged L ψ) := by
  intro y w
  simp only [averaged_eq]
  apply congrArg ((volume L : ℂ)⁻¹ * ·)
  have he (x : Site L) : shiftMap L x ∘ (y + ·) = shiftMap L (x + project L y) := by
    funext z
    simp [shiftMap, add_assoc]
  simp_rw [relabel_comp, he]
  simpa only [Equiv.coe_addRight] using Equiv.sum_comp (Equiv.addRight (project L y))
    (fun x => pureMoments ψ (relabel (shiftMap L x) w))

theorem averaged_bound {L : ℕ} {ψ : Wave (Site L)} (h : mass ψ = 1) :
    averaged L ψ ∈ bounded := by
  have hconv : Convex ℝ bounded := convex_pi (fun _ _ => convex_closedBall _ _)
  apply hconv.sum_mem (fun _ _ => (inv_nonneg.mpr (volume_pos L).le)) (sum_weight L)
  intro x _
  exact mem_bounded.mpr fun w => (moment_bound _ ψ).trans_eq h

theorem averaged_restrict [Fintype X] (f : X ↪ Cell) {L : ℕ} {ψ : Wave (Site L)}
    (h : mass ψ = 1) (hf : Function.Injective (project L ∘ f)) :
    (fun w => averaged L ψ (relabel f w)) ∈ ensembles X := by
  have eq : (fun w => averaged L ψ (relabel f w)) =
      ∑ x : Site L, (volume L)⁻¹ •
        (fun w => pureMoments ψ (relabel (shiftMap L x ∘ f) w)) := by
    funext w
    simp [averaged, Finset.sum_apply, relabel_comp]
  rw [eq]
  apply convex_closedConvexHull.sum_mem (fun _ _ => inv_nonneg.mpr (volume_pos L).le) (sum_weight L)
  intro x _
  exact pure_restrict ⟨shiftMap L x ∘ f, fun _ _ hij => hf (add_left_cancel hij)⟩ ψ h

theorem averaged_limit {L : ℕ → ℕ} {ψ : ∀ n, Wave (Site (L n))}
    (hL : Tendsto L atTop atTop) (hψ : ∀ n, mass (ψ n) = 1)
    (h : Tendsto (fun n => averaged (L n) (ψ n)) atTop (𝓝 ω)) : TI ω := by
  refine ⟨limit_local h ?_, limit_invariant h (Eventually.of_forall fun n => averaged_invariant _ _)⟩
  intro X _ f
  exact (hL.eventually (project_eventually_injective f)).mono fun n hn =>
    averaged_restrict f (hψ n) hn

end Local

section Energy

variable {t μ : ℝ} {L : ℕ} {ψ : Wave (Site L)} {ω : State}

theorem continuous_rho : Continuous rho := by unfold rho; fun_prop
theorem continuous_minority : Continuous minority := by unfold minority rho; fun_prop
theorem continuous_corr (x y : Cell) : Continuous (fun ω => corr ω x y) := by
  unfold corr; fun_prop
theorem continuous_densityEnergy (t μ : ℝ) : Continuous (densityEnergy t μ) := by
  unfold densityEnergy corr rho
  fun_prop

theorem hop_word {X : Type} [Fintype X] (x y : X) : wordOp [(x,true),(y,false)] = hop x y := by
  simp [hop]

def pair {X : Type} (m : Word X → ℂ) (x y : X) : ℝ := (m [(x,true),(y,false)]).re

theorem pair_pure {X : Type} [Fintype X] (ψ : Wave X) (x y : X) :
    pair (pureMoments ψ) x y = (ev ψ (hop x y)).re := by
  simp only [pair, pureMoments, hop_word]

def total (t μ : ℝ) (L : ℕ) (m : Word (Site L) → ℂ) : ℝ :=
  ∑ x : Site L, (-2 * t * (∑ a, pair m x (x + project L (step a))) - μ * pair m x x)

theorem total_pure (t μ : ℝ) (L : ℕ) (ψ : Wave (Site L)) :
    total t μ L (pureMoments ψ) = energy t μ L ψ := by
  unfold total energy hamiltonian
  simp only [ev_sum, ev_sub, ev_smul, ev_add, ev_adjoint, Complex.re_sum, Complex.sub_re,
    Complex.add_re, Complex.conj_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, sub_zero,
    pair_pure, bond, Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem pair_averaged (L : ℕ) (ψ : Wave (Site L)) (y : Cell) :
    pair (averaged L ψ) 0 y =
      (∑ x, pair (pureMoments ψ) x (x + project L y)) / volume L := by
  simp only [pair, averaged_eq, relabel_cons, relabel_nil, shiftMap, project_zero, add_zero,
    ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum, div_eq_inv_mul]

theorem averaged_energy (t μ : ℝ) (L : ℕ) (ψ : Wave (Site L)) :
    densityEnergy t μ (averaged L ψ) = energy t μ L ψ / volume L := by
  rw [← total_pure]
  change -2 * t * (∑ a, pair (averaged L ψ) 0 (step a)) - μ * pair (averaged L ψ) 0 0 = _
  simp only [pair_averaged, project_zero, add_zero, total, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_div, ← mul_div_assoc, ← sub_div]
  rw [Finset.sum_comm (s := Finset.univ (α := Bool))]

theorem Ground.pressure (h : Ground t μ L ψ) :
    boxPressure t μ L = -energy t μ L ψ / volume L := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨ψ, h.1, rfl⟩, ?_⟩
  rintro _ ⟨φ,hφ,rfl⟩
  exact div_le_div_of_nonneg_right (neg_le_neg (h.2 φ hφ)) (volume_pos L).le

theorem Ground.averaged_energy (h : Ground t μ L ψ) :
    densityEnergy t μ (averaged L ψ) = -boxPressure t μ L := by
  rw [h.pressure, XY.averaged_energy, neg_div, neg_neg]

theorem Minimizes.pressure (h : Minimizes t μ ω) : densityEnergy t μ ω = -XY.pressure t μ := by
  symm
  rw [neg_eq_iff_eq_neg]
  apply IsGreatest.csSup_eq
  refine ⟨⟨ω,h.1,rfl⟩,?_⟩
  rintro _ ⟨η,hη,rfl⟩
  exact neg_le_neg (h.2 _ hη)

theorem total_convex (t μ : ℝ) (L : ℕ) (m n : Word (Site L) → ℂ) (a b : ℝ) :
    total t μ L (a • m + b • n) = a * total t μ L m + b * total t μ L n := by
  simp only [total, pair, Pi.add_apply, Pi.smul_apply, Complex.add_re, Complex.smul_re,
    smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem Ground.le_total (h : Ground t μ L ψ) {m} (hm : m ∈ ensembles (Site L)) :
    energy t μ L ψ ≤ total t μ L m := by
  refine ensemble_induction hm (fun n => energy t μ L ψ ≤ total t μ L n)
    (isClosed_le continuous_const ?_) ?_ ?_
  · unfold total pair; fun_prop
  · intro x hx y hy a b ha hb hab
    rw [total_convex]
    nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb,
      congrArg (· * energy t μ L ψ) hab]
  · intro φ hφ
    rw [total_pure]
    exact h.2 _ hφ

theorem ti_exists (t μ : ℝ) : ∃ ω, Minimizes t μ ω := by
  choose ψ hψ using exists_ground t μ
  obtain ⟨ω,_,u,hu,hω⟩ := bounded_compact.tendsto_subseq
    (x := fun L => averaged L (ψ L)) (fun L => averaged_bound (hψ L).1)
  have hti : TI ω := averaged_limit (ψ := fun n => ψ (u n)) hu.tendsto_atTop
    (fun n => (hψ _).1) hω
  have hs : IsSeqCompact {η : State | TI η} := by
    intro m hm
    obtain ⟨η,v,hη,hv,he⟩ := ti_subseq hm
    exact ⟨η,hη,v,hv,he⟩
  obtain ⟨η,hη,hmin⟩ := hs.isCompact.exists_isMinOn ⟨ω,hti⟩
    (continuous_densityEnergy t μ).continuousOn
  exact ⟨η,hη,fun _ he => hmin he⟩

end Energy

section Eigen

open scoped ComplexOrder

variable {X : Type} [Fintype X] {t μ : ℝ} {L : ℕ} {ψ : Wave (Site L)}

theorem ladder_adj (x : X) (c : Bool) : (ladder x c)ᴴ = ladder x (!c) := by
  ext σ τ : 1
  have iff : (τ x = c ∧ σ = Function.update τ x (!c)) ↔
      (σ x = !c ∧ τ = Function.update σ x (!(!c))) := by
    constructor
    · rintro ⟨h,rfl⟩
      simp [h]
    · rintro ⟨h,rfl⟩
      simp [h]
  simp [ladder, iff, apply_ite (star : ℂ → ℂ)]

theorem hop_adj (x y : X) : (hop x y)ᴴ = hop y x := by
  simp [hop, Matrix.conjTranspose_mul, ladder_adj]

theorem hamiltonian_hermitian (t μ : ℝ) (L : ℕ) : (hamiltonian t μ L).IsHermitian := by
  unfold Matrix.IsHermitian hamiltonian
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, star_neg, Complex.star_def,
    Complex.conj_ofReal, hop_adj, add_comm]

theorem ev_real {A : Op X} (hA : A.IsHermitian) (φ : Wave X) :
    ev φ A = ((ev φ A).re : ℂ) := by
  have he := ev_adjoint φ A
  rw [hA.eq] at he
  have hi := congrArg Complex.im he
  simp only [Complex.conj_im] at hi
  exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)

theorem ev_real_le_posSemidef {A : Op X} (hA : A.IsHermitian)
    (h : ∀ φ, 0 ≤ (ev φ A).re) : A.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hA
  intro φ
  change 0 ≤ ev φ A
  rw [ev_real hA φ]
  exact_mod_cast h φ

theorem quadratic_kernel {A : Op X} (ha : A.PosSemidef) {φ : Wave X} :
    (ev φ A).re = 0 ↔ A *ᵥ φ = 0 := by
  rw [← ha.dotProduct_mulVec_zero_iff]
  change _ ↔ ev φ A = 0
  exact ⟨fun h => (ev_real ha.isHermitian φ).trans (by rw [h]; simp),
    fun h => by rw [h]; rfl⟩

theorem pure_homogeneous (t μ : ℝ) (L : ℕ) (φ : Wave (Site L)) :
    ∃ η, mass η = 1 ∧ energy t μ L φ = mass φ * energy t μ L η := by
  obtain ⟨η,he,hη⟩ := pure_normalize φ
  refine ⟨η,he,?_⟩
  rw [← total_pure, ← total_pure, hη]
  simp only [total, pair, Pi.smul_apply, Complex.smul_re, smul_eq_mul,
    ← Finset.mul_sum, Finset.sum_sub_distrib]
  ring

theorem Ground.rayleigh (h : Ground t μ L ψ) (φ : Wave (Site L)) :
    energy t μ L ψ * mass φ ≤ energy t μ L φ := by
  obtain ⟨η,hη,he⟩ := pure_homogeneous t μ L φ
  rw [he, mul_comm]
  exact mul_le_mul_of_nonneg_left (h.2 η hη) (mass_nonneg _)

def shifted (t μ E : ℝ) (L : ℕ) : Op (Site L) :=
  hamiltonian t μ L - (E : ℂ) • (1 : Op (Site L))

theorem ev_shifted (t μ E : ℝ) (L : ℕ) (φ : Wave (Site L)) :
    (ev φ (shifted t μ E L)).re = energy t μ L φ - E * mass φ := by
  rw [shifted, ev_sub, ev_smul, ev_one]
  simp [energy]

theorem Ground.positive (h : Ground t μ L ψ) :
    (shifted t μ (energy t μ L ψ) L).PosSemidef := by
  apply ev_real_le_posSemidef
  · apply (hamiltonian_hermitian t μ L).sub
    simp [Matrix.IsHermitian, Matrix.conjTranspose_smul]
  · intro φ
    rw [ev_shifted]
    exact sub_nonneg.mpr (h.rayleigh φ)

def AtEnergy (t μ E : ℝ) (L : ℕ) (φ : Wave (Site L)) : Prop :=
  hamiltonian t μ L *ᵥ φ = (E : ℂ) • φ

theorem Ground.iff_eigen (h : Ground t μ L ψ) (φ : Wave (Site L)) :
    energy t μ L φ = energy t μ L ψ * mass φ ↔ AtEnergy t μ (energy t μ L ψ) L φ := by
  rw [← sub_eq_zero, ← ev_shifted, quadratic_kernel h.positive]
  simp only [shifted, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    sub_eq_zero, AtEnergy]

theorem Ground.eigen (h : Ground t μ L ψ) : AtEnergy t μ (energy t μ L ψ) L ψ :=
  (h.iff_eigen ψ).mp (by rw [h.1, mul_one])

theorem AtEnergy.combo {E : ℝ} {φ : Wave (Site L)} (h : AtEnergy t μ E L ψ)
    (k : AtEnergy t μ E L φ) (c d : ℂ) : AtEnergy t μ E L (c • ψ - d • φ) := by
  unfold AtEnergy at *
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, h, k,
    smul_sub, smul_comm c, smul_comm d]

end Eigen

section Hops

variable {X : Type} [Fintype X] {x y : X} {L : ℕ} {t μ : ℝ}

theorem number_action (x : X) (ψ : Wave X) (σ : Config X) :
    (hop x x *ᵥ ψ) σ = if σ x then ψ σ else 0 := by
  rw [hop, ← Matrix.mulVec_mulVec, ladder_apply, ladder_apply]
  by_cases hx : σ x = true
  · simp only [hx, ite_true, Bool.not_true, Bool.not_false, Function.update_self,
      Function.update_idem]
    rw [← hx, Function.update_eq_self]
  · simp [hx]

omit [Fintype X] in
theorem swap_of_bits [DecidableEq X] (h : x ≠ y) (σ : Config X) :
    σ ∘ Equiv.swap x y = Function.update (Function.update σ x (σ y)) y (σ x) := by
  funext z
  by_cases h₁ : z = x
  · subst z; simp [h]
  by_cases h₂ : z = y
  · subst z; simp
  simp [Equiv.swap_apply_of_ne_of_ne h₁ h₂, h₁, h₂]

theorem ladder_action_dec [DecidableEq X] (x : X) (c : Bool) (ψ : Wave X) (σ : Config X) :
    (ladder x c *ᵥ ψ) σ = if σ x = c then ψ (Function.update σ x (!c)) else 0 := by
  rw [ladder_apply]
  congr!

theorem hop_action [DecidableEq X] (h : x ≠ y) (ψ : Wave X) (σ : Config X) :
    (hop x y *ᵥ ψ) σ =
      if σ x = true ∧ σ y = false then ψ (σ ∘ Equiv.swap x y) else 0 := by
  rw [hop, ← Matrix.mulVec_mulVec, ladder_action_dec, ladder_action_dec, swap_of_bits h σ]
  have hn : y ≠ x := Ne.symm h
  simp only [Function.update_of_ne hn, Bool.not_true, Bool.not_false]
  cases σ x <;> cases σ y <;> simp

theorem exchange_action [DecidableEq X] (h : x ≠ y) (ψ : Wave X) (σ : Config X) :
    ((hop x y + (hop x y)ᴴ) *ᵥ ψ) σ =
      if σ x = σ y then 0 else ψ (σ ∘ Equiv.swap x y) := by
  rw [Matrix.add_mulVec, Pi.add_apply, hop_adj, hop_action h, hop_action (Ne.symm h),
    Equiv.swap_comm y x]
  cases σ x <;> cases σ y <;> simp

def modulus (ψ : Wave X) : Wave X := fun σ => ‖ψ σ‖

theorem mass_modulus (ψ : Wave X) : mass (modulus ψ) = mass ψ := by
  simp [mass, modulus]

theorem number_pair (ψ : Wave X) (x : X) :
    pair (pureMoments ψ) x x = ∑ σ, if σ x then ‖ψ σ‖ ^ 2 else 0 := by
  rw [pair_pure, ev, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [number_action]
  split <;> simp [Complex.conj_mul', ← Complex.ofReal_pow]

theorem number_modulus (ψ : Wave X) (x : X) :
    pair (pureMoments (modulus ψ)) x x = pair (pureMoments ψ) x x := by
  simp [number_pair, modulus]

theorem pair_modulus_le (ψ : Wave X) (x y : X) :
    pair (pureMoments ψ) x y ≤ pair (pureMoments (modulus ψ)) x y := by
  by_cases he : x = y
  · subst y; rw [number_modulus]
  rw [pair_pure, pair_pure, ev, ev, Complex.re_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun σ _ => ?_
  rw [hop_action he, hop_action he]
  split
  · simpa [modulus, norm_mul] using
      Complex.re_le_norm (conj (ψ σ) * ψ (σ ∘ Equiv.swap x y))
  · simp

theorem energy_modulus (ht : 0 ≤ t) (μ : ℝ) (L : ℕ) (ψ : Wave (Site L)) :
    energy t μ L (modulus ψ) ≤ energy t μ L ψ := by
  rw [← total_pure, ← total_pure]
  apply Finset.sum_le_sum
  intro x _
  rw [number_modulus]
  exact sub_le_sub (mul_le_mul_of_nonpos_left
    (Finset.sum_le_sum fun a _ => pair_modulus_le ψ x (x + project L (step a)))
    (by linarith : -2 * t ≤ 0)) le_rfl

theorem coord_one (L : ℕ) : (1 : Coord L) ≠ 0 := by
  intro h
  have he := congrArg ZMod.val h
  rw [ZMod.val_one'' (by omega), ZMod.val_zero] at he
  omega

theorem neighbor_ne (L : ℕ) (x : Site L) (a : Bool) : x ≠ x + project L (step a) := by
  have hs : project L (step a) ≠ 0 := by
    cases a <;> simp [step, project, Prod.ext_iff, coord_one]
  exact fun h => hs (add_left_cancel ((h.symm).trans (add_zero x).symm))

def swapWeight (L : ℕ) (σ : Config (Site L)) (ψ : Wave (Site L)) (x : Site L) (a : Bool) : ℂ :=
  let y := x + project L (step a)
  if σ x = σ y then 0 else ψ (σ ∘ Equiv.swap x y)

theorem hamiltonian_action (t μ : ℝ) (L : ℕ) (ψ : Wave (Site L)) (σ : Config (Site L)) :
    (hamiltonian t μ L *ᵥ ψ) σ =
      ∑ x, (-(t : ℂ) * (∑ a, swapWeight L σ ψ x a) - (μ : ℂ) * if σ x then ψ σ else 0) := by
  simp only [hamiltonian, Matrix.sum_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, bond,
    exchange_action (neighbor_ne L _ _), number_action, swapWeight]

end Hops

section Translation

variable {X : Type} [Fintype X] {L : ℕ} {t μ : ℝ} {ψ : Wave (Site L)}

def move {X : Type} (e : Equiv.Perm X) (ψ : Wave X) : Wave X := fun σ => ψ (σ ∘ e)

def actConfig {X : Type} (e : Equiv.Perm X) : Equiv.Perm (Config X) :=
  Equiv.arrowCongr e.symm (Equiv.refl Bool)

theorem move_mass (e : Equiv.Perm X) (ψ : Wave X) : mass (move e ψ) = mass ψ :=
  Equiv.sum_comp (actConfig e) (fun σ => ‖ψ σ‖ ^ 2)

theorem move_word (e : Equiv.Perm X) (ψ : Wave X) (w : Word X) (σ : Config X) :
    (wordOp (relabel e w) *ᵥ move e ψ) σ = (wordOp w *ᵥ ψ) (σ ∘ e) := by
  induction w generalizing σ with
  | nil => simp [move]
  | cons z w ih =>
    obtain ⟨x,c⟩ := z
    rw [relabel_cons, wordOp_cons, wordOp_cons, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ladder_apply, ladder_apply, ih,
      Function.update_comp_eq_of_injective _ e.injective]
    rfl

theorem move_moment (e : Equiv.Perm X) (ψ : Wave X) (w : Word X) :
    pureMoments (move e ψ) (relabel e w) = pureMoments ψ w := by
  simp only [pureMoments, ev, move_word]
  exact Equiv.sum_comp (actConfig e) (fun σ => conj (ψ σ) * (wordOp w *ᵥ ψ) σ)

theorem move_pair (e : Equiv.Perm X) (ψ : Wave X) (x y : X) :
    pair (pureMoments (move e ψ)) (e x) (e y) = pair (pureMoments ψ) x y :=
  congrArg Complex.re (move_moment e ψ [(x,true),(y,false)])

def translate (L : ℕ) (u : Site L) (ψ : Wave (Site L)) := move (Equiv.addLeft u) ψ

theorem translate_energy (t μ : ℝ) (L : ℕ) (u : Site L) (ψ : Wave (Site L)) :
    energy t μ L (translate L u ψ) = energy t μ L ψ := by
  rw [← total_pure, ← total_pure]
  unfold total translate
  rw [← Equiv.sum_comp (Equiv.addLeft u)
    (fun x => -2*t*(∑ a, pair (pureMoments (move (Equiv.addLeft u) ψ)) x
      (x + project L (step a))) - μ * pair (pureMoments (move (Equiv.addLeft u) ψ)) x x)]
  have h (x y : Site L) : pair (pureMoments (move (Equiv.addLeft u) ψ)) (u+x) (u+y) =
      pair (pureMoments ψ) x y := move_pair (Equiv.addLeft u) _ _ _
  simp only [Equiv.coe_addLeft, add_assoc, h]

theorem Ground.translate (h : Ground t μ L ψ) (u : Site L) :
    Ground t μ L (XY.translate L u ψ) := by
  refine ⟨(move_mass _ _).trans h.1, ?_⟩
  intro φ hφ
  rw [translate_energy]
  exact h.2 φ hφ

theorem translate_add (L : ℕ) (u v : Site L) (ψ : Wave (Site L)) :
    translate L u (translate L v ψ) = translate L (u+v) ψ := by
  funext σ
  simp [translate, move, Function.comp_def]

theorem average_eq_of_invariant (L : ℕ) (ψ : Wave (Site L))
    (hi : ∀ u, translate L u ψ = ψ) : averaged L ψ = inBox L ψ := by
  funext w
  have he (x : Site L) : pureMoments ψ (relabel (shiftMap L x) w) = inBox L ψ w := by
    have hs := move_moment (Equiv.addLeft x) ψ (relabel (project L) w)
    rw [relabel_comp, show move (Equiv.addLeft x) ψ = ψ from hi x] at hs
    exact hs
  rw [averaged_eq]
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hv : (volume L : ℂ) ≠ 0 := by exact_mod_cast (volume_pos L).ne'
  rw [show (Fintype.card (Site L) : ℂ) = (volume L : ℂ) by simp [volume], inv_mul_cancel_left₀ hv]

end Translation

end XY

module

public import Mathlib.Analysis.Convex.KreinMilman
public import XY.LocalAlgebra

/-!
# Positive local conditioning and mean clustering at extreme points
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY

section Sampling

variable {E : Type} [AddCommGroup E] [Module ℝ E]

def block (L : ℕ) (f : Site L → E) : E := ∑ i, (volume L)⁻¹ • f i

def sample (L : ℕ) (f : Cell → E) : E :=
  block L fun i => block L fun j => f (liftSite L j - liftSite L i)

theorem block_const (L : ℕ) (c : E) : block L (fun _ => c) = c := by
  rw [block,← Finset.sum_smul,sum_weight,one_smul]

theorem sample_const (L : ℕ) (c : E) : sample L (fun _ => c) = c := by
  simp only [sample, block_const]

theorem block_mem {s : Set E} (hs : Convex ℝ s) (L : ℕ) (f : Site L → E)
    (hf : ∀ i, f i ∈ s) : block L f ∈ s :=
  hs.sum_mem (fun _ _ => inv_nonneg.mpr (volume_pos L).le) (sum_weight L) (fun i _ => hf i)

theorem sample_mem {s : Set E} (hs : Convex ℝ s) (L : ℕ) (f : Cell → E)
    (hf : ∀ i, f i ∈ s) : sample L f ∈ s :=
  block_mem hs L _ fun _ => block_mem hs L _ fun _ => hf _

theorem sample_add (L : ℕ) (f g : Cell → E) :
    sample L (fun x => f x + g x) = sample L f + sample L g := by
  simp only [sample, block,smul_add,Finset.sum_add_distrib]

theorem sample_sub (L : ℕ) (f g : Cell → E) :
    sample L (fun x => f x - g x) = sample L f - sample L g := by
  simp only [sample, block,smul_sub,Finset.sum_sub_distrib]

theorem sample_mul (L : ℕ) (c : ℂ) (f : Cell → ℂ) :
    sample L (fun x => c * f x) = c * sample L f := by
  simp only [sample, block, Complex.real_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem sample_div (L : ℕ) (c : ℂ) (f : Cell → ℂ) :
    sample L (fun x => f x / c) = sample L f / c := by
  simp only [div_eq_inv_mul,sample_mul]

theorem sample_re (L : ℕ) (f : Cell → ℂ) :
    (sample L f).re = sample L (fun x => (f x).re) := by
  simp only [sample,block,Complex.re_sum,Complex.smul_re]

theorem sample_apply {X : Type} (L : ℕ) (f : Cell → Table X) (w : Word X) :
    sample L f w = sample L (fun x => f x w) := by
  simp only [sample, block, Finset.sum_apply,Pi.smul_apply]

theorem block_le (L : ℕ) {f g : Site L → ℝ} (h : ∀ i, f i ≤ g i) : block L f ≤ block L g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (inv_nonneg.mpr (volume_pos _).le)

theorem sample_le (L : ℕ) {f g : Cell → ℝ} (h : ∀ x, f x ≤ g x) : sample L f ≤ sample L g :=
  block_le L fun _ => block_le L fun _ => h _

theorem norm_block (L : ℕ) (f : Site L → ℂ) :
    ‖block L f‖ ≤ block L (fun i => ‖f i‖) := by
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (volume_pos L)),smul_eq_mul]

theorem norm_sample (L : ℕ) (f : Cell → ℂ) :
    ‖sample L f‖ ≤ sample L (fun x => ‖f x‖) :=
  (norm_block _ _).trans (block_le L fun _ => norm_block L _)

theorem block_formula (L : ℕ) (f : Site L → ℝ) : block L f = (∑ i, f i) / volume L := by
  simp [block,← Finset.mul_sum,div_eq_inv_mul]

theorem sample_bound (L : ℕ) (f : Cell → ℂ) (c : ℝ)
    (h : ∀ i, ∑ j, ‖f (liftSite L j - liftSite L i)‖ ≤ c) :
    ‖sample L f‖ ≤ c / volume L := by
  refine (norm_sample _ _).trans ?_
  conv_rhs => rw [← block_const L (c / volume L)]
  apply block_le
  intro i
  rw [block_formula]
  exact div_le_div_of_nonneg_right (h i) (volume_pos _).le

theorem volume_atTop : Tendsto volume atTop atTop := by
  apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R := ℝ))
  intro L
  rw [volume_eq]
  nlinarith [Nat.cast_nonneg (α := ℝ) L]

theorem sample_finite {f : Cell → ℂ} (h : ∀ᶠ x in cofinite, f x = 0) :
    Tendsto (fun L => sample L f) atTop (𝓝 0) := by
  have hf : {x | f x ≠ 0}.Finite := h
  let F := hf.toFinset
  let c := ∑ x ∈ F, ‖f x‖
  apply squeeze_zero_norm (a := fun L => c / volume L) _
    (tendsto_const_nhds.div_atTop volume_atTop)
  intro L
  apply sample_bound
  intro i
  let p (j : Site L) := liftSite L j - liftSite L i
  have hp : Function.Injective p := fun _ _ he => (liftSite L).injective (sub_left_inj.mp he)
  let A := Finset.univ.image p
  have he : ∑ j, ‖f (p j)‖ = ∑ x ∈ A, ‖f x‖ := by unfold A; rw [Finset.sum_image hp.injOn]
  refine he.le.trans ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := A ∪ F)
    Finset.subset_union_left (fun _ _ _ => norm_nonneg _)).trans_eq ?_
  symm
  refine Finset.sum_subset Finset.subset_union_right ?_
  intro x _ hx
  simp only [F,Set.Finite.mem_toFinset,Set.mem_ofPred_eq,ne_eq,not_not] at hx
  simp [hx]

theorem sample_change {f g : Cell → ℂ} (h : f =ᶠ[cofinite] g) :
    Tendsto (fun L => sample L f - sample L g) atTop (𝓝 0) := by
  simp_rw [← sample_sub]
  exact sample_finite (h.mono fun _ he => sub_eq_zero.mpr he)

theorem sample_shift_step (f : Cell → ℂ) (h : ∀ x, ‖f x‖ ≤ 1) (a : Bool) :
    Tendsto (fun L => sample L (fun x => f (x + step a)) - sample L f) atTop (𝓝 0) := by
  apply squeeze_zero_norm (a := fun L : ℕ => 2 / (L + 3 : ℝ)) _
    (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 3 tendsto_natCast_atTop_atTop))
  intro L
  let u := project L (step a)
  have hp (i : Site L) : block L (fun j => f (liftSite L (j+u) - liftSite L i)) =
      block L (fun j => f (liftSite L j - liftSite L i)) :=
    Equiv.sum_comp (Equiv.addRight u) (fun j => (volume L)⁻¹ • f (liftSite L j - liftSite L i))
  unfold sample
  conv_lhs => enter [1,2]; simp only [← hp]
  simp only [block,← Finset.sum_sub_distrib,← smul_sub]
  refine (norm_block L _).trans ?_
  conv_rhs => rw [← block_const L (2 / (L + 3 : ℝ))]
  refine block_le L fun i => (norm_block L _).trans ?_
  rw [block_formula,volume_eq,div_le_div_iff₀ (by positivity) (by positivity)]
  have he (j : Site L) :
      ‖f (liftSite L j - liftSite L i + step a) - f (liftSite L (j+u) - liftSite L i)‖ ≤
      if seam L j a then 2 else 0 := by
    split
    · exact (norm_sub_le _ _).trans ((add_le_add (h _) (h _)).trans_eq (by norm_num))
    · rename_i hn
      rw [show liftSite L (j + u) = _ from off_seam j a hn, sub_add_eq_add_sub, sub_self,norm_zero]
  have ht := Finset.sum_le_sum (s := Finset.univ) fun j _ => he j
  rw [seam_sum] at ht
  nlinarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ (L + 3 : ℝ) by positivity)]

end Sampling

section Post

variable {X Y Z T : Type}

def pull (f : X ↪ Y) (m : Table Y) : Table X := fun w => m (relabel f w)

@[simp] theorem pull_apply (f : X ↪ Y) (m : Table Y) (w : Word X) :
    pull f m w = m (relabel f w) := rfl

theorem pull_comp (f : X ↪ Y) (g : Y ↪ Z) (m : Table Z) :
    pull f (pull g m) = pull (f.trans g) m := by
  funext w; simp only [pull_apply,relabel_comp]; rfl

theorem Valid.rep {m : Table Y} (h : Valid m) [Fintype X] (f : X ↪ Y) : Rep (pull f m) :=
  ensemble_family (h _ f)

theorem pick_union [Fintype X] [Fintype Y] (f : X ↪ Z) (g : Y ↪ Z) :
    ∃ (F : Finset Z) (i : X ↪ F) (j : Y ↪ F),
      i.trans (inPatch F) = f ∧ j.trans (inPatch F) = g := by
  let F := Finset.univ.image f ∪ Finset.univ.image g
  let i : X ↪ F := ⟨fun x => ⟨f x,Finset.mem_union_left _ (Finset.mem_image_of_mem f
    (Finset.mem_univ x))⟩,fun _ _ he => f.injective (congrArg Subtype.val he)⟩
  let j : Y ↪ F := ⟨fun y => ⟨g y,Finset.mem_union_right _ (Finset.mem_image_of_mem g
    (Finset.mem_univ y))⟩,fun _ _ he => g.injective (congrArg Subtype.val he)⟩
  exact ⟨F,i,j,rfl,rfl⟩

variable [Fintype X] [Fintype Y] [Fintype T]

def sandwich (m : Table Z) (f : X ↪ Z) (A B : Op X) (w : Word Z) : ℂ :=
  ∑ σ, ∑ τ, ∑ α, ∑ β, A σ τ * (B α β * m
    (relabel f (matrixWord σ τ) ++ w ++ relabel f (matrixWord α β)))

def post (m : Table Z) (f : X ↪ Z) (A : Op X) : Table Z := sandwich m f Aᴴ A

omit [Fintype T] in
theorem sandwich_restrict (m : Table Z) (f : X ↪ T) (g : T ↪ Z) (A B : Op X) (w : Word T) :
    sandwich m (f.trans g) A B (relabel g w) = sandwich (pull g m) f A B w := by
  simp only [sandwich,pull_apply,relabel_append,relabel_comp]
  rfl

theorem sandwich_eval {m : Table T} (h : Rep m) (f : X ↪ T) (A B : Op X) (w : Word T) :
    sandwich m f A B w = moment m (extendOp f A * wordOp w * extendOp f B) := by
  conv_rhs => rw [matrix_expansion A]
  simp only [extend_sum,extend_smul,extend_word,Finset.sum_mul,Matrix.smul_mul,moment_sum,moment_smul]
  conv_rhs => rw [matrix_expansion B]
  simp only [extend_sum,extend_smul,extend_word,Finset.mul_sum,
    Matrix.mul_smul,moment_sum,moment_smul,← wordOp_append,h.word,Finset.mul_sum,sandwich]

omit [Fintype T] in
theorem post_restrict (m : Table Z) (f : X ↪ T) (g : T ↪ Z) (A : Op X) :
    pull g (post m (f.trans g) A) = post (pull g m) f A :=
  funext (sandwich_restrict _ _ _ _ _)

theorem post_eval {m : Table T} (h : Rep m) (f : X ↪ T) (A : Op X) :
    post m f A = fun w => moment m ((extendOp f A)ᴴ * wordOp w * extendOp f A) := by
  funext w
  rw [post,sandwich_eval h,extend_adj]

theorem Valid.post_state {m : Table Z} (h : Valid m) (f : X ↪ Z) (A : Op X)
    (hu : post m f A [] = 1) : Valid (post m f A) := by
  intro V _ g
  obtain ⟨F,i,j,rfl,rfl⟩ := pick_union f g
  refine Rep.normal (m := pull (j.trans (inPatch F)) (post m (i.trans (inPatch F)) A)) ?_ hu
  rw [← pull_comp,post_restrict,post_eval (h.rep _)]
  exact ((h.rep _).post _).restrict j

theorem post_far {m : Table Z} (h : Valid m) (f : X ↪ Z) (A : Op X) (w : Word Z)
    (hw : ∀ i, f i ∉ sites w) :
    post m f A w = sandwich m f (Aᴴ * A) 1 w := by
  let g := inPatch (sites w)
  obtain ⟨v,hv⟩ := local_word (w := w) (Finset.Subset.refl _)
  rw [← hv] at hw ⊢
  obtain ⟨F,i,j,hi,hj⟩ := pick_union f g
  change post m f A (relabel g v) = sandwich m f _ _ (relabel g v)
  change ∀ a, f a ∉ sites (relabel g v) at hw
  rw [← hi,← hj] at hw ⊢
  have he : ∀ a, i a ∉ sites (relabel j v) := by
    intro a ha
    apply hw a
    rw [show relabel (j.trans (inPatch F)) v = relabel (inPatch F) (relabel j v) from
      (relabel_comp (inPatch F) j v).symm,sites_relabel]
    exact Finset.mem_image_of_mem _ ha
  rw [show relabel (j.trans (inPatch F)) v = relabel (inPatch F) (relabel j v) from
    (relabel_comp (inPatch F) j v).symm,post, sandwich_restrict,sandwich_restrict,sandwich_eval (h.rep _),
    sandwich_eval (h.rep _),extend_one,mul_one,extend_mul,mul_assoc,
    ← (extend_commutes i A _ he).eq,mul_assoc]

end Post

section Tilt

open scoped ComplexOrder MatrixOrder

variable {X Y Z : Type} [Fintype X] {z : ℂ} {m : Table Z}

def tiltOp (v : Word X) (z : ℂ) (c : ℝ) : Op X :=
  ((1 - c/2 : ℝ) : ℂ) • (1 : Op X) +
    (1/4 : ℂ) • (z • wordOp v + (z • wordOp v)ᴴ)

theorem tilt_positive (v : Word X) (hz : ‖z‖ ≤ 1) {c : ℝ} (hc : c ≤ 1) :
    (tiltOp v z c).PosSemidef := by
  apply ev_real_le_posSemidef
  · rw [Matrix.IsHermitian,tiltOp]
    simp [Matrix.conjTranspose_smul, add_comm]
  intro ψ
  have hn : |(z * ev ψ (wordOp v)).re| ≤ mass ψ := (Complex.abs_re_le_norm (z * ev ψ (wordOp v))).trans (by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans (moment_bound v ψ))
  have hq := (abs_le.mp hn).1
  rw [tiltOp,ev_add,ev_smul,ev_one,ev_smul,ev_add,ev_adjoint,ev_smul]
  have he : ((1/4 : ℂ) * (z * ev ψ (wordOp v) + conj (z * ev ψ (wordOp v)))).re =
      (z * ev ψ (wordOp v)).re / 2 := by
    generalize (z * ev ψ (wordOp v)) = a
    norm_num [Complex.div_re,Complex.div_im]; ring
  rw [Complex.add_re,he,← Complex.ofReal_mul,Complex.ofReal_re]
  nlinarith [mass_nonneg ψ]

def tiltValue (m : Table Z) (v : Word Z) (z : ℂ) (w : Word Z) : ℂ :=
  m w + (z * (m (v++w) - m v * m w) + conj z * (m (adjW v ++ w) - m (adjW v) * m w))/4

theorem tilt_pair (m : Table Z) (v : Word Z) (z : ℂ) (w : Word Z) :
    m w = (tiltValue m v z w + tiltValue m v (-z) w)/2 := by
  simp only [tiltValue,map_neg]
  ring

theorem tilt_unit (h : Valid m) (v : Word Z) (z : ℂ) : tiltValue m v z [] = 1 := by
  simp [tiltValue,h.unit]

theorem tilt_eval {u : Table X} (h : Rep u) (v w : Word X) (z : ℂ) :
    moment u (tiltOp v z (z*u v).re * wordOp w) = tiltValue u v z w := by
  rw [tiltOp, add_mul,Matrix.smul_mul,one_mul,Matrix.smul_mul,add_mul,Matrix.smul_mul,
    Matrix.conjTranspose_smul,Matrix.smul_mul,← word_adjW,← wordOp_append,← wordOp_append]
  simp only [moment_add,moment_smul,h.word,tiltValue,h.conj,Complex.star_def,
    Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_div,Complex.ofReal_ofNat,
    Complex.re_eq_add_conj,map_mul]
  ring

theorem sandwich_tilt (h : Valid m) (f : X ↪ Z) (v : Word X) (w : Word Z) (z : ℂ) :
    sandwich m f (tiltOp v z (z * m (relabel f v)).re) 1 w =
    tiltValue m (relabel f v) z w := by
  let g := inPatch (sites w)
  obtain ⟨u,hu⟩ := local_word (w := w) (Finset.Subset.refl _)
  change relabel g u = w at hu
  obtain ⟨F,i,j,hi,hj⟩ := pick_union f g
  rw [← hu,← hi,← hj,show relabel (j.trans (inPatch F)) u = relabel (inPatch F) (relabel j u)
    from (relabel_comp (inPatch F) j u).symm,sandwich_restrict,sandwich_eval (h.rep _),
    extend_one,mul_one]
  have he : ∀ c, extendOp i (tiltOp v z c) = tiltOp (relabel i v) z c := by
    intro c
    simp only [tiltOp,extend_add,extend_smul,extend_one,extend_adj,extend_word]
  rw [he]
  rw [show m (relabel (i.trans (inPatch F)) v) = pull (inPatch F) m (relabel i v) from
    congrArg m (relabel_comp (inPatch F) i v).symm,tilt_eval (h.rep _)]
  simp only [tiltValue,pull_apply,relabel_append,relabel_adjW,relabel_comp]
  rfl

theorem tilt_exists (h : Valid m) (v : Word Z) (hz : ‖z‖ ≤ 1) :
    ∃ n : Table Z, Valid n ∧ ∀ w, Disjoint (sites v) (sites w) → n w = tiltValue m v z w := by
  let f := inPatch (sites v)
  obtain ⟨u,hu⟩ := local_word (w := v) (Finset.Subset.refl _)
  change relabel f u = v at hu
  have hc : (z * m v).re ≤ 1 := (Complex.re_le_norm _).trans (by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans (h.bound _))
  obtain ⟨A,hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (tilt_positive u hz hc).nonneg
  have he (w : Word Z) (hw : Disjoint (sites v) (sites w)) :
      post m f A w = tiltValue m v z w := by
    have hs (i) : f i ∉ sites w := Finset.disjoint_left.mp hw i.property
    rw [post_far h f A w hs,show Aᴴ * A = tiltOp u z (z*m v).re from hA.symm]
    simpa only [hu] using sandwich_tilt h f u w z
  exact ⟨post m f A,h.post_state f A (by rw [he [] (by simp [sites]),tilt_unit h]),he⟩

end Tilt

section Cesaro

variable {X : Type} {S : Shifts X} {m n : Table X}

theorem Shifts.far (S : Shifts X) (v w : Word X) :
    ∀ᶠ x in cofinite, Disjoint (sites v) (sites (S.word x w)) := by
  have h : ∀ᶠ x in cofinite, ∀ i ∈ sites w, S.τ x i ∉ sites v :=
    (eventually_all_finset _).mpr fun i _ =>
      (S.free i).tendsto_cofinite.eventually (sites v).eventually_cofinite_notMem
  filter_upwards [h] with x hx
  rw [Shifts.word,sites_relabel,Finset.disjoint_right]
  intro j hj
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
  exact hx i hi

theorem int_slide {A : Type} (f : ℤ → A) (h : ∀ n, f (n+1) = f n) (k : ℤ) : f k = f 0 := by
  induction k using Int.induction_on with
  | zero => rfl
  | succ n ih => exact (h _).trans ih
  | pred n ih =>
    rw [← h, sub_add_cancel]
    exact ih

theorem constant_of_steps {A : Type} (f : Cell → A) (h : ∀ a x, f (x + step a) = f x)
    (x : Cell) : f x = f 0 := by
  obtain ⟨x,y⟩ := x
  have hx (i) : f (i+1,y) = f (i,y) := by simpa [step] using h false (i,y)
  have hy (i) : f (0,i+1) = f (0,i) := by simpa [step] using h true (0,i)
  exact (int_slide (fun i => f (i,y)) hx x).trans (int_slide (fun j => f (0,j)) hy y)

def slide (S : Shifts X) (m : Table X) (x : Cell) : Table X := fun w => m (S.word x w)

def cesaro (S : Shifts X) (m : Table X) (L : ℕ) := sample L (slide S m)

theorem cesaro_apply (S : Shifts X) (m : Table X) (L : ℕ) (w : Word X) :
    cesaro S m L w = sample L (fun x => m (S.word x w)) := sample_apply _ _ _

theorem Valid.cesaro (h : Valid m) (S : Shifts X) (L : ℕ) : Valid (XY.cesaro S m L) :=
  sample_mem valid_convex _ _ (fun x => h.restrict ⟨_,S.inj x⟩)

theorem cesaro_limit (h : Valid m) {L : ℕ → ℕ} (hL : Tendsto L atTop atTop)
    (hn : Tendsto (cesaro S m ∘ L) atTop (𝓝 n)) : Stationary S n := by
  refine ⟨valid_closed.mem_of_tendsto hn (Eventually.of_forall fun _ => h.cesaro _ _),?_⟩
  intro x w
  have he (a : Bool) (u : Word X) : n (S.word (step a) u) = n u := by
    have hc := (tendsto_pi_nhds.mp hn (S.word (step a) u)).sub (tendsto_pi_nhds.mp hn u)
    simp only [Function.comp_apply,cesaro_apply,S.comp] at hc
    exact sub_eq_zero.mp (tendsto_nhds_unique hc
      ((sample_shift_step (fun x => m (S.word x u)) (fun _ => h.bound _) a).comp hL))
  have hs (a y) : n (S.word (y+step a) w) = n (S.word y w) := by
    rw [add_comm,← S.comp,he]
  simpa only [S.origin] using constant_of_steps (fun y => n (S.word y w)) hs x

theorem cesaro_subseq (h : Valid m) (S : Shifts X) [Countable X]
    {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) :
    ∃ (n : Table X) (u : ℕ → ℕ), Stationary S n ∧ StrictMono u ∧ Tendsto (cesaro S m ∘ L ∘ u) atTop (𝓝 n) := by
  obtain ⟨n,_,u,hu,hn⟩ := (table_compact X).tendsto_subseq
    (x := cesaro S m ∘ L) (fun i => (h.cesaro S _).mem)
  exact ⟨n,u,cesaro_limit h (hL.comp hu.tendsto_atTop) hn,hu,hn⟩

theorem sample_far {v : Word X} {z : ℂ} (S : Shifts X)
    (hn : ∀ w, Disjoint (sites v) (sites w) → n w = tiltValue m v z w) (w : Word X) :
    Tendsto (fun L => cesaro S n L w -
      sample L (fun x => tiltValue m v z (S.word x w))) atTop (𝓝 0) := by
  simp_rw [cesaro_apply]
  exact sample_change ((S.far v w).mono fun x hx => hn _ hx)

end Cesaro

section Cluster

variable {X : Type} [Countable X] {S : Shifts X} {m n : Table X}

omit [Countable X] in
theorem tilt_subseq {v : Word X} {z : ℂ} {L : ℕ → ℕ} {u : Table X}
    (hn : ∀ w, Disjoint (sites v) (sites w) → n w = tiltValue m v z w)
    (hL : Tendsto L atTop atTop)
    (hu : Tendsto (cesaro S n ∘ L) atTop (𝓝 u)) (w : Word X) :
    Tendsto (fun i => sample (L i) (fun x => tiltValue m v z (S.word x w))) atTop (𝓝 (u w)) := by
  have he := (tendsto_pi_nhds.mp hu w).sub ((sample_far S hn w).comp hL)
  simpa only [Function.comp_def,sub_sub_cancel,sub_zero] using he

theorem ErgodicTable.tilt (h : ErgodicTable S m) (v w : Word X) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Tendsto (fun L => sample L (fun x => tiltValue m v z (S.word x w))) atTop (𝓝 (m w)) := by
  obtain ⟨n,hn,he⟩ := tilt_exists h.1.1 v hz
  obtain ⟨p,hp,hf⟩ := tilt_exists h.1.1 v (show ‖-z‖ ≤ 1 by simpa)
  apply tendsto_of_subseq_tendsto
  intro L hL
  obtain ⟨u,f,hu,hf',htu⟩ := cesaro_subseq hn S hL
  obtain ⟨q,g,hq,hg,htq⟩ := cesaro_subseq hp S (hL.comp hf'.tendsto_atTop)
  have hb := (hL.comp hf'.tendsto_atTop).comp hg.tendsto_atTop
  have hv := tilt_subseq he hb (htu.comp hg.tendsto_atTop)
  have hw := tilt_subseq hf hb htq
  have ha (a : Word X) : m a = (u a + q a)/2 := by
    have hd := ((hv a).add (hw a)).div_const 2
    have hs (i : ℕ) : (sample (L (f (g i))) (fun x => tiltValue m v z (S.word x a)) +
        sample (L (f (g i))) (fun x => tiltValue m v (-z) (S.word x a))) / 2 = m a := by
      rw [← sample_add,← sample_div]
      simp only [← tilt_pair,h.1.2,sample_const]
    exact tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hd
      (Eventually.of_forall fun i => (hs i).symm)
  have heq := h.2 _ _ hu hq ha
  have hm : m w = u w := by rw [ha,heq]; ring
  refine ⟨f ∘ g,?_⟩
  simpa only [hm,Function.comp_apply] using hv w

omit [Countable X] in
theorem tilt_recover (m : Table X) (v w : Word X) :
    m (v++w) = m v * m w + 2 * ((tiltValue m v 1 w - m w) -
      Complex.I * (tiltValue m v Complex.I w - m w)) := by
  rw [tiltValue,tiltValue,map_one,Complex.conj_I]
  linear_combination ((m (v++w) - m v * m w - (m (adjW v ++ w) - m (adjW v)*m w))/2) *
    Complex.I_sq

theorem ErgodicTable.cluster (h : ErgodicTable S m) (v w : Word X) :
    Tendsto (fun L => sample L (fun x => m (v ++ S.word x w))) atTop (𝓝 (m v * m w)) := by
  have h1 := h.tilt v w (z := 1) (by simp)
  have hi := h.tilt v w (z := Complex.I) (by simp)
  have hm : Tendsto (fun _ : ℕ => m w) atTop (𝓝 (m w)) := tendsto_const_nhds
  have ha := (h1.sub hm).sub ((hi.sub hm).const_mul Complex.I)
  have hb := (ha.const_mul 2).const_add (m v * m w)
  simp only [sub_self,mul_zero,add_zero] at hb
  have he (x) := tilt_recover m v (S.word x w)
  simp only [he,h.1.2,sample_add,sample_mul,sample_sub,sample_const]
  exact hb

end Cluster

section Extreme

variable {X : Type} {t μ : ℝ} {ω η ξ : State}

def Mid (m u v : Table X) := ∀ w, m w = (u w + v w)/2

theorem Mid.eq {m u v : Table X} (h : Mid m u v) :
    (1/2 : ℝ) • u + (1/2 : ℝ) • v = m := by
  funext w
  simp only [Pi.add_apply,Pi.smul_apply,Complex.real_smul,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_ofNat,h w]
  ring

theorem peak {s : Set (Table X)} (hs : IsCompact s) {m : Table X} (hm : m ∈ s)
    {f : Table X → ℝ} (hc : Continuous f)
    (ha : ∀ u v w, Mid w u v → f w = (f u + f v)/2) :
    ∃ n ∈ s, f m ≤ f n ∧ ∀ u ∈ s, ∀ v ∈ s, Mid n u v → u = v := by
  obtain ⟨p,hp,hmax⟩ := hs.exists_isMaxOn ⟨m,hm⟩ hc.continuousOn
  have hk : IsCompact (s ∩ {n | f n = f p}) := hs.inter_right (isClosed_eq hc continuous_const)
  obtain ⟨n,hn⟩ := hk.extremePoints_nonempty ⟨p,hp,rfl⟩
  obtain ⟨⟨hsn,hfn⟩,he⟩ := mem_extremePoints.mp hn
  change f n = f p at hfn
  refine ⟨n,hsn,(hmax hm).trans_eq hfn.symm,?_⟩
  intro u hu v hv h
  have hu' : f u ≤ f p := hmax hu
  have hv' : f v ≤ f p := hmax hv
  have heq := ha u v n h
  have ho : n ∈ openSegment ℝ u v :=
    ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,h.eq⟩
  have hr := he u ⟨hu,show f u = f p by linarith⟩ v ⟨hv,show f v = f p by linarith⟩ ho
  exact hr.1.trans hr.2.symm

theorem min_iff : Minimizes t μ ω ↔ TI ω ∧ densityEnergy t μ ω = -pressure t μ := by
  constructor
  · exact fun h => ⟨h.1,h.pressure⟩
  · rintro ⟨h,he⟩
    obtain ⟨η,hη⟩ := ti_exists t μ
    exact ⟨h,fun ξ hx => he.le.trans (hη.pressure.symm.le.trans (hη.2 ξ hx))⟩

theorem min_compact (t μ : ℝ) : IsCompact {ω | Minimizes t μ ω} := by
  simp only [min_iff,Set.ofPred_and]
  exact (stationary_compact plane).inter_right (isClosed_eq (continuous_densityEnergy _ _) continuous_const)

theorem Mid.energy (h : Mid ω η ξ) (t μ : ℝ) :
    densityEnergy t μ ω = (densityEnergy t μ η + densityEnergy t μ ξ)/2 := by
  rw [← h.eq]
  simp only [densityEnergy,rho,corr,Pi.add_apply, Pi.smul_apply,Complex.add_re,Complex.smul_re,
    smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem Minimizes.split (h : Minimizes t μ ω) (hη : TI η) (hξ : TI ξ)
    (hm : Mid ω η ξ) : Minimizes t μ η ∧ Minimizes t μ ξ := by
  have he := hm.energy t μ
  have h₁ := h.2 η hη
  have h₂ := h.2 ξ hξ
  exact ⟨⟨hη,fun z hz => (show densityEnergy t μ η ≤ densityEnergy t μ ω by
    linarith).trans (h.2 z hz)⟩,⟨hξ,fun z hz => (show densityEnergy t μ ξ ≤
      densityEnergy t μ ω by linarith).trans (h.2 z hz)⟩⟩

theorem extreme_exists (t μ : ℝ) : ∃ ω, Extremal t μ ω := by
  obtain ⟨ω,h⟩ := ti_exists t μ
  obtain ⟨η,hη,_,he⟩ := peak (min_compact t μ) h (f := fun _ => 0) continuous_const
    (fun _ _ _ _ => by norm_num)
  exact ⟨η,hη,fun _ _ hu hv hm => he _ hu _ hv hm⟩

theorem Extremal.ergodic (h : Extremal t μ ω) : ErgodicTable plane ω := by
  refine ⟨h.1.1,?_⟩
  intro u v hu hv hm
  obtain ⟨hu',hv'⟩ := h.1.split hu hv hm
  exact h.2 u v hu' hv' hm

end Extreme

section Window

variable {X ι : Type} [Fintype X] [Fintype ι] {m : Table X} {ω : State} {t μ : ℝ}

theorem Rep.variance (h : Rep m) (hu : m [] = 1) (A : Op X) :
    ‖moment m A‖ ^ 2 ≤ (moment m (Aᴴ * A)).re := by
  let z := moment m A
  have he : moment m 1 = 1 := by simpa [hu] using h.word []
  have hp := h.square (A - z • 1)
  simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    sub_mul,mul_sub, Matrix.mul_smul,Matrix.smul_mul,mul_one,one_mul,moment_sub,moment_smul,
    he,mul_one,h.adj,Complex.star_def] at hp
  change ‖z‖^2 ≤ _
  change 0 ≤ (moment m (Aᴴ * A) - conj z * z - (z * conj z - z * conj z)).re at hp
  rw [sub_self,sub_zero,Complex.conj_mul', ← Complex.ofReal_pow, Complex.sub_re,Complex.ofReal_re] at hp
  exact sub_nonneg.mp hp

theorem window_mapped (ω : State) (f : X ↪ Cell) :
    window ω (Finset.univ.map f) =
      (∑ i, ∑ j, pair ω (f i) (f j)) / (Fintype.card X : ℝ)^2 := by
  simp [window,pair,corr]

theorem window_eq (ω : State) (F : Finset Cell) :
    window ω F = (∑ i : F, ∑ j : F, pair ω i j) / (F.card : ℝ)^2 := by
  have he : Finset.univ.map (inPatch F) = F := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
      exact j.property
    exact fun h => Finset.mem_map.mpr ⟨⟨i,h⟩,Finset.mem_univ _,rfl⟩
  have hh := window_mapped ω (inPatch F)
  rw [he,Fintype.card_coe] at hh
  exact hh

theorem mean_ladder (h : TI ω) (f : X ↪ Cell) :
    moment (pull f ω) (∑ i, ladder i false) = Fintype.card X * amplitude ω := by
  have he (i) : moment (pull f ω) (ladder i false) = amplitude ω := by
    rw [show ladder i false = wordOp [(i,false)] by simp, (h.1.valid.rep f).word]
    simpa [amplitude,pull] using h.2 (f i) [(0,false)]
  simp [moment_sum,he]

theorem sum_pair (h : TI ω) (f : X ↪ Cell) :
    (moment (pull f ω) ((∑ i, ladder i false)ᴴ * (∑ i, ladder i false))).re =
      ∑ i, ∑ j, pair ω (f i) (f j) := by
  have he (i j : X) : moment (pull f ω) (ladder i true * ladder j false) =
      corr ω (f i) (f j) := by
    rw [← hop,← hop_word,(h.1.valid.rep f).word]; rfl
  simp only [Matrix.conjTranspose_sum,ladder_adj,Bool.not_false,Finset.sum_mul,Finset.mul_sum,
    moment_sum,Complex.re_sum,he,corr,pair]
  rw [Finset.sum_comm]

theorem window_lower (h : TI ω) {F : Finset Cell} (hF : F.Nonempty) :
    ‖amplitude ω‖^2 ≤ window ω F := by
  have hpos : 0 < (F.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hF
  have hv := (h.1.valid.rep (inPatch F)).variance (h.1.valid.unit)
    (∑ i, ladder i false)
  rw [mean_ladder h,sum_pair h,norm_mul,Complex.norm_natCast,mul_pow,Fintype.card_coe] at hv
  rw [window_eq,le_div_iff₀ (sq_pos_of_pos hpos),mul_comm]
  exact hv

theorem amplitude_le (h : TI ω) : ‖amplitude ω‖^2 ≤ condensate ω := by
  apply le_csInf
  · exact ⟨_,{0},Finset.singleton_nonempty _,rfl⟩
  rintro _ ⟨F,hF,rfl⟩
  exact window_lower h hF

theorem condensate_le (h : TI ω) {F : Finset Cell} (hF : F.Nonempty) :
    condensate ω ≤ window ω F := by
  unfold condensate
  refine csInf_le ?_ ⟨F,hF,rfl⟩
  refine ⟨0,?_⟩
  rintro _ ⟨B,hB,rfl⟩
  exact (sq_nonneg _).trans (window_lower h hB)

theorem step_window (h : TI ω) (L : ℕ) :
    window ω (Finset.univ.map (liftSite L)) = sample L (fun x => (corr ω 0 x).re) := by
  have he (x y : Cell) : (corr ω 0 (y - x)).re = pair ω x y := by
    have hh := pair_shift h x (y-x)
    rw [add_sub_cancel] at hh
    exact hh.symm
  simp only [window_mapped,sample,block_formula,he,← Finset.sum_div,div_div,volume,pow_two]

theorem creation_amplitude (h : Local ω) :
    ω [(0,true)] = conj (amplitude ω) := h.valid.conj [(0,false)]

theorem Extremal.window_limit (h : Extremal t μ ω) :
    Tendsto (fun L => window ω (Finset.univ.map (liftSite L))) atTop (𝓝 (‖amplitude ω‖^2)) := by
  have he := h.ergodic.cluster [(0,true)] [(0,false)]
  have hs (x : Cell) : ω ([(0,true)] ++ plane.word x [(0,false)]) = corr ω 0 x := by
    simp [plane,Shifts.word,corr]
  have ha : ω [(0,true)] * ω [(0,false)] = (‖amplitude ω‖^2 : ℝ) := by
    rw [creation_amplitude h.1.1.1,← show amplitude ω = ω [(0,false)] from rfl,
      Complex.conj_mul',Complex.ofReal_pow]
  simp only [hs,ha] at he
  simp only [step_window h.1.1,← sample_re]
  simpa only [Function.comp_def,Complex.ofReal_re] using
    Complex.continuous_re.continuousAt.tendsto.comp he

theorem Extremal.condensed (h : Extremal t μ ω) :
    condensate ω = ‖amplitude ω‖^2 := by
  refine le_antisymm (ge_of_tendsto h.window_limit ?_) (amplitude_le h.1.1)
  exact Eventually.of_forall fun L =>
    condensate_le h.1.1 (F := Finset.univ.map (liftSite L)) Finset.univ_nonempty.map

end Window

end XY

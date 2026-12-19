module

public import Mathlib.GroupTheory.Perm.ClosureSwap
public import XY.FiniteState

/-!
# Surface error, the pressure limit and translation symmetry of box ground vectors
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY

section Thermo

variable {t μ : ℝ} {L : ℕ} {ψ : Wave (Site L)} {ω : State}

def liftSite (L : ℕ) : Site L ↪ Cell where
  toFun x := (x.1.val, x.2.val)
  inj' := by
    intro x y h
    exact Prod.ext (ZMod.val_injective _ (Int.ofNat_inj.mp (congrArg Prod.fst h)))
      (ZMod.val_injective _ (Int.ofNat_inj.mp (congrArg Prod.snd h)))

def last (L : ℕ) : Coord L := (L + 2 : ℕ)

theorem next_val (i : Coord L) (h : i ≠ last L) : (i+1).val = i.val + 1 := by
  have hi := i.val_lt
  have he : i.val ≠ L + 2 := fun he => h (by rw [last, ← he, ZMod.natCast_zmod_val])
  rw [ZMod.val_add, ZMod.val_one'' (by omega), Nat.mod_eq_of_lt (by omega)]

def seam (L : ℕ) (x : Site L) (a : Bool) := (if a then x.2 else x.1) = last L

theorem off_seam (x : Site L) (a : Bool) (h : ¬seam L x a) :
    liftSite L (x + project L (step a)) = liftSite L x + step a := by
  cases a
  · have hi : x.1 ≠ last L := h
    simp only [liftSite, Function.Embedding.coeFn_mk, project, step, Bool.false_eq_true,
      ite_false, Int.cast_zero, Int.cast_one, Prod.mk_add_mk, Prod.fst_add,
      Prod.snd_add, add_zero, next_val _ hi, Nat.cast_add, Nat.cast_one]
  · have hi : x.2 ≠ last L := h
    simp only [liftSite, Function.Embedding.coeFn_mk, project, step, ite_true, Int.cast_zero, Int.cast_one, Prod.mk_add_mk, Prod.fst_add,
      Prod.snd_add, add_zero, next_val _ hi, Nat.cast_add, Nat.cast_one]

theorem seam_sum (a : Bool) (c : ℝ) :
    (∑ x, if seam L x a then c else 0) = (L + 3 : ℝ) * c := by
  rw [Fintype.sum_prod_type]
  cases a
  · rw [Finset.sum_comm]
    simp [seam, Coord, ZMod.card]
  · simp [seam, Coord, ZMod.card]

theorem pair_shift (h : TI ω) (x y : Cell) : pair ω x (x + y) = pair ω 0 y := by
  have he := h.2 x [(0,true),(y,false)]
  simp only [relabel_cons, relabel_nil, add_zero] at he
  exact congrArg Complex.re he

theorem pair_abs (h : Local ω) (x y : Cell) : |pair ω x y| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (h.bound _)

theorem seam_edge (t : ℝ) (h : TI ω) (x : Site L) (a : Bool) :
    -2*t * pair ω (liftSite L x) (liftSite L (x + project L (step a))) ≤
      -2*t * pair ω 0 (step a) + if seam L x a then 4 * |t| else 0 := by
  split
  · have hb (x y : Cell) : |t * pair ω x y| ≤ |t| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg t) (pair_abs h.1 _ _)
    linarith [(abs_le.mp (hb (liftSite L x) (liftSite L (x + project L (step a))))).1,
      (abs_le.mp (hb 0 (step a))).2]
  · rename_i hn
    rw [off_seam x a hn, pair_shift h, add_zero]

theorem seam_total (t μ : ℝ) (L : ℕ) (h : TI ω) :
    total t μ L (fun w => ω (relabel (liftSite L) w)) ≤
      volume L * densityEnergy t μ ω + 8 * |t| * (L + 3 : ℝ) := by
  have hs (x : Site L) :
      -2*t * (∑ a, pair ω (liftSite L x) (liftSite L (x + project L (step a)))) -
        μ * pair ω (liftSite L x) (liftSite L x) ≤
      densityEnergy t μ ω + ∑ a, (if seam L x a then 4 * |t| else 0) := by
    have hn : pair ω (liftSite L x) (liftSite L x) = rho ω := by
      simpa [pair, rho] using pair_shift h (liftSite L x) 0
    have he := Finset.sum_le_sum (s := Finset.univ) (fun a _ => seam_edge t h x a)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at he
    rw [hn]
    change _ ≤ -2*t * (∑ a, pair ω 0 (step a)) - μ * rho ω + _
    linarith
  refine (Finset.sum_le_sum (s := Finset.univ) (fun x _ => hs x)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_comm (s := Finset.univ (α := Site L))]
  simp only [seam_sum, Fintype.sum_bool, volume]
  exact le_of_eq (by ring)

theorem Ground.comparison (hg : Ground t μ L ψ) (h : TI ω) :
    densityEnergy t μ (averaged L ψ) ≤ densityEnergy t μ ω + 8 * |t| / (L + 3 : ℝ) := by
  rw [XY.averaged_energy, div_le_iff₀ (volume_pos L)]
  refine ((hg.le_total (h.1 (Site L) (liftSite L))).trans (seam_total t μ L h)).trans ?_
  rw [volume_eq]
  have hl : (0 : ℝ) < L + 3 := by positivity
  exact le_of_eq (by field_simp)

theorem boundary_zero (t : ℝ) :
    Tendsto (fun L : ℕ => 8 * |t| / (L + 3 : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 3 tendsto_natCast_atTop_atTop)

theorem averaged_minimizes {L : ℕ → ℕ} {ψ : ∀ n, Wave (Site (L n))}
    (hL : Tendsto L atTop atTop) (hψ : ∀ n, Ground t μ (L n) (ψ n))
    (hw : Tendsto (fun n => averaged (L n) (ψ n)) atTop (𝓝 ω)) : Minimizes t μ ω := by
  refine ⟨averaged_limit hL (fun n => (hψ n).1) hw, ?_⟩
  intro η hη
  have he := (continuous_densityEnergy t μ).continuousAt.tendsto.comp hw
  have hv := (boundary_zero t).comp hL
  have hp := le_of_tendsto_of_tendsto he (tendsto_const_nhds.add hv)
    (Eventually.of_forall fun n => (hψ n).comparison hη)
  simpa using hp

theorem box_pressure_limit (t μ : ℝ) :
    Tendsto (boxPressure t μ) atTop (𝓝 (pressure t μ)) := by
  choose ψ hψ using exists_ground t μ
  apply tendsto_of_subseq_tendsto
  intro L hL
  obtain ⟨ω,_,u,hu,hω⟩ := bounded_compact.tendsto_subseq
    (x := fun n => averaged (L n) (ψ (L n))) (fun n => averaged_bound (hψ _).1)
  have hm := averaged_minimizes (ψ := fun n => ψ (L (u n))) (hL.comp hu.tendsto_atTop)
    (fun n => hψ _) hω
  refine ⟨u,?_⟩
  have he := ((continuous_densityEnergy t μ).continuousAt.tendsto.comp hω).neg
  simpa only [Function.comp_def, fun L => (hψ L).averaged_energy, hm.pressure, neg_neg] using he

end Thermo

section Bounds

variable {X : Type} [Fintype X] {x y : X} {ω : State}

theorem ladder_commute (h : x ≠ y) (a b : Bool) :
    ladder x a * ladder y b = ladder y b * ladder x a := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext σ
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ladder_apply, ladder_apply, ladder_apply,
    ladder_apply, Function.update_of_ne h, Function.update_of_ne (Ne.symm h),
    Function.update_comm h]
  by_cases hx : σ x = a <;> by_cases hy : σ y = b <;> simp [hx, hy]

theorem anti_commute (x : X) : ladder x false * ladder x true + hop x x = 1 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext σ
  rw [Matrix.add_mulVec, Pi.add_apply, number_action, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
    ladder_apply, ladder_apply]
  by_cases h : σ x = false
  · simp only [h, Bool.not_false, Bool.not_true, Function.update_self, Function.update_idem,
      ite_true, Bool.false_eq_true, ite_false, add_zero]
    rw [← h, Function.update_eq_self]
  · simp [h]

theorem real_adjoint_cross (ψ : Wave X) (A B : Op X) :
    (ev ψ (Bᴴ * A)).re = (ev ψ (Aᴴ * B)).re := by
  have he := ev_adjoint ψ (Aᴴ * B)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at he
  rw [he, Complex.conj_re]

theorem real_polar (ψ : Wave X) (A B : Op X) :
    2 * (ev ψ (Aᴴ * B)).re ≤ (ev ψ (Aᴴ * A)).re + (ev ψ (Bᴴ * B)).re := by
  have h : 0 ≤ (ev ψ ((A-B)ᴴ * (A-B))).re := by
    rw [ev_square, Complex.ofReal_re]
    exact mass_nonneg _
  simp only [Matrix.conjTranspose_sub, sub_mul, mul_sub, ev_sub, Complex.sub_re,
    real_adjoint_cross ψ A B] at h
  linarith

theorem number_range (ψ : Wave X) (x : X) :
    0 ≤ pair (pureMoments ψ) x x ∧ pair (pureMoments ψ) x x ≤ mass ψ := by
  rw [number_pair]
  constructor
  · exact Finset.sum_nonneg fun σ _ => by split <;> positivity
  exact Finset.sum_le_sum fun σ _ => by split <;> first | exact le_rfl | exact sq_nonneg _

theorem pair_particle (ψ : Wave X) (x y : X) :
    2 * pair (pureMoments ψ) x y ≤ pair (pureMoments ψ) x x + pair (pureMoments ψ) y y := by
  simpa only [pair_pure, hop, ladder_adj, Bool.not_false] using real_polar ψ (ladder x false) (ladder y false)

theorem pair_hole (ψ : Wave X) (h : x ≠ y) :
    2 * pair (pureMoments ψ) x y ≤
      2 * mass ψ - (pair (pureMoments ψ) x x + pair (pureMoments ψ) y y) := by
  have hh := real_polar ψ (ladder y true) (ladder x true)
  have ha (u : X) : ladder u false * ladder u true = 1 - hop u u :=
    eq_sub_of_add_eq (anti_commute u)
  simp only [ladder_adj, Bool.not_true, ha, ev_sub, ev_one, Complex.sub_re, Complex.ofReal_re,
    ladder_commute (Ne.symm h) false true] at hh
  simp only [pair_pure, hop]
  unfold hop at hh
  linarith

theorem ensemble_pair {m : Word X → ℂ} (hm : m ∈ ensembles X) (h : x ≠ y) :
    0 ≤ pair m x x ∧ pair m x x ≤ 1 ∧
    2 * pair m x y ≤ pair m x x + pair m y y ∧
    2 * pair m x y ≤ 2 - (pair m x x + pair m y y) := by
  refine ensemble_induction hm (fun m => 0 ≤ pair m x x ∧ pair m x x ≤ 1 ∧
    2 * pair m x y ≤ pair m x x + pair m y y ∧
    2 * pair m x y ≤ 2 - (pair m x x + pair m y y)) ?_ ?_ ?_
  · simp only [Set.ofPred_and]
    exact (isClosed_le continuous_const (by unfold pair; fun_prop)).inter
      ((isClosed_le (by unfold pair; fun_prop) continuous_const).inter
        ((isClosed_le (by unfold pair; fun_prop) (by unfold pair; fun_prop)).inter
          (isClosed_le (by unfold pair; fun_prop) (by unfold pair; fun_prop))))
  · intro u hu v hv a b ha hb hab
    have eq (i j) : pair (a • u + b • v) i j = a * pair u i j + b * pair v i j := by
      simp only [pair, Pi.add_apply, Pi.smul_apply, Complex.add_re, Complex.smul_re, smul_eq_mul]
    simp only [eq]
    exact ⟨add_nonneg (mul_nonneg ha hu.1) (mul_nonneg hb hv.1),
      by nlinarith [mul_le_mul_of_nonneg_left hu.2.1 ha, mul_le_mul_of_nonneg_left hv.2.1 hb],
      by nlinarith [mul_le_mul_of_nonneg_left hu.2.2.1 ha, mul_le_mul_of_nonneg_left hv.2.2.1 hb],
      by nlinarith [mul_le_mul_of_nonneg_left hu.2.2.2 ha, mul_le_mul_of_nonneg_left hv.2.2.2 hb]⟩
  · intro ψ hψ
    exact ⟨(number_range ψ x).1, (number_range ψ x).2.trans_eq hψ, pair_particle _ _ _,
      by simpa [hψ] using pair_hole ψ h⟩

theorem local_pair (h : Local ω) {x y : Cell} (hne : x ≠ y) :
    0 ≤ pair ω x x ∧ pair ω x x ≤ 1 ∧
    2 * pair ω x y ≤ pair ω x x + pair ω y y ∧
    2 * pair ω x y ≤ 2 - (pair ω x x + pair ω y y) := by
  let f : Bool ↪ Cell := ⟨fun c => if c then y else x, by
    intro a b he
    cases a <;> cases b <;> simp_all [Ne.symm hne]⟩
  have he := ensemble_pair (X := Bool) (h Bool f) (by decide : false ≠ true)
  exact he

theorem step_ne (a : Bool) : (0 : Cell) ≠ step a := by
  cases a <;> simp [step, Prod.ext_iff]

theorem rho_range (h : Local ω) : 0 ≤ rho ω ∧ rho ω ≤ 1 := by
  have he := local_pair h (step_ne false)
  exact ⟨he.1, he.2.1⟩

theorem pair_le_minority (h : TI ω) {y : Cell} (hy : 0 ≠ y) :
    (corr ω 0 y).re ≤ minority ω := by
  have he := local_pair h.1 hy
  have hd : pair ω y y = pair ω 0 0 := by
    simpa [pair] using congrArg Complex.re (h.2 y [(0,true),(0,false)])
  rw [hd] at he
  change pair ω 0 y ≤ min (pair ω 0 0) (1 - pair ω 0 0)
  exact le_min (by linarith [he.2.2.1]) (by linarith [he.2.2.2])

theorem G_le_minority (h : TI ω) : G ω ≤ minority ω :=
  pair_le_minority h (step_ne false)

theorem energy_lower {t : ℝ} (ht : 0 < t) (μ : ℝ) (h : TI ω) :
    -4*t*minority ω - μ*rho ω ≤ densityEnergy t μ ω := by
  have hx := pair_le_minority h (step_ne false)
  have hy := pair_le_minority h (step_ne true)
  rw [densityEnergy, Fintype.sum_bool]
  nlinarith

end Bounds

section Product

variable {X : Type} [Fintype X] {s : ℝ}

def prob (s : ℝ) (c : Bool) := if c then s else 1-s

def productWave (X : Type) [Fintype X] (s : ℝ) : Wave X :=
  fun σ => ∏ i, (Real.sqrt (prob s (σ i)) : ℂ)

theorem product_norm (hs : s ∈ Set.Icc (0 : ℝ) 1) (σ : Config X) :
    ‖productWave X s σ‖ ^ 2 = ∏ i, prob s (σ i) := by
  rw [productWave, norm_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt]
  unfold prob
  split
  · exact hs.1
  · exact sub_nonneg.mpr hs.2

theorem product_mass (X : Type) [Fintype X] (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    mass (productWave X s) = 1 := by
  unfold mass
  simp only [product_norm hs]
  rw [← Fintype.prod_sum (fun _ : X => prob s)]
  simp [prob]

theorem product_perm (σ : Config X) (e : Equiv.Perm X) :
    productWave X s (σ ∘ e) = productWave X s σ :=
  Equiv.prod_comp e (fun i => (Real.sqrt (prob s (σ i)) : ℂ))

def mark {X : Type} (x i : X) (c : Bool) (b : Bool) : ℝ :=
  if i = x then (if b = c then 1 else 0) else 1

theorem mark_prod (x : X) (c : Bool) (σ : Config X) :
    (∏ i, mark x i c (σ i)) = if σ x = c then 1 else 0 := by
  simp [mark, Finset.prod_ite_eq']

omit [Fintype X] in
theorem mark_sum (x i : X) (c : Bool) (s : ℝ) :
    (∑ b, prob s b * mark x i c b) = if i = x then prob s c else 1 := by
  by_cases h : i = x <;> cases c <;> simp [h, mark, prob]

theorem marked_two (x y : X) (h : x ≠ y) (c d : Bool) (s : ℝ) :
    (∑ σ : Config X, (∏ i, prob s (σ i)) * (if σ x = c then 1 else 0) *
      (if σ y = d then 1 else 0)) = prob s c * prob s d := by
  have hp (i : X) : (∑ b, prob s b * mark x i c b * mark y i d b) =
      (if i = x then prob s c else 1) * (if i = y then prob s d else 1) := by
    by_cases hx : i = x
    · have hy : i ≠ y := hx ▸ h
      have ht (b) : mark y i d b = 1 := by simp [mark,hy]
      simp only [ht, mul_one, mark_sum, ite_eq_right hy]
    · have ht (b) : mark x i c b = 1 := by simp [mark,hx]
      simp only [ht, mul_one, mark_sum, ite_eq_right hx, one_mul]
  simp_rw [← mark_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i : X => fun b : Bool =>
    prob s b * mark x i c b * mark y i d b)]
  simp only [hp, Finset.prod_mul_distrib]
  simp

theorem product_number (hs : s ∈ Set.Icc (0 : ℝ) 1) (x : X) :
    pair (pureMoments (productWave X s)) x x = s := by
  rw [number_pair]
  have he := Fintype.prod_sum (fun i : X => fun b : Bool => prob s b * mark x i true b)
  simp only [mark_sum, Finset.prod_mul_distrib, mark_prod] at he
  simp only [product_norm hs]
  simpa [mul_ite, prob] using he.symm

theorem product_hop (hs : s ∈ Set.Icc (0 : ℝ) 1) {x y : X} (h : x ≠ y) :
    pair (pureMoments (productWave X s)) x y = s*(1-s) := by
  rw [pair_pure, ev, Complex.re_sum]
  refine Eq.trans ?_ (marked_two x y h true false s)
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [hop_action h, product_perm, ← product_norm hs]
  cases σ x <;> cases σ y <;> simp [Complex.conj_mul', ← Complex.ofReal_pow]

theorem product_energy (t μ : ℝ) (L : ℕ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    energy t μ L (productWave _ s) = volume L * (-4*t*s*(1-s) - μ*s) := by
  rw [← total_pure]
  simp only [total, product_number hs, product_hop hs (neighbor_ne L _ _), Fintype.card_bool, Nat.cast_ofNat,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, volume]
  ring

theorem box_trial (t μ : ℝ) (L : ℕ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    4*t*s*(1-s) + μ*s ≤ boxPressure t μ L := by
  obtain ⟨ψ,hψ⟩ := exists_ground t μ L
  rw [hψ.pressure, le_div_iff₀ (volume_pos L)]
  have he := hψ.2 _ (product_mass (Site L) hs)
  rw [product_energy _ _ _ hs] at he
  linarith

theorem trial_lower {t μ : ℝ} (ht : 0 < t) (hμ : μ ∈ band t) :
    ∀ {P : ℝ}, (∀ s ∈ Set.Icc (0:ℝ) 1, 4*t*s*(1-s) + μ*s ≤ P) → 0 < P ∧ μ < P := by
  intro P hP
  obtain ⟨hl,hu⟩ := hμ
  let p := (4*t+μ)/(8*t)
  have hd : 0 < 8*t := by positivity
  have hp : 0 < p := (div_pos (by linarith) hd)
  have hq : p < 1 := (div_lt_one hd).mpr (by linarith)
  have hv := hP p ⟨hp.le,hq.le⟩
  have he : 4*t+μ = p*(8*t) := (div_mul_cancel₀ _ hd.ne').symm
  constructor
  · exact lt_of_lt_of_le (by nlinarith [mul_pos ht (sq_pos_of_pos hp), congrArg (p * ·) he]) hv
  · exact lt_of_lt_of_le (by nlinarith [mul_pos ht (sq_pos_of_pos (sub_pos.mpr hq)), congrArg (p * ·) he]) hv

theorem pressure_trial (t μ : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    4*t*s*(1-s) + μ*s ≤ pressure t μ :=
  ge_of_tendsto (box_pressure_limit t μ)
    (Eventually.of_forall fun L => box_trial t μ L hs)

theorem pressure_lower {t μ : ℝ} (ht : 0 < t) (hμ : μ ∈ band t) :
    0 < pressure t μ ∧ μ < pressure t μ :=
  trial_lower ht hμ (fun _ hs => pressure_trial t μ hs)

theorem interior_density {t μ : ℝ} {ω : State} (ht : 0 < t) (hμ : μ ∈ band t)
    (h : Minimizes t μ ω) : 0 < rho ω ∧ rho ω < 1 ∧ 0 < minority ω := by
  obtain ⟨ha,hb⟩ := pressure_lower ht hμ
  have he := energy_lower ht μ h.1
  rw [h.pressure] at he
  obtain ⟨hc,hd⟩ := rho_range h.1.1
  have h₁ : 0 < rho ω := hc.lt_of_ne (by
    intro e
    simp [minority, ← e] at he
    linarith)
  have h₂ : rho ω < 1 := hd.lt_of_ne (by
    intro e
    simp [minority, e] at he
    linarith)
  exact ⟨h₁,h₂,lt_min h₁ (sub_pos.mpr h₂)⟩

end Product

section Number

variable {X Y : Type} [Fintype X] {L : ℕ}

def diff {X : Type} (w : Word X) : ℤ := (w.map fun z => if z.2 then (1 : ℤ) else -1).sum

omit [Fintype X] in
theorem diff_relabel (e : X → Y) (w : Word X) : diff (relabel e w) = diff w := by
  simp [diff, relabel, Function.comp_def]

def numOp (X : Type) [Fintype X] : Op X := ∑ x, hop x x

theorem ladder_nilpotent (x : X) (a : Bool) : ladder x a * ladder x a = 0 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext σ
  rw [← Matrix.mulVec_mulVec, ladder_apply, ladder_apply, Function.update_self]
  cases a <;> simp

theorem site_charge (x : X) (a : Bool) :
    hop x x * ladder x a - ladder x a * hop x x =
      (if a then (1 : ℂ) else -1) • ladder x a := by
  have h : ladder x false * ladder x true = 1 - hop x x :=
    eq_sub_of_add_eq (anti_commute x)
  have ha : hop x x * ladder x false = 0 := by
    rw [hop, mul_assoc, ladder_nilpotent, mul_zero]
  have hb : ladder x true * hop x x = 0 := by
    rw [hop, ← mul_assoc, ladder_nilpotent, zero_mul]
  cases a
  · have he : ladder x false * hop x x = ladder x false := by
      conv_lhs => rw [hop, ← mul_assoc, h, sub_mul, one_mul, ha, sub_zero]
    simp [he, ha]
  · have he : hop x x * ladder x true = ladder x true := by
      conv_lhs => rw [hop, mul_assoc, h, mul_sub, mul_one, hb, sub_zero]
    simp [he, hb]

theorem comm_num_ladder (x : X) (a : Bool) :
    numOp X * ladder x a - ladder x a * numOp X =
      (if a then (1 : ℂ) else -1) • ladder x a := by
  rw [numOp, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single x]
  · exact site_charge x a
  · intro y _ hy
    rw [hop, mul_assoc, ladder_commute hy false a, ← mul_assoc,
      ladder_commute hy true a, mul_assoc, sub_self]
  · simp

theorem comm_num_word (w : Word X) :
    numOp X * wordOp w - wordOp w * numOp X = (diff w : ℂ) • wordOp w := by
  induction w with
  | nil => simp [diff]
  | cons z w ih =>
    obtain ⟨x,a⟩ := z
    have he : (diff ((x,a)::w) : ℂ) = (if a then 1 else -1) + (diff w : ℂ) := by
      cases a <;> simp [diff]
    rw [wordOp_cons, he, add_smul, ← Matrix.smul_mul, ← Matrix.mul_smul,
      ← comm_num_ladder, ← ih]
    noncomm_ring

theorem comm_num_hop (x y : X) : Commute (numOp X) (hop x y) := by
  have h := comm_num_word [(x,true),(y,false)]
  rw [hop_word] at h
  change numOp X * hop x y = hop x y * numOp X
  exact sub_eq_zero.mp (by simpa [diff] using h)

theorem num_thermal (t μ β : ℝ) (L : ℕ) :
    Commute (numOp (Site L)) (NormedSpace.exp ((-(β : ℂ)) • hamiltonian t μ L)) := by
  apply Commute.exp_right
  apply Commute.smul_right
  apply Commute.sum_right
  intro x _
  apply Commute.sub_right _ ((comm_num_hop x x).smul_right _)
  apply Commute.smul_right
  apply Commute.sum_right
  intro a _
  rw [bond, hop_adj]
  exact (comm_num_hop _ _).add_right (comm_num_hop _ _)

theorem charged_zero {R : Op X} (h : Commute (numOp X) R) (w : Word X) (hc : diff w ≠ 0) :
    (R * wordOp w).trace = 0 := by
  have he := congrArg (fun A => (R * A).trace) (comm_num_word w)
  rw [mul_sub, Matrix.trace_sub, ← mul_assoc, ← h.eq, mul_assoc, Matrix.trace_mul_comm,
    ← mul_assoc, sub_self, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (by exact_mod_cast hc)

theorem gibbs_symmetric (t μ β : ℝ) (L : ℕ) : Symmetric (gibbs t μ β L) := by
  intro w hw
  rw [gibbs, charged_zero (num_thermal t μ β L) _ (by rw [diff_relabel]; exact hw), zero_div]

end Number

section Transfer

variable {X : Type} [Fintype X] {L : ℕ}

def transfer (e : Equiv.Perm X) : Op X :=
  Matrix.of fun σ τ => if σ ∘ e = τ then 1 else 0

theorem transfer_action (e : Equiv.Perm X) (ψ : Wave X) :
    transfer e *ᵥ ψ = move e ψ := by
  funext σ
  simp [Matrix.mulVec, transfer, dotProduct, move]

theorem transfer_inverse (e : Equiv.Perm X) : transfer e * transfer e.symm = 1 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  rw [← Matrix.mulVec_mulVec, transfer_action, transfer_action, Matrix.one_mulVec]
  funext σ
  simp [move, Function.comp_def]

theorem transfer_word (e : Equiv.Perm X) (w : Word X) :
    SemiconjBy (transfer e) (wordOp w) (wordOp (relabel e w)) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, transfer_action, transfer_action]
  exact funext fun σ => (move_word e ψ w σ).symm

theorem transfer_hop (e : Equiv.Perm X) (x y : X) :
    SemiconjBy (transfer e) (hop x y) (hop (e x) (e y)) := by
  simpa only [relabel_cons, relabel_nil, hop_word] using transfer_word e [(x,true),(y,false)]

def term (t μ : ℝ) (L : ℕ) (x : Site L) : Op (Site L) :=
  (-(t : ℂ)) • (∑ a, (bond L x a + (bond L x a)ᴴ)) - (μ : ℂ) • hop x x

theorem translate_term (t μ : ℝ) (L : ℕ) (u x : Site L) :
    SemiconjBy (transfer (Equiv.addLeft u)) (term t μ L x) (term t μ L (u + x)) := by
  apply SemiconjBy.sub_right _ ((transfer_hop _ x x).smul_right (μ : ℂ))
  apply SemiconjBy.smul_right
  unfold SemiconjBy
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  simp only [bond, hop_adj, add_assoc]
  exact (transfer_hop (Equiv.addLeft u) x (x + project L (step a))).add_right
    (transfer_hop (Equiv.addLeft u) (x + project L (step a)) x)

theorem comm_translate (t μ : ℝ) (L : ℕ) (u : Site L) :
    Commute (transfer (Equiv.addLeft u)) (hamiltonian t μ L) := by
  change transfer (Equiv.addLeft u) * ∑ x, term t μ L x =
    (∑ x, term t μ L x) * transfer (Equiv.addLeft u)
  rw [Finset.mul_sum, Finset.sum_mul]
  simp_rw [fun x => (translate_term t μ L u x).eq]
  exact Equiv.sum_comp (Equiv.addLeft u) (fun x => term t μ L x * transfer (Equiv.addLeft u))

theorem trace_transfer {R : Op X} {e : Equiv.Perm X} (h : Commute (transfer e) R) (w : Word X) :
    (R * wordOp (relabel e w)).trace = (R * wordOp w).trace := by
  have hw := (transfer_word e w).eq
  let U := transfer e
  let V := transfer e.symm
  calc
    _ = (R * wordOp (relabel e w) * U * V).trace := by
      rw [Matrix.mul_assoc, show U * V = 1 from transfer_inverse _, mul_one]
    _ = (U * (R * wordOp w) * V).trace := by
      rw [Matrix.mul_assoc R, ← hw, ← Matrix.mul_assoc R, ← h.eq, Matrix.mul_assoc (transfer e) R]
    _ = _ := by
      rw [Matrix.trace_mul_cycle, show V * U = 1 from transfer_inverse e.symm, one_mul]

def thermalOp (t μ β : ℝ) (L : ℕ) :=
  NormedSpace.exp ((-(β : ℂ)) • hamiltonian t μ L)

def thermalMoments (t μ β : ℝ) (L : ℕ) (w : Word (Site L)) :=
  (thermalOp t μ β L * wordOp w).trace / (thermalOp t μ β L).trace

theorem thermal_shift (t μ β : ℝ) (L : ℕ) (u : Site L) (w : Word (Site L)) :
    thermalMoments t μ β L (relabel (Equiv.addLeft u) w) = thermalMoments t μ β L w := by
  unfold thermalMoments
  rw [trace_transfer (show Commute (transfer (Equiv.addLeft u)) (thermalOp t μ β L) from
    ((comm_translate t μ L u).smul_right _).exp_right)]

theorem gibbs_invariant (t μ β : ℝ) (L : ℕ) : Invariant (gibbs t μ β L) := by
  intro x w
  change thermalMoments t μ β L (relabel (project L) (relabel (x + ·) w)) =
    thermalMoments t μ β L (relabel (project L) w)
  rw [← thermal_shift t μ β L (project L x) (relabel (project L) w), relabel_comp, relabel_comp]
  simp [Function.comp_def]

end Transfer

section Perron

variable {L : ℕ} {t μ : ℝ} {ψ φ : Wave (Site L)}

theorem Ground.modulus_eigen (hg : Ground t μ L ψ) (ht : 0 < t)
    (h : AtEnergy t μ (energy t μ L ψ) L φ) :
    AtEnergy t μ (energy t μ L ψ) L (modulus φ) := by
  rw [← hg.iff_eigen, mass_modulus]
  exact le_antisymm ((energy_modulus ht.le μ L φ).trans_eq ((hg.iff_eigen φ).mpr h))
    (by simpa [mass_modulus] using hg.rayleigh (modulus φ))

theorem Ground.modulus (hg : Ground t μ L ψ) (ht : 0 < t) :
    Ground t μ L (XY.modulus ψ) :=
  ⟨(mass_modulus ψ).trans hg.1, fun _ hη => (energy_modulus ht.le _ _ _).trans (hg.2 _ hη)⟩

/-- Site permutations that carry zeros of the wave function into zeros. -/
def preserveZero (φ : Wave (Site L)) : Submonoid (Equiv.Perm (Site L)) where
  carrier := {e | ∀ σ, φ σ = 0 → φ (σ ∘ e) = 0}
  one_mem' := fun _ h => h
  mul_mem' := fun {e _f} he hf σ h => hf (σ ∘ e) (he σ h)

theorem swap_if_eq {X : Type} [DecidableEq X] (σ : Config X) {x y : X} (h : σ x = σ y) :
    σ ∘ Equiv.swap x y = σ := by
  funext z
  by_cases hx : z = x
  · subst z; simpa using h.symm
  by_cases hy : z = y
  · subst z; simpa using h
  simp [Equiv.swap_apply_of_ne_of_ne hx hy]

theorem Ground.zero_hop (hg : Ground t μ L ψ) (ht : 0 < t)
    (h : AtEnergy t μ (energy t μ L ψ) L φ) (x : Site L) (a : Bool) :
    Equiv.swap x (x + project L (step a)) ∈ preserveZero φ := by
  intro σ hz
  by_cases he : σ x = σ (x + project L (step a))
  · rwa [swap_if_eq σ he]
  have hh := congrFun (hg.modulus_eigen ht h) σ
  have hz' : XY.modulus φ σ = 0 := by simp [XY.modulus, hz]
  rw [hamiltonian_action, Pi.smul_apply, hz', smul_zero] at hh
  simp only [ite_self, mul_zero, sub_zero, ← Finset.mul_sum] at hh
  have hne : -(t : ℂ) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast ht.ne')
  have ht₀ := (mul_eq_zero.mp hh).resolve_left hne
  have hs := congrArg Complex.re ht₀
  simp only [Complex.re_sum, Complex.zero_re] at hs
  have hn (u : Site L) (b : Bool) :
      0 ≤ (swapWeight L σ (XY.modulus φ) u b).re := by
    unfold swapWeight
    dsimp only
    split <;> simp [XY.modulus]
  have hx := (Finset.sum_eq_zero_iff_of_nonneg
    (fun u _ => Finset.sum_nonneg fun b _ => hn u b)).mp hs x (Finset.mem_univ x)
  have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hn x b)).mp hx a (Finset.mem_univ a)
  simpa [swapWeight, he, XY.modulus] using ha

theorem swaps_generate (M : Submonoid (Equiv.Perm (Site L)))
    (hs : ∀ x : Site L, ∀ a : Bool, Equiv.swap x (x + project L (step a)) ∈ M)
    (e : Equiv.Perm (Site L)) : e ∈ M := by
  have hor (n : ℕ) : Equiv.swap 0 ((n : Coord L), (0 : Coord L)) ∈ M := by
    induction n with
    | zero => simpa [show ((0 : Coord L), (0 : Coord L)) = (0 : Site L) from rfl] using
        (show Equiv.swap (0 : Site L) 0 ∈ M by rw [Equiv.swap_self]; exact M.one_mem)
    | succ n ih =>
      apply SubmonoidClass.swap_mem_trans M ih
      simpa [step, project, Prod.mk_add_mk, Nat.cast_succ] using hs ((n : Coord L), 0) false
  have both (i : Coord L) (n : ℕ) : Equiv.swap 0 (i, (n : Coord L)) ∈ M := by
    induction n with
    | zero => simpa [ZMod.natCast_zmod_val] using hor i.val
    | succ n ih =>
      apply SubmonoidClass.swap_mem_trans M ih
      simpa [step, project, Prod.mk_add_mk, Nat.cast_succ] using hs (i, (n : Coord L)) true
  have fromZero (x : Site L) : Equiv.swap 0 x ∈ M := by
    simpa [ZMod.natCast_zmod_val] using both x.1 x.2.val
  induction e using Equiv.Perm.swap_induction_on with
  | one => exact M.one_mem
  | swap_mul e x y _ ih =>
    apply M.mul_mem _ ih
    exact SubmonoidClass.swap_mem_trans M (by rw [Equiv.swap_comm]; exact fromZero x) (fromZero y)

/-- A nonnegative translation-invariant ground vector dominating the original
one in absolute value. No normalization is needed for the eigen-equation. -/
def reference (L : ℕ) (ψ : Wave (Site L)) : Wave (Site L) := ∑ u, translate L u (modulus ψ)

theorem Ground.reference_eigen (hg : Ground t μ L ψ) (ht : 0 < t) :
    AtEnergy t μ (energy t μ L ψ) L (reference L ψ) := by
  unfold AtEnergy reference
  rw [Matrix.mulVec_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply (hg.iff_eigen _).mp
  rw [translate_energy, show mass (XY.translate L u (XY.modulus ψ)) = mass (XY.modulus ψ)
    from move_mass (Equiv.addLeft u) _]
  exact (hg.iff_eigen _).mpr (hg.modulus_eigen ht hg.eigen)

theorem reference_invariant (u : Site L) (σ : Config (Site L)) :
    reference L ψ (σ ∘ Equiv.addLeft u) = reference L ψ σ := by
  rw [reference, Finset.sum_apply, Finset.sum_apply]
  have he (v : Site L) : translate L v (modulus ψ) (σ ∘ Equiv.addLeft u) =
      translate L (u + v) (modulus ψ) σ := congrFun (translate_add L u v (modulus ψ)) σ
  simp_rw [he]
  exact Equiv.sum_comp (Equiv.addLeft u) (fun v => translate L v (modulus ψ) σ)

theorem reference_nonzero (σ : Config (Site L)) (h : ψ σ ≠ 0) : reference L ψ σ ≠ 0 := by
  have hp : 0 < (reference L ψ σ).re := by
    rw [reference, Finset.sum_apply, Complex.re_sum]
    apply Finset.sum_pos' (fun _ _ => by simp [translate, move, modulus])
    exact ⟨0, Finset.mem_univ _, by simpa [translate, move, modulus, Function.comp_def] using
      (norm_pos_iff.mpr h)⟩
  exact fun hz => by rw [hz, Complex.zero_re] at hp; exact (lt_irrefl 0) hp

theorem Ground.invariant (hg : Ground t μ L ψ) (ht : 0 < t) (u : Site L) :
    XY.translate L u ψ = ψ := by
  have propagate {η} (hη : AtEnergy t μ (energy t μ L ψ) L η) (σ : Config (Site L))
      (hz : η σ = 0) : η (σ ∘ Equiv.addLeft u) = 0 :=
    (show Equiv.addLeft u ∈ preserveZero η from
      swaps_generate _ (hg.zero_hop ht hη) _) σ hz
  funext σ
  change ψ (σ ∘ Equiv.addLeft u) = ψ σ
  by_cases h : ψ σ = 0
  · exact (propagate hg.eigen σ h).trans h.symm
  have he := hg.eigen.combo (hg.reference_eigen ht) (reference L ψ σ) (ψ σ)
  have hz := propagate he σ (by simp [mul_comm])
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero, reference_invariant] at hz
  exact mul_left_cancel₀ (reference_nonzero σ h) (hz.trans (mul_comm _ _))

theorem Ground.averaged_eq (h : Ground t μ L ψ) (ht : 0 < t) : averaged L ψ = inBox L ψ :=
  average_eq_of_invariant L ψ (h.invariant ht)

theorem bulk_minimizes {ω : State} (ht : 0 < t) (h : Bulk t μ ω) : Minimizes t μ ω := by
  obtain ⟨l,φ,hl,hφ,hw⟩ := h
  apply averaged_minimizes (ψ := φ) hl hφ
  simp_rw [fun n => (hφ n).averaged_eq ht]
  exact hw

end Perron

end XY

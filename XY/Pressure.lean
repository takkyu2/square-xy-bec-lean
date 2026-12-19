module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.Order.IntermediateValue
public import XY.Gibbs

/-!
# Saturation fields, differentiability and the density map
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY

section Ceiling

variable {X : Type} [Fintype X] {ω : State}

omit [Fintype X] in
theorem re_pair_mix (u v : Word X → ℂ) (a b : ℝ) (x y : X) :
    pair (a • u + b • v) x y = a * pair u x y + b * pair v x y := by
  simp only [pair, Pi.add_apply, Pi.smul_apply, Complex.add_re, Complex.smul_re, smul_eq_mul]

theorem diag_pair (h : TI ω) (x : Cell) : pair ω x x = rho ω := by
  simpa [rho,pair] using congrArg Complex.re (h.2 x [(0,true),(0,false)])

def bit {X : Type} (σ : Config X) (x : X) : ℝ := if σ x then 1 else 0

def capPair {X : Type} (σ : Config X) (x y : X) : ℝ :=
  (bit σ x + bit σ y) / 2 - bit σ x * bit σ y + if x = y then bit σ x else 0

theorem pair_ceiling (ψ : Wave X) (x y : X) :
    pair (pureMoments ψ) x y ≤ ∑ σ, capPair σ x y * ‖ψ σ‖ ^ 2 := by
  by_cases h : x = y
  · subst y
    rw [number_pair]
    refine Finset.sum_le_sum fun σ _ => ?_
    cases he : σ x <;> simp [capPair, bit, he]
  let e := actConfig (Equiv.swap x y)
  have he (σ : Config X) : capPair (e σ) x y = capPair σ x y := by
    change capPair (σ ∘ Equiv.swap x y) x y = _
    simp [capPair, bit, h, add_comm, mul_comm]
  have hs : ∑ σ, capPair σ x y * ‖ψ (e σ)‖ ^ 2 = ∑ σ, capPair σ x y * ‖ψ σ‖ ^ 2 := by
    simpa only [he] using Equiv.sum_comp e (fun σ => capPair σ x y * ‖ψ σ‖ ^ 2)
  have hc : (ev ψ (hop x y + (hop x y)ᴴ)).re ≤
      ∑ σ, (capPair σ x y * ‖ψ σ‖ ^ 2 + capPair σ x y * ‖ψ (e σ)‖ ^ 2) := by
    rw [ev, Complex.re_sum]
    refine Finset.sum_le_sum fun σ _ => ?_
    rw [exchange_action h]
    change (conj (ψ σ) * (if σ x = σ y then 0 else ψ (e σ))).re ≤ _
    have hb := Complex.re_le_norm (conj (ψ σ) * ψ (e σ))
    rw [norm_mul, Complex.norm_conj] at hb
    simp [Complex.mul_re] at hb
    cases hx : σ x <;> cases hy : σ y <;> norm_num [capPair,bit,h,hx,hy] <;>
      nlinarith [sq_nonneg (‖ψ σ‖ - ‖ψ (e σ)‖)]
  rw [ev_add, ev_adjoint, Complex.add_re, Complex.conj_re, Finset.sum_add_distrib, hs] at hc
  rw [pair_pure]
  linarith

def occ {X : Type} [Fintype X] (σ : Config X) := ∑ x, bit σ x

theorem cap_total (σ : Config X) :
    ∑ x, ∑ y, capPair σ x y = (Fintype.card X + 1 : ℝ)*occ σ - (occ σ)^2 := by
  simp only [capPair, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, occ]
  ring

theorem diag_total (ψ : Wave X) :
    ∑ x, pair (pureMoments ψ) x x = ∑ σ, occ σ * ‖ψ σ‖ ^ 2 := by
  simp only [number_pair, occ, Finset.sum_mul, bit, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]

theorem pure_ceiling (ψ : Wave X) (c : ℝ) :
    ∑ x, ∑ y, pair (pureMoments ψ) x y ≤
    (Fintype.card X + 1 - 2*c) * (∑ x, pair (pureMoments ψ) x x) + c^2 * mass ψ := by
  refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => pair_ceiling ψ x y).trans ?_
  rw [diag_total, mass, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := X)) (t := Finset.univ (α := Config X))]
  refine Finset.sum_le_sum fun σ _ => ?_
  simp only [← Finset.sum_mul, cap_total]
  nlinarith only [mul_nonneg (sq_nonneg (occ σ - c)) (sq_nonneg ‖ψ σ‖)]

theorem ensemble_ceiling {m : Word X → ℂ} (hm : m ∈ ensembles X) (c : ℝ) :
    ∑ x, ∑ y, pair m x y ≤ (Fintype.card X + 1 - 2*c) * (∑ x, pair m x x) + c^2 := by
  let k : ℝ := Fintype.card X + 1 - 2*c
  refine ensemble_induction hm (fun m => ∑ x, ∑ y, pair m x y ≤ k * (∑ x, pair m x x) + c^2)
    (isClosed_le ?_ ?_) ?_ ?_
  · unfold pair; fun_prop
  · unfold pair; fun_prop
  · intro u hu v hv a b ha hb hab
    simp only [re_pair_mix, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith only [mul_le_mul_of_nonneg_left hu ha, mul_le_mul_of_nonneg_left hv hb,
      congrArg (· * c^2) hab]
  · intro ψ hψ
    simpa only [hψ,mul_one] using pure_ceiling ψ c

theorem ti_ceiling (h : TI ω) (f : X ↪ Cell) :
    ∑ i, ∑ j, pair ω (f i) (f j) ≤
      (Fintype.card X : ℝ)^2 * rho ω * (1-rho ω) + Fintype.card X * rho ω := by
  have he := ensemble_ceiling (h.1 X f) (Fintype.card X * rho ω)
  change ∑ i, ∑ j, pair ω (f i) (f j) ≤
    (Fintype.card X + 1 - 2*(Fintype.card X * rho ω)) *
      (∑ x, pair ω (f x) (f x)) + (Fintype.card X * rho ω)^2 at he
  simp only [diag_pair h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at he
  exact he.trans_eq (by ring)

end Ceiling

section Flat

variable {X : Type} [Fintype X] {ω : State}

def loss {X : Type} (m : Word X → ℂ) (x y : X) :=
  pair m x x + pair m y y - 2 * pair m x y

theorem pure_triangle (ψ : Wave X) (x y z : X) :
    loss (pureMoments ψ) x z ≤ 2 * (loss (pureMoments ψ) x y + loss (pureMoments ψ) y z) := by
  have hp := real_polar ψ (ladder x false - ladder y false) (ladder y false - ladder z false)
  have he (a b : X) : (ev ψ (ladder b true * ladder a false)).re =
      (ev ψ (ladder a true * ladder b false)).re := by
    simpa only [ladder_adj, Bool.not_false] using real_adjoint_cross ψ (ladder a false) (ladder b false)
  simp only [Matrix.conjTranspose_sub, sub_mul, mul_sub, ev_sub, Complex.sub_re,
    ladder_adj, Bool.not_false] at hp
  simp only [loss,pair_pure,hop]
  linarith only [hp, he x y, he y z]

theorem ensemble_triangle {m : Word X → ℂ} (hm : m ∈ ensembles X) (x y z : X) :
    loss m x z ≤ 2 * (loss m x y + loss m y z) := by
  refine ensemble_induction hm
    (fun u => loss u x z ≤ 2 * (loss u x y + loss u y z)) (isClosed_le ?_ ?_) ?_
    (fun ψ _ => pure_triangle ψ _ _ _)
  · unfold loss pair; fun_prop
  · unfold loss pair; fun_prop
  · intro u hu v hv a b ha hb _
    simp only [loss,re_pair_mix] at *
    linarith only [mul_le_mul_of_nonneg_left hu ha, mul_le_mul_of_nonneg_left hv hb]

theorem fringe_triangle (h : TI ω) (x y z : Cell) :
    rho ω - pair ω x z ≤ 2 * ((rho ω - pair ω x y) + (rho ω - pair ω y z)) := by
  let F : Finset Cell := {x,y,z}
  let f : F ↪ Cell := Function.Embedding.subtype _
  have hp : loss ω x z ≤ 2 * (loss ω x y + loss ω y z) :=
    ensemble_triangle (h.1 _ f) ⟨x,by simp [F]⟩ ⟨y,by simp [F]⟩ ⟨z,by simp [F]⟩
  simp only [loss, diag_pair h] at hp
  linarith

theorem pair_translate (h : TI ω) (x y z : Cell) :
    pair ω (x+y) (x+z) = pair ω y z := congrArg Complex.re (h.2 x [(y,true),(z,false)])

theorem pair_symm (h : Local ω) (x y : Cell) : pair ω x y = pair ω y x := by
  let F : Finset Cell := {x,y}
  let f : F ↪ Cell := Function.Embedding.subtype _
  let i : F := ⟨x,by simp [F]⟩
  let j : F := ⟨y,by simp [F]⟩
  refine ensemble_induction (h _ f) (fun m => pair m i j = pair m j i)
    (isClosed_eq (by unfold pair; fun_prop) (by unfold pair; fun_prop)) ?_ ?_
  · intro u hu v hv a b _ _ _
    rw [re_pair_mix,re_pair_mix,hu,hv]
  · intro ψ _
    rw [pair_pure,pair_pure,← hop_adj,ev_adjoint,Complex.conj_re]

theorem pair_upper (h : TI ω) (x y : Cell) : pair ω x y ≤ rho ω := by
  by_cases he : x = y
  · exact le_of_eq (he ▸ diag_pair h y : pair ω x y = rho ω)
  have hp := (local_pair h.1 he).2.2.1
  rw [diag_pair h, diag_pair h] at hp
  linarith

def row (n : ℕ) : Cell := (n,0)

theorem row_constant (h : TI ω) (he : G ω = rho ω) (n : ℕ) (x : Cell) :
    pair ω x (x + row n) = rho ω := by
  induction n with
  | zero => rw [show row 0 = 0 by ext <;> simp [row], add_zero, diag_pair h]
  | succ n ih =>
    have hv : pair ω (x + row n) (x + row (n+1)) = rho ω := by
      have hc : row (n+1) = row n + step false := by simp [row,step]
      rw [hc, ← add_assoc]
      simpa only [add_zero] using (pair_translate h (x+row n) 0 (step false)).trans he
    exact le_antisymm (pair_upper h _ _) (by linarith [fringe_triangle h x (x+row n) (x+row (n+1))])

theorem row_equal (h : TI ω) (he : G ω = rho ω) (i j : ℕ) :
    pair ω (row i) (row j) = rho ω := by
  have hv (n) : pair ω 0 (row n) = rho ω := by simpa using row_constant h he n 0
  exact le_antisymm (pair_upper h _ _) (by
    linarith [fringe_triangle h (row i) 0 (row j), hv i, hv j, pair_symm h.1 (row i) 0])

theorem empty_of_saturated (h : TI ω) (he : G ω = rho ω) : rho ω = 0 := by
  by_contra hn
  have hr := lt_of_le_of_ne (rho_range h.1).1 (Ne.symm hn)
  obtain ⟨n,hnr⟩ := exists_nat_gt (1/rho ω)
  have hn' : 1 < (n : ℝ) * rho ω := (div_lt_iff₀ hr).mp hnr
  let f : Fin n ↪ Cell := ⟨fun i => row i, by
    intro i j hij
    have ha : (i.val : ℤ) = (j.val : ℤ) := congrArg Prod.fst hij
    exact Fin.ext (by exact_mod_cast ha)⟩
  have hu := ti_ceiling h f
  have hrow (i j : Fin n) : pair ω (f i) (f j) = rho ω := row_equal h he i j
  simp only [hrow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hu
  nlinarith only [hu, mul_lt_mul_of_pos_left hn' (show 0 < (n : ℝ)*rho ω by linarith)]

end Flat

section Holes

variable {X Y : Type} {ω : State}

def flipW (w : Word X) : Word X := w.map fun z => (z.1,!z.2)

theorem flipW_relabel (f : X → Y) (w : Word X) :
    flipW (relabel f w) = relabel f (flipW w) := by simp [flipW, relabel]

def holes (m : Word X → ℂ) : Word X → ℂ := fun w => m (flipW w)

theorem holes_twice (m : Word X → ℂ) : holes (holes m) = m := by
  funext w
  simp [holes, flipW, Function.comp_def]

def flipC : Equiv.Perm (Config X) :=
  Function.Involutive.toPerm (fun σ x => !(σ x)) (by intro σ; funext i; simp)

def holeWave (ψ : Wave X) : Wave X := ψ ∘ flipC

variable [Fintype X]

theorem hole_mass (ψ : Wave X) : mass (holeWave ψ) = mass ψ :=
  Equiv.sum_comp flipC (fun σ => ‖ψ σ‖ ^ 2)

theorem hole_action (w : Word X) (ψ : Wave X) (σ : Config X) :
    (wordOp w *ᵥ holeWave ψ) σ = (wordOp (flipW w) *ᵥ ψ) (flipC σ) := by
  induction w generalizing σ with
  | nil => simp [flipW, holeWave]
  | cons z w ih =>
    obtain ⟨x,c⟩ := z
    change _ = (wordOp ((x,!c)::flipW w) *ᵥ ψ) (flipC σ)
    rw [wordOp_cons, wordOp_cons, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ladder_apply, ladder_apply, ih]
    have hu : flipC (Function.update σ x (!c)) = Function.update (flipC σ) x (!(!c)) := by
      funext y
      change (!(Function.update σ x (!c) y)) = _
      by_cases he : y = x
      · subst y; simp
      · rw [Function.update_of_ne he, Function.update_of_ne he]; rfl
    rw [hu]
    change _ = if (!(σ x)) = (!c) then _ else _
    cases σ x <;> cases c <;> simp

theorem hole_moments (ψ : Wave X) : holes (pureMoments ψ) = pureMoments (holeWave ψ) := by
  funext w
  simp only [holes, pureMoments, ev, hole_action]
  exact (Equiv.sum_comp flipC (fun σ => conj (ψ σ) * (wordOp (flipW w) *ᵥ ψ) σ)).symm

theorem ensemble_holes {m : Word X → ℂ} (h : m ∈ ensembles X) : holes m ∈ ensembles X := by
  have hc : Continuous (holes (X := X)) := continuous_pi fun _ => continuous_apply _
  refine ensemble_induction h (fun m => holes m ∈ ensembles X)
    (isClosed_closedConvexHull.preimage hc) ?_ ?_
  · intro u hu v hv a b ha hb hab
    exact convex_closedConvexHull hu hv ha hb hab
  · intro ψ hψ
    rw [hole_moments]
    exact pure_ensemble ((hole_mass ψ).trans hψ)

theorem holes_number {m : Word X → ℂ} (h : m ∈ ensembles X) (x : X) :
    pair (holes m) x x = 1 - pair m x x := by
  refine ensemble_induction h (fun m => pair (holes m) x x = 1 - pair m x x)
    (isClosed_eq (by unfold pair holes; fun_prop) (by unfold pair; fun_prop)) ?_ ?_
  · intro u hu v hv a b _ _ hab
    simp only [pair, holes, Pi.add_apply, Pi.smul_apply, Complex.add_re, Complex.smul_re,
      smul_eq_mul] at *
    nlinarith
  · intro ψ hψ
    have he := congrArg (fun A => (ev ψ A).re) (anti_commute x)
    simp only [ev_add, ev_one, Complex.add_re, Complex.ofReal_re, hψ] at he
    rw [pair_pure]
    change (ev ψ (ladder x false * (ladder x true * 1))).re = _
    rw [mul_one]
    exact eq_sub_of_add_eq he

theorem holes_pair {m : Word X → ℂ} (h : m ∈ ensembles X) {x y : X} (hne : x ≠ y) :
    pair (holes m) x y = pair m x y := by
  refine ensemble_induction h (fun m => pair (holes m) x y = pair m x y)
    (isClosed_eq (by unfold pair holes; fun_prop) (by unfold pair; fun_prop)) ?_ ?_
  · intro u hu v hv a b _ _ _
    simp only [pair, holes, Pi.add_apply, Pi.smul_apply, Complex.add_re, Complex.smul_re,
      smul_eq_mul] at *
    rw [hu,hv]
  · intro ψ _
    rw [pair_pure]
    change (ev ψ (ladder x false * (ladder y true * 1))).re = _
    rw [mul_one, ladder_commute hne, ← hop, ← hop_adj, ev_adjoint, Complex.conj_re]

theorem TI.holes (h : TI ω) : TI (XY.holes ω) := by
  constructor
  · intro Y _ f
    simp only [XY.holes, flipW_relabel]
    exact ensemble_holes (h.1 Y f)
  · intro x w
    rw [XY.holes, flipW_relabel]
    exact h.2 x (flipW w)

theorem rho_holes (h : Local ω) : rho (holes ω) = 1 - rho ω :=
  holes_number (h Unit ⟨fun _ => 0, Function.injective_of_subsingleton _⟩) ()

theorem local_holes_pair (h : Local ω) {x y : Cell} (hne : x ≠ y) :
    pair (holes ω) x y = pair ω x y := by
  let F : Finset Cell := {x,y}
  let f : F ↪ Cell := Function.Embedding.subtype _
  exact holes_pair (h _ f) (x := ⟨x,by simp [F]⟩) (y := ⟨y,by simp [F]⟩)
    (fun he => hne (congrArg Subtype.val he))

theorem energy_holes (t μ : ℝ) (h : Local ω) :
    densityEnergy t (-μ) (holes ω) = densityEnergy t μ ω + μ := by
  have he (a) : (corr (holes ω) 0 (step a)).re = (corr ω 0 (step a)).re :=
    local_holes_pair h (step_ne a)
  simp only [densityEnergy, he, rho_holes h]
  ring

theorem Minimizes.holes {t μ : ℝ} (h : Minimizes t μ ω) : Minimizes t (-μ) (XY.holes ω) := by
  refine ⟨h.1.holes,?_⟩
  intro η he
  rw [energy_holes t μ h.1.1]
  have hv := h.2 _ he.holes
  rw [← neg_neg μ, energy_holes t (-μ) he.1, neg_neg] at hv
  linarith

end Holes

section Equation

variable {t μ ν : ℝ} {ω η : State}

theorem empty_endpoint (ht : 0 < t) (hμ : μ ≤ -4*t) (h : Minimizes t μ ω) :
    rho ω = 0 := by
  have hp := pressure_trial t μ (s := 0) ⟨le_rfl,zero_le_one⟩
  have he := h.pressure
  rw [densityEnergy, Fintype.sum_bool] at he
  have hy : (corr ω 0 (step true)).re ≤ rho ω := pair_upper h.1 _ _
  refine empty_of_saturated h.1 (le_antisymm (pair_upper h.1 _ _) ?_)
  unfold G
  apply le_of_mul_le_mul_left _ ht
  linarith only [he,hp,mul_le_mul_of_nonneg_right hμ (rho_range h.1.1).1,
    mul_le_mul_of_nonneg_left hy ht.le]

theorem full_endpoint (ht : 0 < t) (hμ : 4*t ≤ μ) (h : Minimizes t μ ω) :
    rho ω = 1 := by
  have he := empty_endpoint ht (by linarith : -μ ≤ -4*t) h.holes
  rw [rho_holes h.1.1] at he
  linarith

theorem Minimizes.support (h : Minimizes t μ ω) (ν : ℝ) :
    XY.pressure t μ + (ν-μ)*rho ω ≤ XY.pressure t ν := by
  obtain ⟨η,hη⟩ := ti_exists t ν
  have hv := hη.2 _ h.1
  rw [hη.pressure] at hv
  have he := h.pressure
  unfold densityEnergy at hv he
  linarith

theorem Minimizes.monotone (h : Minimizes t μ ω) (k : Minimizes t ν η) (hle : μ < ν) :
    rho ω ≤ rho η := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hle)
  linarith [h.support ν,k.support μ]

theorem Minimizes.also (h : Minimizes t μ ω) (k : Minimizes t ν η)
    (he : rho ω = rho η) : Minimizes t ν ω := by
  refine ⟨h.1,fun ξ hx => le_trans ?_ (k.2 ξ hx)⟩
  have hv := h.2 _ k.1
  rw [densityEnergy, densityEnergy, he] at hv ⊢
  linarith

theorem energy_at (t μ ν : ℝ) (ω : State) :
    densityEnergy t ν ω = densityEnergy t μ ω + (μ-ν)*rho ω := by
  unfold densityEnergy
  ring

theorem minimizes_limit {ι : Type} {l : Filter ι} [l.NeBot] {m : ι → State} {v : ι → ℝ}
    (hv : Tendsto v l (𝓝 μ)) (hm : Tendsto m l (𝓝 ω))
    (h : ∀ i, Minimizes t (v i) (m i)) : Minimizes t μ ω := by
  have hc := (continuous_rho.continuousAt.tendsto.comp hm)
  refine ⟨limit_ti hm (Eventually.of_forall fun i => (h i).1),?_⟩
  intro η hη
  have hu := ((continuous_densityEnergy t μ).continuousAt.tendsto.comp hm).add
    (((tendsto_const_nhds (x := μ)).sub hv).mul hc)
  have hw : Tendsto (fun i => densityEnergy t μ η + (μ-v i)*rho η) l
      (𝓝 (densityEnergy t μ η + (μ-μ)*rho η)) :=
    tendsto_const_nhds.add ((tendsto_const_nhds.sub hv).mul tendsto_const_nhds)
  have hb := le_of_tendsto_of_tendsto hu hw (Eventually.of_forall fun i => by
    simp only [Function.comp_apply, ← energy_at]
    exact (h i).2 _ hη)
  simpa using hb

def chosen (t μ : ℝ) : State := (ti_exists t μ).choose
def selected (t μ : ℝ) := rho (chosen t μ)

theorem chosen_min (t μ : ℝ) : Minimizes t μ (chosen t μ) := (ti_exists t μ).choose_spec

def FixedDensity (t μ r : ℝ) : Prop := ∀ ω, Minimizes t μ ω → rho ω = r

theorem Agree.fixed (ha : Agree t μ) (h : Minimizes t μ ω) : FixedDensity t μ (rho ω) :=
  fun η hη => congrArg Complex.re (ha η ω hη h [(0,true),(0,false)] (by decide))

theorem density_limit {r : ℝ} (hd : FixedDensity t μ r) {ι : Type} {l : Filter ι}
    [l.IsCountablyGenerated] {m : ι → State} {v : ι → ℝ} (hv : Tendsto v l (𝓝 μ))
    (h : ∀ i, Minimizes t (v i) (m i)) : Tendsto (fun i => rho (m i)) l (𝓝 r) := by
  apply tendsto_of_subseq_tendsto
  intro u hu
  obtain ⟨η,w,_,hw,hη⟩ := ti_subseq (m := m ∘ u) (fun i => (h _).1)
  have hv' := (hv.comp hu).comp hw.tendsto_atTop
  have hk := minimizes_limit hv' hη (fun n => h _)
  rw [← hd η hk]
  exact ⟨w,continuous_rho.continuousAt.tendsto.comp hη⟩

theorem FixedDensity.selected_limit {r : ℝ} (hd : FixedDensity t μ r) :
    Tendsto (selected t) (𝓝 μ) (𝓝 r) :=
  density_limit hd tendsto_id (chosen_min t)

theorem FixedDensity.deriv {r : ℝ} (hd : FixedDensity t μ r) :
    HasDerivAt (pressure t) r μ := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hv := hd.selected_limit.mono_left (nhdsWithin_le_nhds (s := {μ}ᶜ))
  have hm : Tendsto (fun ν => min r (selected t ν)) (𝓝[≠] μ) (𝓝 r) := by
    simpa only [min_self] using (tendsto_const_nhds (x := r)).min hv
  have hM : Tendsto (fun ν => max r (selected t ν)) (𝓝[≠] μ) (𝓝 r) := by
    simpa only [max_self] using (tendsto_const_nhds (x := r)).max hv
  have hsl : ∀ᶠ ν in 𝓝[≠] μ, slope (pressure t) μ ν ∈ Set.Icc (min r (selected t ν))
      (max r (selected t ν)) := by
    filter_upwards [self_mem_nhdsWithin] with ν hν
    have hne : ν ≠ μ := hν
    have hp := (chosen_min t μ).support ν
    have hq := (chosen_min t ν).support μ
    rw [hd _ (chosen_min t μ)] at hp
    change pressure t ν + (μ-ν)*selected t ν ≤ _ at hq
    rw [slope_def_field]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hb := sub_neg.mpr hlt
      exact ⟨(min_le_right _ _).trans ((le_div_iff_of_neg hb).mpr (by linarith)),
        ((div_le_iff_of_neg hb).mpr (by linarith)).trans (le_max_left _ _)⟩
    · have hb := sub_pos.mpr hgt
      exact ⟨(min_le_left _ _).trans ((le_div_iff₀ hb).mpr (by linarith)),
        ((div_le_iff₀ hb).mpr (by linarith)).trans (le_max_right _ _)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hm hM
    (hsl.mono fun _ h => h.1) (hsl.mono fun _ h => h.2)

theorem left_density (ht : 0 < t) : FixedDensity t (-4*t) 0 :=
  fun _ h => empty_endpoint ht le_rfl h

theorem right_density (ht : 0 < t) : FixedDensity t (4*t) 1 :=
  fun _ h => full_endpoint ht le_rfl h

theorem density_edges (ht : 0 < t) :
    Tendsto (selected t) (𝓝 (-4*t)) (𝓝 0) ∧
    Tendsto (selected t) (𝓝 (4*t)) (𝓝 1) :=
  ⟨(left_density ht).selected_limit, (right_density ht).selected_limit⟩

end Equation

section Densities

variable {t μ ν : ℝ} {ω : State}

def UniqueRho (t : ℝ) : Prop := ∀ μ, FixedDensity t μ (selected t μ)

theorem unique_of_agree (ht : 0 < t) (ha : ∀ μ ∈ band t, Agree t μ) : UniqueRho t := by
  intro μ
  rcases le_or_gt μ (-4*t) with h|h
  · intro ω hw
    exact (empty_endpoint ht h hw).trans (empty_endpoint ht h (chosen_min t μ)).symm
  rcases le_or_gt (4*t) μ with k|k
  · intro ω hw
    exact (full_endpoint ht k hw).trans (full_endpoint ht k (chosen_min t μ)).symm
  exact (ha _ ⟨h,k⟩).fixed (chosen_min t μ)

theorem UniqueRho.filling_eq (h : UniqueRho t) : filling t = selected t := by
  funext μ
  exact (h μ).deriv.deriv

theorem UniqueRho.deriv_at (h : UniqueRho t) (hw : Minimizes t μ ω) :
    HasDerivAt (pressure t) (rho ω) μ := by
  rw [h μ ω hw]
  exact (h μ).deriv

theorem UniqueRho.continuous (h : UniqueRho t) : Continuous (filling t) := by
  rw [h.filling_eq]
  exact continuous_iff_continuousAt.mpr fun μ => (h μ).selected_limit

theorem UniqueRho.smooth (h : UniqueRho t) : ContDiff ℝ 1 (pressure t) :=
  contDiff_one_iff_deriv.mpr ⟨fun μ => (h μ).deriv.differentiableAt, h.continuous⟩

theorem UniqueRho.edges (h : UniqueRho t) (ht : 0 < t) :
    Tendsto (filling t) (𝓝[>] (-4 * t)) (𝓝 0) ∧
    Tendsto (filling t) (𝓝[<] (4 * t)) (𝓝 1) := by
  rw [h.filling_eq]
  exact ⟨(density_edges ht).1.mono_left nhdsWithin_le_nhds,
    (density_edges ht).2.mono_left nhdsWithin_le_nhds⟩

theorem UniqueRho.onto (h : UniqueRho t) (ht : 0 < t) :
    Set.SurjOn (filling t) (band t) (Set.Ioo 0 1) := by
  have ha : filling t (-4*t) = 0 := (left_density ht).deriv.deriv
  have hb : filling t (4*t) = 1 := (right_density ht).deriv.deriv
  have he := intermediate_value_Icc (by linarith : -4*t ≤ 4*t) h.continuous.continuousOn
  rw [ha,hb] at he
  intro r hr
  obtain ⟨μ,⟨hl,hu⟩,rfl⟩ := he ⟨hr.1.le,hr.2.le⟩
  exact ⟨μ,⟨hl.lt_of_ne (by rintro rfl; linarith [hr.1]),
      hu.lt_of_ne (by rintro rfl; linarith [hr.2])⟩,rfl⟩

def Separate (t : ℝ) : Prop :=
  ∀ μ ∈ band t, ∀ ν ∈ band t, μ < ν →
    ∃ ω, Minimizes t μ ω ∧ ¬ Minimizes t ν ω

theorem UniqueRho.strict (h : UniqueRho t) (hs : Separate t) :
    StrictMonoOn (filling t) (band t) := by
  intro μ hμ ν hν hlt
  obtain ⟨ω,hw,hne⟩ := hs μ hμ ν hν hlt
  have hv := chosen_min t ν
  rw [h.filling_eq, ← h μ _ hw, ← h ν _ hv]
  exact (hw.monotone hv hlt).lt_of_ne fun he => hne (hw.also hv he)

theorem UniqueRho.bij (h : UniqueRho t) (ht : 0 < t) (hs : Separate t) :
    Set.BijOn (filling t) (band t) (Set.Ioo 0 1) := by
  refine ⟨?_,(h.strict hs).injOn,h.onto ht⟩
  intro μ hμ
  have hp := interior_density ht hμ (chosen_min t μ)
  rw [h.filling_eq]
  exact ⟨hp.1,hp.2.1⟩

end Densities

end XY

module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import XY.Clustering

/-!
# The phase circle, separation of chemical potentials and finite windows
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY

section Rotation

variable {X Y : Type} {m : Table X} {S : Shifts X} {z : ℂ} {t μ : ℝ} {ω : State}

def wordPhase (q : X → ℂ) (w : Word X) : ℂ :=
  (w.map fun p => if p.2 then conj (q p.1) else q p.1).prod

def rotate (q : X → ℂ) (m : Table X) : Table X := fun w => wordPhase q w * m w

theorem phase_relabel (q : Y → ℂ) (f : X → Y) (w : Word X) :
    wordPhase q (relabel f w) = wordPhase (q ∘ f) w := by
  simp [wordPhase,relabel,Function.comp_def]

theorem rotate_pull (q : Y → ℂ) (f : X ↪ Y) (m : Table Y) :
    pull f (rotate q m) = rotate (q ∘ f) (pull f m) := by
  funext w
  simp [rotate,pull,phase_relabel]

theorem unit_mul_conj (h : ‖z‖ = 1) : z * conj z = 1 := by
  rw [mul_comm,Complex.conj_mul',h]; norm_num

theorem rotate_inv (q : X → ℂ) (hq : ∀ i, ‖q i‖ = 1) (m : Table X) :
    rotate (fun x => conj (q x)) (rotate q m) = m := by
  have he (w : Word X) : wordPhase (fun x => conj (q x)) w * wordPhase q w = 1 := by
    induction w with
    | nil => simp [wordPhase]
    | cons z w ih =>
      obtain ⟨i,c⟩ := z
      unfold wordPhase at *
      simp only [List.map_cons,List.prod_cons,starRingEnd_self_apply] at ih ⊢
      rw [mul_mul_mul_comm,ih,mul_one]
      cases c <;> simp [unit_mul_conj (hq i),mul_comm]
  funext w
  simp only [rotate,← mul_assoc,he,one_mul]

theorem phase_constant (hz : ‖z‖ = 1) (w : Word X) :
    wordPhase (fun _ => z) w = z ^ (-diff w) := by
  have hne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  have hc : conj z = z⁻¹ := (eq_inv_of_mul_eq_one_right (unit_mul_conj hz))
  induction w with
  | nil => simp [wordPhase,diff]
  | cons u w ih =>
    obtain ⟨x,b⟩ := u
    have hd : diff ((x,b)::w) = (if b then 1 else -1) + diff w := rfl
    rw [hd,neg_add,zpow_add₀ hne,← ih]
    cases b <;> simp [wordPhase,hc]

variable [Fintype X]

def wavePhase (q : X → ℂ) (σ : Config X) : ℂ := ∏ x, if σ x then q x else 1

def phased (q : X → ℂ) (ψ : Wave X) : Wave X := fun σ => wavePhase q σ * ψ σ

theorem wavePhase_norm (q : X → ℂ) (hq : ∀ i, ‖q i‖ = 1) (σ) :
    ‖wavePhase q σ‖ = 1 := by
  simp [wavePhase,norm_prod,apply_ite (fun a : ℂ => ‖a‖),hq]

theorem wavePhase_update (q : X → ℂ) (hq : ∀ i, ‖q i‖ = 1) (σ : Config X) (x : X) :
    wavePhase q (Function.update σ x (!(σ x))) =
      (if σ x then conj (q x) else q x) * wavePhase q σ := by
  rw [wavePhase,wavePhase,← Finset.mul_prod_erase _ _ (Finset.mem_univ x),
    ← Finset.mul_prod_erase _ (fun i => if σ i then q i else 1) (Finset.mem_univ x)]
  have he (i) (hi : i ∈ Finset.univ.erase x) :
      Function.update σ x (!(σ x)) i = σ i := Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
  have hh : (∏ i ∈ Finset.univ.erase x, if Function.update σ x (!(σ x)) i then q i else 1) =
      ∏ i ∈ Finset.univ.erase x, if σ i then q i else 1 :=
    Finset.prod_congr rfl fun i hi => by rw [he i hi]
  rw [hh,Function.update_self,← mul_assoc]
  cases σ x <;> simp [mul_comm,unit_mul_conj (hq x)]

theorem phase_action (q : X → ℂ) (hq : ∀ i, ‖q i‖ = 1) (ψ : Wave X) (w : Word X) (σ) :
    (wordOp w *ᵥ phased q ψ) σ =
    wordPhase q w * (wavePhase q σ * (wordOp w *ᵥ ψ) σ) := by
  induction w generalizing σ with
  | nil => simp [wordPhase,phased]
  | cons z w ih =>
    obtain ⟨x,b⟩ := z
    rw [wordOp_cons,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,ladder_apply,ladder_apply]
    by_cases he : σ x = b
    · subst b
      rw [ite_eq_left rfl,ite_eq_left rfl,ih,wavePhase_update q hq]
      simp only [wordPhase,List.map_cons,List.prod_cons]
      ring
    · simp [he]

theorem phase_moments (q : X → ℂ) (hq : ∀ i, ‖q i‖ = 1) (ψ : Wave X) :
    rotate q (pureMoments ψ) = pureMoments (phased q ψ) := by
  funext w
  rw [rotate,pureMoments,pureMoments,ev,ev,Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [phase_action q hq,phased,map_mul]
  have he := unit_mul_conj (wavePhase_norm q hq σ)
  linear_combination -wordPhase q w * conj (ψ σ) * (wordOp w *ᵥ ψ) σ * he

theorem ensemble_rotate {q : X → ℂ} (hq : ∀ i, ‖q i‖ = 1) (h : m ∈ ensembles X) :
    rotate q m ∈ ensembles X := by
  obtain ⟨ψ,rfl⟩ := ensemble_family h
  have he : rotate q (family ψ) = family (fun i => phased q (ψ i)) := by
    funext w
    simp only [family,Finset.sum_apply,← phase_moments q hq,rotate,Finset.mul_sum]
  rw [he]
  apply family_normal
  rw [← he]
  simp [rotate,wordPhase,ensemble_empty h]

end Rotation

section Symmetry

variable {X : Type} {m : Table X} {S : Shifts X} {q : X → ℂ}
  {t μ : ℝ} {ω : State} {z : ℂ}

theorem Valid.rotate (h : Valid m) (hq : ∀ i, ‖q i‖ = 1) : Valid (XY.rotate q m) := by
  intro Y _ f
  change pull f (XY.rotate q m) ∈ ensembles Y
  rw [rotate_pull]
  exact ensemble_rotate (fun i => hq _) (h Y f)

theorem Stationary.rotate (h : Stationary S m) (hq : ∀ i, ‖q i‖ = 1)
    (hs : ∀ x i, q (S.τ x i) = q i) : Stationary S (XY.rotate q m) := by
  refine ⟨h.1.rotate hq,?_⟩
  intro x w
  have he : q ∘ S.τ x = q := funext (hs x)
  simp only [XY.rotate,Shifts.word,phase_relabel,he]
  rw [show m (relabel (S.τ x) w) = m w from h.2 x w]

theorem ErgodicTable.rotate (h : ErgodicTable S m) (hq : ∀ i, ‖q i‖ = 1)
    (hs : ∀ x i, q (S.τ x i) = q i) : ErgodicTable S (XY.rotate q m) := by
  let p := fun i => conj (q i)
  have hp (i) : ‖p i‖ = 1 := by simp [p,hq]
  have ht (x i) : p (S.τ x i) = p i := by simp [p,hs]
  refine ⟨h.1.rotate hq hs,?_⟩
  intro u v hu hv hm
  have he : XY.rotate p u = XY.rotate p v := by
    apply h.2 _ _ (hu.rotate hp ht) (hv.rotate hp ht)
    intro w
    calc
      _ = XY.rotate p (XY.rotate q m) w := congrFun (rotate_inv _ hq m).symm w
      _ = _ := by
        change wordPhase p w * (XY.rotate q m w) = (wordPhase p w * u w + wordPhase p w * v w)/2
        rw [hm]
        ring
  have hh := congrArg (XY.rotate (fun i => conj (p i))) he
  rwa [rotate_inv _ hp,rotate_inv _ hp] at hh

def phase (z : ℂ) (ω : State) := rotate (fun _ => z) ω

theorem phase_neutral (hz : ‖z‖ = 1) (ω : State) (w) (hw : charge w = 0) :
    phase z ω w = ω w := by
  change diff w = 0 at hw
  rw [phase,rotate,phase_constant hz,hw,neg_zero,zpow_zero,one_mul]

theorem phase_amplitude (z : ℂ) (ω : State) : amplitude (phase z ω) = z * amplitude ω := by
  simp [amplitude,phase,rotate,wordPhase]

theorem phase_energy (hz : ‖z‖ = 1) (t μ : ℝ) (ω : State) :
    densityEnergy t μ (phase z ω) = densityEnergy t μ ω := by
  have he (x y) : phase z ω [(x,true),(y,false)] = ω [(x,true),(y,false)] :=
    phase_neutral hz _ _ (by simp [charge])
  simp only [densityEnergy,rho,corr,he]

theorem Minimizes.phase (h : Minimizes t μ ω) (hz : ‖z‖ = 1) :
    Minimizes t μ (XY.phase z ω) := by
  refine ⟨h.1.stationary.rotate (q := fun _ => z) (fun _ => hz) (by intros; rfl),?_⟩
  intro η he
  rw [phase_energy hz]
  exact h.2 _ he

theorem Extremal.phase (h : Extremal t μ ω) (hz : ‖z‖ = 1) :
    Extremal t μ (XY.phase z ω) := by
  have he := h.ergodic.rotate (q := fun _ => z) (fun _ => hz) (by intros; rfl)
  exact ⟨h.1.phase hz,fun u v hu hv => he.2 u v hu.1 hv.1⟩

end Symmetry

section PhaseCircle

variable {t μ : ℝ} {ω η ξ : State}

theorem Agree.corr_eq (ha : Agree t μ) (h : Minimizes t μ ω) (k : Minimizes t μ η) :
    corr ω = corr η := by
  funext x y
  exact ha ω η h k [(x,true),(y,false)] (by simp [charge])

theorem Agree.condensate_eq (ha : Agree t μ) (h : Minimizes t μ ω) (k : Minimizes t μ η) :
    condensate ω = condensate η := by
  simp only [condensate,window,ha.corr_eq h k]

theorem Agree.radius (ha : Agree t μ) (h : Minimizes t μ ω) (k : Extremal t μ η) :
    ‖amplitude η‖ = Real.sqrt (condensate ω) := by
  rw [ha.condensate_eq h k.1,k.condensed,Real.sqrt_sq (norm_nonneg _)]

theorem Agree.phase_unique (ha : Agree t μ) (h : Extremal t μ ω) (k : Extremal t μ η)
    (hn : amplitude ω ≠ 0) (he : amplitude ω = amplitude η) : ω = η := by
  have hp (c : Bool) : ω [(0,c)] = η [(0,c)] ∧ ω [(0,c)] ≠ 0 := by
    cases c
    · exact ⟨he,hn⟩
    · rw [creation_amplitude h.1.1.1,creation_amplitude k.1.1.1,← he]
      exact ⟨rfl,(map_ne_zero _).mpr hn⟩
  suffices ∀ n : ℕ, ∀ w : Word Cell, (diff w).natAbs ≤ n → ω w = η w by
    exact funext fun w => this _ w le_rfl
  intro n
  induction n with
  | zero =>
    intro w hw
    exact ha ω η h.1 k.1 w (show diff w = 0 by omega)
  | succ n ih =>
    intro w hw
    by_cases h0 : diff w = 0
    · exact ha _ _ h.1 k.1 w h0
    let c := decide (diff w < 0)
    have hb : (diff w + diff [(0,c)]).natAbs ≤ n := by
      by_cases hv : diff w < 0
      · rw [show diff [(0,c)] = 1 by rw [show c = true by simp [c,hv]]; rfl]
        omega
      · rw [show diff [(0,c)] = -1 by rw [show c = false by simp [c,hv]]; rfl]
        omega
    have hd (x : Cell) : ω (w ++ plane.word x [(0,c)]) = η (w ++ plane.word x [(0,c)]) := by
      apply ih
      rw [diff_add,Shifts.word,diff_relabel]
      exact hb
    have hl := h.ergodic.cluster w [(0,c)]
    simp only [hd] at hl
    have hr := tendsto_nhds_unique hl (k.ergodic.cluster w [(0,c)])
    rw [← (hp c).1] at hr
    exact mul_right_cancel₀ (hp c).2 hr

theorem Agree.circle (ha : Agree t μ) (h : Minimizes t μ ω) (hc : 0 < condensate ω) :
    Set.BijOn amplitude {η | Extremal t μ η} (Metric.sphere 0 (Real.sqrt (condensate ω))) := by
  have hn (η : State) (hη : Extremal t μ η) : amplitude η ≠ 0 :=
    norm_pos_iff.mp ((ha.radius h hη).symm ▸ Real.sqrt_pos.mpr hc)
  refine ⟨?_,?_,?_⟩
  · intro η hη
    rw [Metric.mem_sphere,dist_zero_right]
    exact ha.radius h hη
  · intro η hη ξ hξ he
    exact ha.phase_unique hη hξ (hn _ hη) he
  · intro z hz
    obtain ⟨η,hη⟩ := extreme_exists t μ
    rw [Metric.mem_sphere,dist_zero_right] at hz
    have hu : ‖z / amplitude η‖ = 1 := by
      rw [norm_div,hz,ha.radius h hη,div_self (Real.sqrt_pos.mpr hc).ne']
    refine ⟨_,hη.phase hu,?_⟩
    rw [phase_amplitude,div_mul_cancel₀ _ (hn _ hη)]

theorem Agree.real_order (ha : Agree t μ) (h : Minimizes t μ ω) (hc : 0 < condensate ω) :
    ∃ η, Extremal t μ η ∧ amplitude η = (Real.sqrt (condensate ω) : ℂ) := by
  apply (ha.circle h hc).2.2
  simp [abs_of_nonneg (Real.sqrt_nonneg (condensate ω))]

end PhaseCircle

section Turn

variable {X : Type} [Fintype X] {a b : ℝ}

def turn (x : X) (a b : ℝ) : Op X :=
  (a : ℂ) • (1 : Op X) + (b : ℂ) • (ladder x true - ladder x false)

theorem turn_adj (x : X) (a b : ℝ) : (turn x a b)ᴴ = turn x a (-b) := by
  simp [turn, Matrix.conjTranspose_smul,ladder_adj]
  rw [← smul_neg,neg_sub]

theorem turn_apply (x : X) (a b : ℝ) (ψ : Wave X) (σ : Config X) :
    (turn x a b *ᵥ ψ) σ =
    (a : ℂ) * ψ σ + (b : ℂ) *
    (if σ x then ψ (Function.update σ x false) else -ψ (Function.update σ x true)) := by
  simp only [turn, Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,Matrix.sub_mulVec,
    Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,ladder_apply]
  cases σ x <;> simp

theorem turn_unit (x : X) (h : a^2+b^2=1) : IsGate (turn x a b) := by
  unfold IsGate
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext σ
  have he (i : Bool) (hx : σ x = i) : Function.update σ x i = σ := by
    rw [← hx,Function.update_eq_self]
  have hc : (a : ℂ)^2+(b : ℂ)^2=1 := by exact_mod_cast h
  rw [turn_adj,← Matrix.mulVec_mulVec,turn_apply,Matrix.one_mulVec]
  cases hx : σ x <;> simp only [turn_apply,Function.update_self,Function.update_idem,he _ hx,hx,
    Complex.ofReal_neg,Bool.false_eq_true,ite_true,ite_false] <;>
    linear_combination ψ σ * hc

def changed (x : X) (c : Bool) (a b : ℝ) : Op X :=
  (a : ℂ)^2 • ladder x c - (b : ℂ)^2 • ladder x (!c) +
    ((a : ℂ)*b) • ((1 : Op X) - 2 • hop x x)

theorem turn_ladder (x : X) (c : Bool) (a b : ℝ) :
    act (turn x a b) (ladder x c) = changed x c a b := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext σ
  have he (i : Bool) (hx : σ x = i) : Function.update σ x i = σ := by
    rw [← hx,Function.update_eq_self]
  rw [act,turn_adj,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,turn_apply]
  simp only [changed, Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.sub_mulVec,
    Matrix.one_mulVec,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,number_action]
  cases c <;> cases hx : σ x <;>
    simp [turn_apply,ladder_apply,hx,he _ hx,Function.update_idem,two_smul] <;> ring

theorem turn_number (x : X) (a b : ℝ) :
    act (turn x a b) (hop x x) =
    (a : ℂ)^2 • hop x x + (b : ℂ)^2 • (1 - hop x x) +
      ((a : ℂ)*b) • (ladder x false + ladder x true) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext σ
  have he (i : Bool) (hx : σ x = i) : Function.update σ x i = σ := by
    rw [← hx,Function.update_eq_self]
  rw [act,turn_adj,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,turn_apply]
  simp only [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,
    Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  cases hx : σ x <;> simp [number_action,turn_apply,ladder_apply,hx,he _ hx,Function.update_idem] <;>
    ring

theorem turn_commute {x y : X} (h : x ≠ y) (c : Bool) (a b : ℝ) :
    Commute (ladder x c) (turn y a b) :=
  ((Commute.one_right _).smul_right _).add_right
    ((Commute.sub_right (ladder_commute h _ _) (ladder_commute h _ _)).smul_right _)

theorem turns (X : Type) [Fintype X] (h : a^2+b^2=1) :
    ∃ U : Op X, IsGate U ∧ (∀ x c, act U (ladder x c) = changed x c a b) ∧
    ∀ x, act U (hop x x) = act (turn x a b) (hop x x) := by
  obtain ⟨U,hu,he⟩ := pack_gates (fun x : X => turn x a b) (fun x => turn_unit x h) Finset.univ
  have hv (x : X) (c : Bool) : act U (ladder x c) = act (turn x a b) (ladder x c) := by
    rw [he x _ ?_,ite_eq_left (Finset.mem_univ _)]
    intro y hy
    have hp := fun d => turn_commute (Ne.symm hy) d a b
    refine ⟨hp c,?_⟩
    rw [turn_ladder,changed]
    exact ((hp c).smul_left _ |>.sub_left ((hp _).smul_left _)).add_left
      (((Commute.one_left _).sub_left (((hp true).mul_left (hp false)).smul_left _)).smul_left _)
  refine ⟨U,hu,fun x c => (hv x c).trans (turn_ladder _ _ _ _),?_⟩
  intro x
  rw [hop,hu.act_mul,(turn_unit x h).act_mul,hv,hv]

end Turn

section Orbit

variable {X Y : Type} {a b : ℝ} {m : Table X} {ω : State}

def prependWord (p : Word X) (m : Table X) : Table X := fun w => m (p ++ w)

def spin (a b : ℝ) (m : Table X) : Word X → ℂ
  | [] => m []
  | (x,c)::w =>
    (a : ℂ)^2 * spin a b (prependWord [(x,c)] m) w -
    (b : ℂ)^2 * spin a b (prependWord [(x,!c)] m) w +
    ((a : ℂ)*b) * (spin a b m w - 2 * spin a b (prependWord [(x,true),(x,false)] m) w)

theorem spin_relabel (a b : ℝ) (m : Table Y) (f : X → Y) (w : Word X) :
    spin a b m (relabel f w) = spin a b (fun v => m (relabel f v)) w := by
  induction w generalizing m with
  | nil => rfl
  | cons z w ih =>
    obtain ⟨x,c⟩ := z
    simp only [relabel_cons,spin,ih,prependWord]
    rfl

theorem spin_zero (m : Table X) (w : Word X) : spin 1 0 m w = m w := by
  induction w generalizing m with
  | nil => rfl
  | cons z w ih =>
    obtain ⟨x,c⟩ := z
    simp [spin,ih,prependWord]

variable [Fintype X]

theorem spin_eval_aux (a b : ℝ) (m : Table X) {U : Op X} (hu : IsGate U)
    (hv : ∀ x c, act U (ladder x c) = changed x c a b) (A : Op X) (w : Word X) :
    spin a b (fun v => moment m (A * wordOp v)) w = moment m (A * act U (wordOp w)) := by
  induction w generalizing A with
  | nil => simp [spin,hu.one]
  | cons z w ih =>
    obtain ⟨x,c⟩ := z
    have he (p : Word X) : prependWord p (fun v => moment m (A * wordOp v)) =
        fun v => moment m (A * wordOp p * wordOp v) := by
      funext v
      rw [prependWord,wordOp_append,mul_assoc]
    rw [spin,he,he,he,ih,ih,ih,ih,wordOp_cons x c w,hu.act_mul,hv,changed]
    simp only [wordOp_cons,wordOp_nil,mul_one,hop,two_smul,mul_add,mul_sub,add_mul,sub_mul,
      Matrix.mul_smul,Matrix.smul_mul,one_mul,moment_add,moment_sub,moment_smul,mul_assoc]
    ring

theorem spin_eval (a b : ℝ) (h : Rep m) {U : Op X} (hu : IsGate U)
    (hv : ∀ x c, act U (ladder x c) = changed x c a b) (w : Word X) :
    spin a b m w = moment m (act U (wordOp w)) := by
  simpa only [one_mul,h.word] using spin_eval_aux a b m hu hv 1 w

theorem spin_ensemble (h : m ∈ ensembles X) (he : a^2+b^2=1) :
    spin a b m ∈ ensembles X := by
  obtain ⟨U,hu,hv,_⟩ := turns X he
  have hr : Rep m := ensemble_family h
  have ht : spin a b m = fun w => moment m (act U (wordOp w)) :=
    funext (spin_eval _ _ hr hu hv)
  refine Rep.normal ?_ (by rw [spin]; exact ensemble_empty h)
  rw [ht]
  exact hr.post U

theorem TI.spin (h : TI ω) (he : a^2+b^2=1) : TI (XY.spin a b ω) := by
  constructor
  · intro Y _ f
    simp only [spin_relabel]
    exact spin_ensemble (h.1 Y f) he
  intro x w
  rw [spin_relabel,show (fun v => ω (relabel (x+·) v)) = ω from funext (h.2 x)]

theorem spin_number (h : Local ω) (he : a^2+b^2=1) :
    rho (spin a b ω) = a^2 * rho ω + b^2 * (1 - rho ω) + a*b*(2*(amplitude ω).re) := by
  let f : Unit ↪ Cell := ⟨fun _ => 0, Function.injective_of_subsingleton _⟩
  let u := pull f ω
  have hr : Rep u := h.valid.rep f
  obtain ⟨U,hu,hv,hn⟩ := turns Unit he
  have hmono : moment u 1 = 1 := by
    rw [← show wordOp ([] : Word Unit) = 1 by simp,hr.word]
    exact h.valid.unit
  have hnum : moment u (hop () ()) = ω [(0,true),(0,false)] := by
    rw [← hop_word,hr.word]; rfl
  have hlad (c) : moment u (ladder () c) = ω [(0,c)] := by
    rw [← show wordOp [((),c)] = ladder () c by simp,hr.word]; rfl
  have heq : rho (spin a b ω) = (spin a b u [((),true),((),false)]).re :=
    congrArg Complex.re (spin_relabel a b ω f [((),true),((),false)])
  rw [heq,spin_eval _ _ hr hu hv,hop_word,hn,turn_number]
  simp only [moment_add,moment_sub,moment_smul,hnum,hmono,hlad,creation_amplitude h,
    ← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.add_re,Complex.mul_re,Complex.sub_re,
    Complex.one_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.conj_re]
  unfold amplitude rho
  ring

end Orbit

section NoPlateau

variable {X : Type} {t μ ν : ℝ} {ω : State}

def orbit (m : Table X) (s : ℝ) := spin (Real.cos s) (Real.sin s) m

theorem circle_param (s : ℝ) : Real.cos s ^ 2 + Real.sin s ^ 2 = 1 := by
  rw [add_comm, Real.sin_sq_add_cos_sq]

theorem orbit_zero (m : Table X) : orbit m 0 = m := by
  rw [orbit,Real.sin_zero,Real.cos_zero]
  exact funext (spin_zero m)

theorem orbit_differentiable (m : Table X) (w : Word X) :
    Differentiable ℝ (fun s => orbit m s w) := by
  unfold orbit
  induction w generalizing m with
  | nil => simp only [spin]; fun_prop
  | cons z w ih =>
    obtain ⟨x,c⟩ := z
    simp only [spin]
    fun_prop

theorem orbit_energy (ω : State) (t μ : ℝ) :
    Differentiable ℝ (fun s => densityEnergy t μ (orbit ω s)) := by
  have hv (w) := orbit_differentiable ω w
  unfold densityEnergy rho corr
  fun_prop

theorem orbit_rho (h : Local ω) :
    HasDerivAt (fun s => rho (orbit ω s)) (2*(amplitude ω).re) 0 := by
  have hcos := Real.hasDerivAt_cos 0
  have hsin := Real.hasDerivAt_sin 0
  have hd := (((hcos.mul hcos).mul_const (rho ω)).add
    ((hsin.mul hsin).mul_const (1-rho ω))).add ((hcos.mul hsin).mul_const (2*(amplitude ω).re))
  simp only [orbit,fun s => spin_number h (circle_param s),pow_two]
  simp at hd
  exact hd

theorem Minimizes.stationary_orbit (h : Minimizes t μ ω) :
    HasDerivAt (fun s => densityEnergy t μ (orbit ω s)) 0 0 := by
  have he : IsLocalMin (fun s => densityEnergy t μ (orbit ω s)) 0 := by
    refine Eventually.of_forall fun s => ?_
    simp only [orbit_zero]
    exact h.2 _ (h.1.spin (circle_param s))
  have hd := (orbit_energy ω t μ 0).hasDerivAt
  rw [he.deriv_eq_zero] at hd
  exact hd

theorem shared_zero (h : Minimizes t μ ω) (k : Minimizes t ν ω) (hne : μ ≠ ν) :
    (amplitude ω).re = 0 := by
  have hd := h.stationary_orbit.add ((orbit_rho h.1.1).const_mul (μ-ν))
  have hk := k.stationary_orbit
  simp only [fun s => energy_at t μ ν (orbit ω s)] at hk
  have he := hd.unique hk
  rw [zero_add] at he
  linarith [ (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hne) ]

theorem separate_order (ha : ∀ μ ∈ band t, Agree t μ)
    (ho : ∀ μ ∈ band t, ∀ ω, Minimizes t μ ω → 0 < condensate ω) : Separate t := by
  intro μ hm ν _ hlt
  obtain ⟨ω,h⟩ := ti_exists t μ
  obtain ⟨η,hη,he⟩ := (ha μ hm).real_order h (ho μ hm _ h)
  refine ⟨η,hη.1,fun k => ?_⟩
  have hp := shared_zero hη.1 k hlt.ne
  rw [he,Complex.ofReal_re] at hp
  exact (Real.sqrt_pos.mpr (ho μ hm _ h)).ne' hp

end NoPlateau

section BoxLimit

variable {t μ : ℝ} {ω : State}

theorem continuous_window (F : Finset Cell) : Continuous (fun ω => window ω F) := by
  unfold window corr
  fun_prop

theorem box_eventually (ht : 0 < t) {s : Set State} (hs : IsOpen s)
    (h : ∀ ω, Minimizes t μ ω → ω ∈ s) :
    ∀ᶠ L in atTop, ∀ ψ, Ground t μ L ψ → inBox L ψ ∈ s := by
  by_contra he
  rw [not_eventually] at he
  obtain ⟨L,hL,hf⟩ := exists_seq_forall_of_frequently he
  push Not at hf
  choose ψ hψ hn using hf
  obtain ⟨η,hη,u,_,hu⟩ := bulk_subseq L ψ hL hψ
  obtain ⟨n,hmem⟩ := (hu.eventually (hs.mem_nhds (h _ (bulk_minimizes ht hη)))).exists
  exact hn _ hmem

theorem finite_window_bound (ht : 0 < t) (hμ : μ ∈ band t)
    (hb : ∀ ω, Minimizes t μ ω → minority ω / 5000 < condensate ω)
    (F : Finset Cell) (hF : F.Nonempty) :
    ∀ᶠ L in atTop, ∀ ψ, Ground t μ L ψ →
      0 < minority (inBox L ψ) / 5000 ∧
      minority (inBox L ψ) / 5000 < window (inBox L ψ) F := by
  have hc : Continuous (fun ω => minority ω / 5000) := continuous_minority.div_const _
  refine box_eventually (s := {ω | 0 < minority ω / 5000} ∩
    {ω | minority ω / 5000 < window ω F}) ht
    ((isOpen_lt continuous_const hc).inter (isOpen_lt hc (continuous_window F))) ?_
  intro ω h
  exact ⟨div_pos (interior_density ht hμ h).2.2 (by norm_num),
    (hb ω h).trans_le (condensate_le h.1 hF)⟩

theorem box_neutral (ht : 0 < t) (ha : Agree t μ) (h : Minimizes t μ ω)
    (w : Word Cell) (hw : charge w = 0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L in atTop, ∀ ψ, Ground t μ L ψ → dist (inBox L ψ w) (ω w) < ε := by
  refine box_eventually (s := {η | dist (η w) (ω w) < ε}) ht
    (isOpen_lt ((continuous_apply _).dist continuous_const) continuous_const) ?_
  intro η hη
  change dist (η w) (ω w) < ε
  rwa [ha η ω hη h w hw,dist_self]

end BoxLimit

end XY

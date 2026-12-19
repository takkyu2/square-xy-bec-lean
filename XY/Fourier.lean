module

public import XY.Variation
public import XY.Agreement

/-!
# The cubic infrared inequality in finite volume
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY

section FixedCount

variable {X : Type} [Fintype X] {t μ : ℝ} {L : ℕ} {ψ : Wave (Site L)}

def HasCount (m : ℤ) (v : Wave X) : Prop := ∀ σ, v σ ≠ 0 → countBits σ = m
def sector (m : ℤ) (v : Wave X) : Wave X :=
  fun σ => if countBits σ = m then v σ else 0

theorem sector_count (m : ℤ) (v : Wave X) : HasCount m (sector m v) := by
  intro σ hv
  by_contra h
  exact hv (ite_eq_right h)

theorem HasCount.modulus {m : ℤ} {v : Wave X} (h : HasCount m v) :
    HasCount m (XY.modulus v) :=
  fun σ hs => h σ (fun hz => hs (by simp [XY.modulus,hz]))

theorem HasCount.smul {m : ℤ} {v : Wave X} (h : HasCount m v) (z : ℂ) :
    HasCount m (z • v) :=
  fun σ hs => h σ (fun hz => hs (by simp [hz]))

theorem HasCount.hole {m : ℤ} {v : Wave X} (h : HasCount m v) :
    HasCount (Fintype.card X - m : ℤ) (holeWave v) := by
  intro σ hs
  have he := h (flipC σ) hs
  have hd (x : X) : deltaBit (flipC σ x) = 1 - deltaBit (σ x) := by
    change deltaBit (!(σ x)) = _
    cases σ x <;> simp [deltaBit]
  simp only [countBits,hd,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mul_one] at he
  unfold countBits
  omega

theorem count_perm (σ : Config X) (e : Equiv.Perm X) : countBits (σ ∘ e) = countBits σ :=
  Equiv.sum_comp e (fun x => deltaBit (σ x))

theorem Ground.sector_eigen (hg : Ground t μ L ψ) (m : ℤ) :
    AtEnergy t μ (energy t μ L ψ) L (sector m ψ) := by
  funext σ
  have he := congrFun hg.eigen σ
  rw [hamiltonian_action,Pi.smul_apply] at he
  rw [hamiltonian_action,Pi.smul_apply]
  by_cases hn : countBits σ = m
  · simpa only [swapWeight,sector,count_perm,hn,ite_true] using he
  simp [swapWeight,sector,count_perm,hn]

theorem normalize_wave (v : Wave X) (hv : 0 < mass v) : ∃ z : ℂ, mass (z • v) = 1 := by
  let z : ℂ := ((Real.sqrt (mass v))⁻¹ : ℝ)
  have hz : ‖z‖ ^ 2 = (mass v)⁻¹ := by
    simp [z,Real.sqrt_nonneg,abs_of_nonneg,inv_pow,Real.sq_sqrt hv.le]
  exact ⟨z,by rw [mass_smul,hz,inv_mul_cancel₀ hv.ne']⟩

theorem mass_pos_at {v : Wave X} {σ : Config X} (h : v σ ≠ 0) : 0 < mass v :=
  lt_of_lt_of_le (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h))
    (Finset.single_le_sum (f := fun τ => ‖v τ‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _))

theorem sector_ground (t μ : ℝ) (L : ℕ) :
    ∃ v m, Ground t μ L v ∧ HasCount m v := by
  obtain ⟨ψ,hg⟩ := exists_ground t μ L
  obtain ⟨σ,hσ⟩ : ∃ σ, ψ σ ≠ 0 := by
    by_contra! hz
    have hu := hg.1
    simp [mass,hz] at hu
  let m := countBits σ
  have hv : sector m ψ σ ≠ 0 := by simpa [sector,m] using hσ
  obtain ⟨z,hz⟩ := normalize_wave _ (mass_pos_at hv)
  have he : AtEnergy t μ (energy t μ L ψ) L (z • sector m ψ) := by
    rw [AtEnergy,Matrix.mulVec_smul,show _ *ᵥ sector m ψ = _ from hg.sector_eigen m,smul_comm]
  have hk := (hg.iff_eigen _).mpr he
  rw [hz,mul_one] at hk
  exact ⟨_,m,⟨hz,fun _ h => hk.trans_le (hg.2 _ h)⟩,(sector_count _ _).smul z⟩

theorem UniformWave.pair_self (hi : UniformWave ψ) (x : Site L) :
    pair (pureMoments ψ) x x = rho (inBox L ψ) := by
  simpa [pair,rho,inBox] using congrArg Complex.re (hi.word x [(0,true),(0,false)])

theorem UniformWave.flip_energy (hi : UniformWave ψ) (hu : mass ψ = 1) (t μ : ℝ) :
    energy t μ L (holeWave ψ) =
    energy t μ L ψ + volume L * μ * (2 * rho (inBox L ψ) - 1) := by
  have h := pure_ensemble hu
  rw [← total_pure,← total_pure,← hole_moments]
  simp only [total,holes_number h,holes_pair h (neighbor_ne L _ _),hi.pair_self,
    Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,volume]
  ring

theorem sector_ground_low (ht : 0 < t) (hm : μ ≤ 0) (L : ℕ) :
    ∃ v m, Ground t μ L v ∧ HasCount m v ∧ rho (inBox L v) ≤ 1/2 := by
  obtain ⟨v,m,hg,hn⟩ := sector_ground t μ L
  by_cases hr : rho (inBox L v) ≤ 1/2
  · exact ⟨v,m,hg,hn,hr⟩
  have hu := (hole_mass v).trans hg.1
  have he : energy t μ L (holeWave v) ≤ energy t μ L v := by
    rw [UniformWave.flip_energy (hg.invariant ht) hg.1]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (volume_pos L).le hm) (by linarith))
  refine ⟨holeWave v,_,⟨hu,fun _ h => he.trans (hg.2 _ h)⟩,hn.hole,?_⟩
  have h' : rho (inBox L (holeWave v)) = 1 - rho (inBox L v) := by
    simp only [rho,inBox,← hole_moments,relabel_cons,relabel_nil,project_zero]
    exact holes_number (pure_ensemble hg.1) 0
  linarith

end FixedCount

section Square

variable {t μ : ℝ} {L : ℕ} {ψ : Wave (Site L)}

def exchangeAxes (L : ℕ) : Equiv.Perm (Site L) := Equiv.prodComm _ _

@[simp] theorem exchangeAxes_twice (x : Site L) : exchangeAxes L (exchangeAxes L x) = x := rfl

theorem exchange_step (L : ℕ) (i : Bool) :
    exchangeAxes L (project L (step i)) = project L (step (!i)) := by cases i <;> rfl

theorem exchange_add (x y : Site L) :
    exchangeAxes L (x+y) = exchangeAxes L x + exchangeAxes L y := rfl

theorem exchange_energy (t μ : ℝ) (ψ : Wave (Site L)) :
    energy t μ L (move (exchangeAxes L) ψ) = energy t μ L ψ := by
  let e := exchangeAxes L
  rw [← total_pure,← total_pure]
  unfold total
  rw [← Equiv.sum_comp e
    (fun x => -2*t*(∑ a, pair (pureMoments (move e ψ)) x
      (x + project L (step a))) - μ * pair (pureMoments (move e ψ)) x x)]
  have he (x : Site L) (i : Bool) : pair (pureMoments (move e ψ)) (e x)
      (e x + project L (step i)) = pair (pureMoments ψ) x (x + project L (step (!i))) := by
    have h := move_pair e ψ x (x + project L (step (!i)))
    dsimp only [e] at *
    rwa [exchange_add,exchange_step,Bool.not_not] at h
  simp only [Fintype.sum_bool,he,move_pair,Bool.not_true,Bool.not_false]
  exact Finset.sum_congr rfl fun _ _ => by rw [add_comm (pair _ _ _)]

theorem Ground.involution (hg : Ground t μ L ψ) (ht : 0 < t) (e : Equiv.Perm (Site L))
    (hi : Function.Involutive e) (he : energy t μ L (move e ψ) = energy t μ L ψ) :
    move e ψ = ψ := by
  have hv : AtEnergy t μ (energy t μ L ψ) L (move e ψ) := by
    rw [← hg.iff_eigen,move_mass,hg.1,mul_one,he]
  let v := move e ψ - ψ
  have ha : AtEnergy t μ (energy t μ L ψ) L v := by
    simpa only [one_smul] using hv.combo hg.eigen 1 1
  have hb := hg.modulus_eigen ht ha
  suffices hz : v = 0 from sub_eq_zero.mp hz
  funext σ
  have hs : v (σ ∘ e) = -v σ := by
    have he' : σ ∘ e ∘ e = σ := funext (fun x => congrArg σ (hi x))
    simp only [v,Pi.sub_apply,move,Function.comp_assoc,he',neg_sub]
  have hc := ha.combo hb (XY.modulus v σ) (v σ)
  have hq : e ∈ preserveZero _ := swaps_generate _ (hg.zero_hop ht hc) e
  have hz := hq σ (by simp [mul_comm])
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,XY.modulus,hs,norm_neg,mul_neg,
    sub_eq_zero] at hz
  by_contra hn
  have hw : v σ ≠ 0 := hn
  have hp : (‖v σ‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hw)
  exact mul_ne_zero hp hw (by linear_combination -hz/2)

theorem Ground.axes (hg : Ground t μ L ψ) (ht : 0 < t) : move (exchangeAxes L) ψ = ψ :=
  hg.involution ht _ exchangeAxes_twice (exchange_energy _ _ _)

theorem Ground.axis_eq (hg : Ground t μ L ψ) (ht : 0 < t) (k : Bool) :
    axisPair ψ k = G (inBox L ψ) := by
  cases k
  · rfl
  have he := move_moment (exchangeAxes L) ψ [(0,true),(project L (step false),false)]
  rw [hg.axes ht] at he
  simpa [axisPair,G,corr,inBox,exchange_step,show exchangeAxes L 0 = 0 from rfl]
    using congrArg Complex.re he

theorem Ground.axis_z (hg : Ground t μ L ψ) (ht : 0 < t) (k : Bool) :
    longitudinal (inBox L ψ) (step k) = longitudinal (inBox L ψ) (step false) := by
  cases k
  · rfl
  have he := move_moment (exchangeAxes L) ψ
    [(0,true),(0,false),(project L (step false),true),(project L (step false),false)]
  rw [hg.axes ht] at he
  simp only [relabel_cons,relabel_nil,exchange_step,Bool.not_false,
    show exchangeAxes L 0 = 0 from rfl] at he
  simp only [longitudinal,inBox,relabel_cons,relabel_nil,project_zero,he]

end Square

section Orthogonal

variable {X : Type} [Fintype X] {L : ℕ} {ψ : Wave (Site L)} {m : ℤ}

theorem number_act (v : Wave X) (σ : Config X) :
    (numOp X *ᵥ v) σ = (countBits σ : ℂ) * v σ := by
  rw [numOp,Matrix.sum_mulVec,Finset.sum_apply,countBits,Int.cast_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [number_action]
  cases σ x <;> simp [deltaBit]

theorem HasCount.eigen {v : Wave X} (h : HasCount m v) :
    numOp X *ᵥ v = (m:ℂ) • v := by
  funext σ
  rw [number_act,Pi.smul_apply,smul_eq_mul]
  by_cases hz : v σ = 0
  · rw [hz,mul_zero,mul_zero]
  rw [h σ hz]

theorem HasCount.neutral {v : Wave X} (h : HasCount m v) (w : Word X) (hw : diff w ≠ 0) :
    pureMoments v w = 0 := by
  have hn : (numOp X)ᴴ = numOp X := by simp [numOp,Matrix.conjTranspose_sum,hop_adj]
  have hl : ev v (numOp X * wordOp w) = (m:ℂ) * ev v (wordOp w) := by
    rw [← br_ev,← Matrix.mulVec_mulVec,← hn,← br_adj,h.eigen,smul_br,br_ev,map_intCast]
  have hr : ev v (wordOp w * numOp X) = (m:ℂ) * ev v (wordOp w) := by
    rw [← br_ev,← Matrix.mulVec_mulVec,h.eigen,Matrix.mulVec_smul,br_smul,br_ev]
  have he := congrArg (ev v) (comm_num_word w)
  rw [ev_sub,hl,hr,sub_self,ev_smul] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (by exact_mod_cast hw)

def quanta (v : Wave (Site L)) (c : Bool) (p : Site L) :=
  transform (fun x => ladder x c) p *ᵥ v

def removeP (v : Wave (Site L)) (p : Site L) := bMode p *ᵥ v
def insertP (v : Wave (Site L)) (p : Site L) := (bMode p)ᴴ *ᵥ v

theorem remove_quanta (v : Wave (Site L)) (p : Site L) :
    removeP v p = quanta v false p := rfl

theorem insert_quanta (v : Wave (Site L)) (p : Site L) :
    insertP v p = quanta v true (-p) := by rw [insertP,bMode_adj]; rfl

theorem quanta_sum (v : Wave (Site L)) (c : Bool) (p : Site L) :
    quanta v c p = ∑ x, coeffP p x • (ladder x c *ᵥ v) := by
  simp only [quanta,transform,Matrix.sum_mulVec,Matrix.smul_mulVec]

theorem UniformWave.shift_quanta (hi : UniformWave ψ) (c : Bool) (p u : Site L) :
    translate L u (quanta ψ c p) = conj (tone p u) • quanta ψ c p := by
  have he (x : Site L) (σ : Config (Site L)) :
      (ladder x c *ᵥ ψ) (σ ∘ Equiv.addLeft u) = (ladder (x+u) c *ᵥ ψ) σ := by
    have h := move_word (Equiv.addLeft u) ψ [(x,c)] σ
    rw [show move (Equiv.addLeft u) ψ = ψ from hi u] at h
    simpa [add_comm u x] using h.symm
  rw [quanta_sum]
  change _ = conj (tone p u) • transform (fun x => ladder x c *ᵥ ψ) p
  rw [← transform_shift]
  funext σ
  simp only [translate,move,transform,Finset.sum_apply,Pi.smul_apply,he]

theorem br_translate (u : Site L) (v w : Wave (Site L)) :
    br (translate L u v) (translate L u w) = br v w :=
  Equiv.sum_comp (actConfig (Equiv.addLeft u)) (fun σ => conj (v σ) * w σ)

theorem UniformWave.distinct (hi : UniformWave ψ) (c : Bool) {p q : Site L} (hp : p ≠ q) :
    br (quanta ψ c p) (quanta ψ c q) = 0 := by
  by_contra hn
  apply hp
  apply eq_of_tone
  intro x
  have he := br_translate x (quanta ψ c p) (quanta ψ c q)
  rw [hi.shift_quanta,hi.shift_quanta,smul_br,br_smul,starRingEnd_self_apply,← mul_assoc] at he
  have hf := mul_right_cancel₀ hn (he.trans (one_mul _).symm)
  exact mul_right_cancel₀ (show conj (tone q x) ≠ 0 by
    exact left_ne_zero_of_mul (by rw [tone_conj]; exact one_ne_zero : conj (tone q x)*tone q x ≠ 0))
    (hf.trans ((mul_comm _ _).trans (tone_conj q x)).symm)

theorem HasCount.orthogonal (hn : HasCount m ψ) (p q : Site L) :
    br (removeP ψ p) (insertP ψ q) = 0 := by
  have he (x y : Site L) : br (ladder x false *ᵥ ψ) (ladder y true *ᵥ ψ) = 0 := by
    rw [br_mul,ladder_adj,Bool.not_false]
    simpa [pureMoments] using hn.neutral [(x,true),(y,true)] (by simp [diff])
  simp only [remove_quanta,insert_quanta,quanta_sum,br_sum,sum_br,br_smul,smul_br,he,
    mul_zero,Finset.sum_const_zero]

theorem HasCount.orthogonal' (hn : HasCount m ψ) (p q : Site L) :
    br (insertP ψ p) (removeP ψ q) = 0 := by rw [br_flip,hn.orthogonal,map_zero]

theorem UniformWave.remove_distinct (hi : UniformWave ψ) {p q : Site L} (hp : p ≠ q) :
    br (removeP ψ p) (removeP ψ q) = 0 := hi.distinct false hp

theorem UniformWave.insert_distinct (hi : UniformWave ψ) {p q : Site L} (hp : p ≠ q) :
    br (insertP ψ p) (insertP ψ q) = 0 := by
  rw [insert_quanta,insert_quanta]
  exact hi.distinct true (neg_injective.ne hp)

end Orthogonal

section PairMode

variable {L : ℕ} {ψ : Wave (Site L)}

def atLayer (p : Site L) (b : Bool) := extendOp (layer (Site L) b) (bMode p)
def linkP (p : Site L) := ∑ b : Bool, ((atLayer p b)ᴴ * atLayer p (!b))

theorem layer_transform (p : Site L) (b : Bool) :
    atLayer p b = transform (fun x => ladder (x,b) false) p := by
  have he (x : Site L) : extendOp (layer (Site L) b) (ladder x false) = ladder (x,b) false := by
    simpa using extend_word (layer (Site L) b) [(x,false)]
  simp only [atLayer,bMode,transform,extend_sum,extend_smul,he]

theorem link_hermitian (p : Site L) : (linkP p)ᴴ = linkP p := by
  rw [linkP,Fintype.sum_bool,Matrix.conjTranspose_add,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_conjTranspose,
    Bool.not_true,Bool.not_false,add_comm (_ * _)]

theorem linkP_sum (u : Site L) :
    ∑ p, conj (tone p u) • linkP p = ∑ x, crossover x (x+u) := by
  simp only [linkP,Finset.smul_sum,crossover]
  rw [Finset.sum_comm,Finset.sum_comm (f := fun x b => hop (x,b) (x+u,!b))]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [layer_transform,transform_gram,ladder_adj,Bool.not_false,hop]

theorem complex_current (z : ℂ) (t : ℝ) :
    Complex.I * (t:ℂ) * (conj z - z) = ((2*t*z.im:ℝ):ℂ) := by
  apply Complex.ext <;> simp
  ring

theorem auxiliary_eq (t : ℝ) (L : ℕ) (k : Bool) :
    auxiliary t L k = ∑ p : Site L, ((2*t*sinP p k:ℝ):ℂ) • linkP p := by
  rw [auxiliary,Finset.sum_sub_distrib,← Matrix.conjTranspose_sum,← linkP_sum,
    Matrix.conjTranspose_sum,← Finset.sum_sub_distrib,Finset.smul_sum]
  simp only [Matrix.conjTranspose_smul,Complex.star_def,starRingEnd_self_apply,
    link_hermitian,← sub_smul,smul_smul,complex_current,sinP]

def pairMode (ψ : Wave (Site L)) (p : Site L) := tangent (removeP ψ p) (insertP ψ p)

theorem linkP_action (ψ : Wave (Site L)) (p : Site L) :
    linkP p *ᵥ tensorWave ψ ψ = pairMode ψ p := by
  simp only [linkP,Fintype.sum_bool,Bool.not_true,Bool.not_false,atLayer,← extend_adj,
    Matrix.add_mulVec,← Matrix.mulVec_mulVec,layer_action,ite_true,Bool.false_eq_true,ite_false,
    pairMode,tangent,removeP,insertP,add_comm]

theorem auxiliary_action (ψ : Wave (Site L)) (t : ℝ) (k : Bool) :
    auxiliary t L k *ᵥ tensorWave ψ ψ = ∑ p, ((2*t*sinP p k:ℝ):ℂ) • pairMode ψ p := by
  simp only [auxiliary_eq,Matrix.sum_mulVec,Matrix.smul_mulVec,linkP_action]

def occP (ψ : Wave (Site L)) (p : Site L) := mass (removeP ψ p)
def vacP (ψ : Wave (Site L)) (p : Site L) := mass (insertP ψ p)

def firstMinus (ψ : Wave (Site L)) (A : Op (Site L)) (p : Site L) :=
  (ev (removeP ψ p) A).re
def firstPlus (ψ : Wave (Site L)) (A : Op (Site L)) (p : Site L) :=
  (ev (insertP ψ p) A).re

variable {m : ℤ}

theorem HasCount.pair_norm (hn : HasCount m ψ) (p : Site L) :
    br (pairMode ψ p) (pairMode ψ p) = ((2 * occP ψ p * vacP ψ p : ℝ):ℂ) := by
  simp only [pairMode,tangent,br_add,add_br,br_tensor]
  simp only [br_self,hn.orthogonal,hn.orthogonal',
    zero_mul,zero_add,add_zero,occP,vacP]
  push_cast
  ring

theorem HasCount.pair_form (hn : HasCount m ψ) (A : Op (Site L)) (p : Site L) :
    (br (pairMode ψ p) (lift2 A *ᵥ pairMode ψ p)).re =
    2 * (occP ψ p * firstPlus ψ A p + vacP ψ p * firstMinus ψ A p) := by
  simp only [pairMode,tangent,Matrix.mulVec_add,br_add,add_br,br_lift2,br_self,
    hn.orthogonal,hn.orthogonal',zero_mul,mul_zero,add_zero,zero_add]
  simp [br_ev,occP,vacP,firstPlus,firstMinus]
  ring

theorem HasCount.pair_off (hn : HasCount m ψ) (hi : UniformWave ψ) {p q : Site L}
    (hp : p ≠ q) : br (pairMode ψ p) (pairMode ψ q) = 0 := by
  simp only [pairMode,tangent,br_add,add_br,br_tensor,hn.orthogonal,hn.orthogonal',
    hi.insert_distinct hp,hi.remove_distinct hp,zero_mul,add_zero]

theorem HasCount.pair_off_form (hn : HasCount m ψ) (hi : UniformWave ψ) {p q : Site L}
    (hp : p ≠ q) (A : Op (Site L)) :
    br (pairMode ψ p) (lift2 A *ᵥ pairMode ψ q) = 0 := by
  simp only [pairMode,tangent,Matrix.mulVec_add,br_add,add_br,br_lift2,
    hn.orthogonal,hn.orthogonal',hi.insert_distinct hp,hi.remove_distinct hp,
    zero_mul,mul_zero,add_zero]

end PairMode

section Payoff

variable {L : ℕ} {ψ : Wave (Site L)} {t μ : ℝ} {m : ℤ}

def uP (t μ : ℝ) (ψ : Wave (Site L)) (p : Site L) :=
  firstPlus ψ (shifted t μ (energy t μ L ψ) L) p / t

def vP (t μ : ℝ) (ψ : Wave (Site L)) (p : Site L) :=
  firstMinus ψ (shifted t μ (energy t μ L ψ) L) p / t

def price (t μ : ℝ) (ψ : Wave (Site L)) (p : Site L) :=
  occP ψ p * uP t μ ψ p + vacP ψ p * vP t μ ψ p

def pairTest (ψ : Wave (Site L)) (f : Site L → ℝ) :=
  ∑ p, (f p:ℂ) • pairMode ψ p

theorem Ground.positive_mode (hg : Ground t μ L ψ) (v : Wave (Site L)) :
    0 ≤ (ev v (shifted t μ (energy t μ L ψ) L)).re := by
  rw [ev_shifted]
  exact sub_nonneg.mpr (hg.rayleigh v)

theorem Ground.uP_nonneg (hg : Ground t μ L ψ) (ht : 0 ≤ t) (p) : 0 ≤ uP t μ ψ p :=
  div_nonneg (hg.positive_mode _) ht

theorem Ground.vP_nonneg (hg : Ground t μ L ψ) (ht : 0 ≤ t) (p) : 0 ≤ vP t μ ψ p :=
  div_nonneg (hg.positive_mode _) ht

theorem Ground.price_nonneg (hg : Ground t μ L ψ) (ht : 0 ≤ t) (p) : 0 ≤ price t μ ψ p :=
  add_nonneg (mul_nonneg (mass_nonneg _) (hg.uP_nonneg ht p))
    (mul_nonneg (mass_nonneg _) (hg.vP_nonneg ht p))

theorem HasCount.test_aux (hn : HasCount m ψ) (hi : UniformWave ψ) (t : ℝ) (k : Bool)
    (f : Site L → ℝ) :
    (br (pairTest ψ f) (auxiliary t L k *ᵥ tensorWave ψ ψ)).re =
      ∑ p, 4 * t * f p * sinP p k * occP ψ p * vacP ψ p := by
  rw [pairTest,auxiliary_action,sum_br,Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [br_sum,Finset.sum_eq_single p]
  · rw [smul_br,br_smul,hn.pair_norm,Complex.conj_ofReal,real_mul_re,real_mul_re,
      Complex.ofReal_re]
    ring
  · intro q _ hq
    rw [smul_br,br_smul,hn.pair_off hi hq.symm,mul_zero,mul_zero]
  simp

theorem HasCount.test_energy (hn : HasCount m ψ) (hi : UniformWave ψ) (ht : 0 < t) (μ : ℝ)
    (f : Site L → ℝ) :
    (ev (pairTest ψ f) (lift2 (shifted t μ (energy t μ L ψ) L))).re =
      ∑ p, 2 * t * (f p)^2 * price t μ ψ p := by
  rw [← br_ev,pairTest,sum_br,Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.mulVec_sum,br_sum,Finset.sum_eq_single p]
  · rw [Matrix.mulVec_smul,smul_br,br_smul,Complex.conj_ofReal,real_mul_re,real_mul_re,
      hn.pair_form,price,uP,vP]
    field_simp
  · intro q _ hq
    rw [Matrix.mulVec_smul,smul_br,br_smul,hn.pair_off_form hi hq.symm,mul_zero,mul_zero]
  simp

def payoff (t μ : ℝ) (ψ : Wave (Site L)) (p : Site L) (y : ℝ) :=
  2 * occP ψ p * vacP ψ p * y - price t μ ψ p * y^2

theorem Ground.axis_payoff (hg : Ground t μ L ψ) (ht : 0 < t) (hn : HasCount m ψ)
    (k : Bool) (y : Site L → ℝ) :
    ∑ p, (sinP p k)^2 * payoff t μ ψ p (y p) ≤ volume L * G (inBox L ψ) / 4 := by
  let f := fun p => 2 * sinP p k * y p
  have he := hg.aux_bound ht k (pairTest ψ f)
  rw [hn.test_aux (hg.invariant ht),hn.test_energy (hg.invariant ht) ht,
    hg.axis_eq ht,Finset.mul_sum,← Finset.sum_sub_distrib] at he
  apply le_of_mul_le_mul_left _ (show 0 < 8*t by positivity)
  rw [Finset.mul_sum,show 8*t * (volume L * G (inBox L ψ) /4) =
    2*t*volume L * G (inBox L ψ) by ring]
  exact le_trans (Finset.sum_le_sum fun _ _ => le_of_eq (by unfold f payoff; ring)) he

theorem Ground.payoff_bound (hg : Ground t μ L ψ) (ht : 0 < t) (hn : HasCount m ψ)
    (y : Site L → ℝ) :
    ∑ p, weightP p * payoff t μ ψ p (y p) ≤ volume L * G (inBox L ψ) / 2 := by
  simp only [weightP,add_mul,Finset.sum_add_distrib]
  linarith only [hg.axis_payoff ht hn false y,hg.axis_payoff ht hn true y]

end Payoff

section Bubble

variable {L : ℕ} {ψ : Wave (Site L)} {t μ : ℝ} {m : ℤ}

/-- No contribution is assigned to a vanishing energy denominator. -/
def bubble (t μ : ℝ) (ψ : Wave (Site L)) (p : Site L) :=
  weightP p * (occP ψ p * vacP ψ p)^2 / price t μ ψ p

theorem weightP_nonneg (p : Site L) : 0 ≤ weightP p :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem Ground.bubble_nonneg (hg : Ground t μ L ψ) (ht : 0 ≤ t) (p : Site L) :
    0 ≤ bubble t μ ψ p :=
  div_nonneg (mul_nonneg (weightP_nonneg p) (sq_nonneg _)) (hg.price_nonneg ht p)

theorem Ground.singular (hg : Ground t μ L ψ) (ht : 0 < t) (hn : HasCount m ψ)
    (p : Site L) (hp : price t μ ψ p = 0) :
    weightP p * (occP ψ p * vacP ψ p) = 0 := by
  let b := volume L * G (inBox L ψ) / 2
  have he (z : ℝ) : 2 * (weightP p * (occP ψ p * vacP ψ p)) * z ≤ b := by
    have h := hg.payoff_bound ht hn (fun q => if q=p then z else 0)
    rw [Finset.sum_eq_single p] at h
    · rw [ite_eq_left rfl,payoff,hp] at h
      exact le_trans (le_of_eq (by ring)) h
    · intro q _ hq
      simp [hq,payoff]
    simp
  by_contra hw
  have hz := he ((b+1)/(2*(weightP p * (occP ψ p * vacP ψ p))))
  rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hw)] at hz
  linarith

theorem Ground.bubble_eq (hg : Ground t μ L ψ) (ht : 0 < t) (hn : HasCount m ψ)
    (p : Site L) :
    weightP p * (occP ψ p * vacP ψ p)^2 = bubble t μ ψ p * price t μ ψ p := by
  by_cases hp : price t μ ψ p = 0
  · rw [sq,← mul_assoc,hg.singular ht hn _ hp,hp,mul_zero,zero_mul]
  rw [bubble,div_mul_cancel₀ _ hp]

theorem Ground.bubble_sum (hg : Ground t μ L ψ) (ht : 0 < t) (hn : HasCount m ψ) :
    ∑ p, bubble t μ ψ p ≤ volume L * G (inBox L ψ) / 2 := by
  let y (p) := occP ψ p * vacP ψ p / price t μ ψ p
  refine le_trans (Finset.sum_le_sum fun p _ => le_of_eq ?_) (hg.payoff_bound ht hn y)
  unfold y payoff bubble
  by_cases hp : price t μ ψ p = 0
  · simp [hp]
  field_simp
  ring

theorem Ground.cubic_bound (hg : Ground t μ L ψ) (ht : 0 < t) (hn : HasCount m ψ)
    (p : Site L) (hv : occP ψ p ≤ vacP ψ p) :
    weightP p * (occP ψ p)^2 * vacP ψ p ≤
      bubble t μ ψ p * (uP t μ ψ p + vP t μ ψ p) := by
  have ha : 0 ≤ occP ψ p := mass_nonneg _
  have hb := hg.bubble_nonneg ht.le p
  have hu := hg.uP_nonneg ht.le p
  have hw := hg.vP_nonneg ht.le p
  rcases (ha.trans hv).eq_or_lt with he | he
  · rw [← he,mul_zero]
    exact mul_nonneg hb (add_nonneg hu hw)
  apply le_of_mul_le_mul_right _ he
  have hh := hg.bubble_eq ht hn p
  unfold price at hh
  linarith only [hh,mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hv hu) hb]

end Bubble

section Correlation

variable {t μ : ℝ} {L : ℕ} {ψ : Wave (Site L)}

def cBox (ψ : Wave (Site L)) (u : Site L) := ev ψ (hop 0 u)

theorem cBox_project (ψ : Wave (Site L)) (x : Cell) :
    cBox ψ (project L x) = corr (inBox L ψ) 0 x := by
  simp [cBox,corr,inBox,pureMoments,hop]

theorem UniformWave.hop_ev (hi : UniformWave ψ) (x u : Site L) :
    ev ψ (hop x (x+u)) = cBox ψ u := by
  simpa [cBox,pureMoments,hop] using hi.word x [(0,true),(u,false)]

theorem UniformWave.transform_occ (hi : UniformWave ψ) (u : Site L) :
    ∑ p, conj (tone p u) * (occP ψ p:ℂ) = ↑(volume L) * cBox ψ u := by
  have he := congrArg (ev ψ) (hop_mode u)
  simp only [ev_sum,ev_smul,ev_square,hi.hop_ev,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul] at he
  simpa only [occP,removeP,volume,Complex.ofReal_natCast] using he

theorem UniformWave.occ_sum (hi : UniformWave ψ) :
    ∑ p, occP ψ p = volume L * rho (inBox L ψ) := by
  have he := congrArg Complex.re (hi.transform_occ 0)
  rw [Complex.re_sum,real_mul_re,← project_zero L,cBox_project] at he
  simpa [rho,corr] using he

theorem UniformWave.occ_axis (hi : UniformWave ψ) (k : Bool) :
    ∑ p, cosP p k * occP ψ p = volume L * axisPair ψ k := by
  have he := congrArg Complex.re (hi.transform_occ (project L (step k)))
  rw [Complex.re_sum,real_mul_re,cBox_project] at he
  simpa [cosP,axisPair] using he

theorem Ground.gamma_sum (hg : Ground t μ L ψ) (ht : 0 < t) :
    ∑ p, gamma p * occP ψ p = volume L * G (inBox L ψ) := by
  have hi : UniformWave ψ := hg.invariant ht
  simp only [gamma,div_mul_eq_mul_div,add_mul,← Finset.sum_div,Finset.sum_add_distrib,
    hi.occ_axis,hg.axis_eq ht]
  ring

theorem occ_nonneg (ψ : Wave (Site L)) (p) : 0 ≤ occP ψ p := mass_nonneg _
theorem vac_nonneg (ψ : Wave (Site L)) (p) : 0 ≤ vacP ψ p := mass_nonneg _

theorem UniformWave.ev_hop_back (hi : UniformWave ψ) (x u : Site L) :
    ev ψ (hop x (x-u)) = conj (cBox ψ u) := by
  rw [← hi.hop_ev (x-u) u,sub_add_cancel,← ev_adjoint,hop_adj]

theorem UniformWave.hop_normal (hi : UniformWave ψ) (x : Site L) :
    ev ψ (hop x x) = (rho (inBox L ψ) : ℂ) := by
  have hh : (hop x x).IsHermitian := hop_adj _ _
  have he := hi.pair_self x
  rw [pair_pure] at he
  exact (ev_real hh _).trans (congrArg Complex.ofReal he)

theorem UniformWave.occ_inv (hi : UniformWave ψ) (u : Site L) :
    cBox ψ u = (volume L:ℂ)⁻¹ * ∑ p, conj (tone p u) * (occP ψ p:ℂ) := by
  rw [hi.transform_occ,inv_mul_cancel_left₀ (volume_ne _)]

end Correlation

end XY

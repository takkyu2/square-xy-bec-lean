module

public import XY.Fourier

/-!
# Exact first and second energy moments of the Fourier modes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY

section Motion

variable {L : ℕ} {ψ : Wave (Site L)} {t μ : ℝ} {X : Type} [Fintype X]

theorem ad_mode_create (p x : Site L) :
    adOp (bMode p)ᴴ (ladder x false) = -(conj (coeffP p x) • pauliZ x) := by
  rw [ad_swap,bMode,transform,Matrix.conjTranspose_sum,ad_sum]
  simp only [Matrix.conjTranspose_smul,Complex.star_def,ladder_adj,Bool.not_false,ad_smul,
    ad_ladder,smul_ite,smul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem ad_modes (p : Site L) :
    adOp (bMode p) (bMode p)ᴴ = ∑ x, (volume L:ℂ)⁻¹ • pauliZ x := by
  rw [ad_swap]
  conv_lhs => arg 1; arg 2; rw [bMode,transform]
  simp only [ad_sum,ad_smul,ad_mode_create,smul_neg,smul_smul,← Finset.sum_neg_distrib,neg_neg]
  apply Finset.sum_congr rfl
  intro x _
  rw [mul_comm (coeffP p x),coeffP_self]

theorem UniformWave.z_ev (hi : UniformWave ψ) (hu : mass ψ = 1) (x : Site L) :
    ev ψ (pauliZ x) = ((1-2*rho (inBox L ψ):ℝ):ℂ) := by
  rw [pauliZ,ev_sub,ev_one,hu,ev_smul,hi.hop_normal]
  push_cast
  rfl

theorem UniformWave.vac_eq (hi : UniformWave ψ) (hu : mass ψ = 1) (p : Site L) :
    vacP ψ p = occP ψ p + (1 - 2*rho (inBox L ψ)) := by
  have he := congrArg (ev ψ) (ad_modes p)
  rw [adOp,ev_sub,ev_square] at he
  have ha : ev ψ (bMode p * (bMode p)ᴴ) = (vacP ψ p : ℂ) := by
    simpa [vacP,insertP] using ev_square ψ (bMode p)ᴴ
  rw [ha,ev_sum] at he
  simp only [ev_smul,hi.z_ev hu,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    show (Fintype.card (Site L):ℂ) = (volume L:ℂ) by simp [volume],
    mul_inv_cancel_left₀ (volume_ne L)] at he
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,add_comm (occP ψ p:ℂ)]
  exact sub_eq_iff_eq_add.mp he

theorem ad_hopping [DecidableEq X] (i j x : X) :
    adOp (hop i j) (ladder x false) =
    if i=x then -(pauliZ x * ladder j false) else 0 := by
  rw [hop,product_ad,ad_equal_ladder,mul_zero,add_zero,ad_swap,ad_ladder]
  by_cases he : i=x
  · subst i; simp
  simp [he,Ne.symm he]

def adjacentOp (x : Site L) (c : Bool) := ∑ k : Bool,
  (ladder (x + project L (step k)) c + ladder (x - project L (step k)) c)

theorem adjacent_adj (x : Site L) :
    (adjacentOp x false)ᴴ = adjacentOp x true := by
  simp [adjacentOp,ladder_adj]

theorem ad_bond_sum (x : Site L) (k : Bool) :
    ∑ i, adOp (bond L i k + (bond L i k)ᴴ) (ladder x false) =
      -(pauliZ x * (ladder (x + project L (step k)) false +
        ladder (x - project L (step k)) false)) := by
  simp only [linear_ad,bond,hop_adj,ad_hopping,Finset.sum_add_distrib,
    eq_sub_iff_add_eq.symm,Finset.sum_ite_eq',Finset.mem_univ,ite_true,mul_add,neg_add]

theorem ad_hamiltonian (x : Site L) (t μ : ℝ) :
    adOp (hamiltonian t μ L) (ladder x false) =
    (t:ℂ) • (pauliZ x * adjacentOp x false) + (μ:ℂ) • ladder x false := by
  rw [hamiltonian,sum_ad]
  simp only [sub_ad,smul_ad,sum_ad,Finset.sum_sub_distrib,← Finset.smul_sum,ad_number,
    Bool.false_eq_true,ite_false,neg_one_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [Finset.sum_comm]
  simp only [ad_bond_sum,Finset.sum_neg_distrib,← Finset.mul_sum,neg_smul,smul_neg,
    neg_neg,sub_neg_eq_add,adjacentOp]

end Motion

section LongitudinalBox

variable {t μ : ℝ} {L : ℕ} {ψ : Wave (Site L)}

theorem ev_neg {X : Type} [Fintype X] (v : Wave X) (A : Op X) :
    ev v (-A) = -ev v A := by simpa using ev_smul v (-1) A

theorem z_commute {X : Type} [Fintype X] (x y : X) :
    pauliZ x * pauliZ y = pauliZ y * pauliZ x := by
  have hn : hop x x * hop y y = hop y y * hop x x := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    funext σ
    simp only [← Matrix.mulVec_mulVec,number_action]
    split_ifs <;> rfl
  simp only [pauliZ,sub_mul,mul_one,one_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,hn]
  abel

theorem UniformWave.z_pair (hi : UniformWave ψ) (hu : mass ψ = 1) (x : Site L) (y : Cell) :
    ev ψ (pauliZ x * pauliZ (x+project L y)) = (longitudinal (inBox L ψ) y:ℂ) := by
  have hh : (pauliZ x * pauliZ (x+project L y)).IsHermitian := by
    rw [Matrix.IsHermitian,Matrix.conjTranspose_mul,z_adj,z_adj,z_commute]
  have he : ev ψ (hop x x * hop (x+project L y) (x+project L y)) =
      inBox L ψ [(0,true),(0,false),(y,true),(y,false)] := by
    simpa [pureMoments,inBox,hop,mul_assoc] using
      hi.word x [(0,true),(0,false),(project L y,true),(project L y,false)]
  rw [ev_real hh]
  apply congrArg Complex.ofReal
  simp only [pauliZ,sub_mul,mul_one,one_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    ev_sub,ev_one,hu,ev_smul,hi.hop_normal,he,longitudinal,Complex.add_re,Complex.sub_re,
    Complex.ofReal_re,Complex.ofReal_one,Complex.one_re,two_mul]
  ring

theorem Ground.z_forward (hg : Ground t μ L ψ) (ht : 0 < t) (x : Site L) (k : Bool) :
    ev ψ (pauliZ x * pauliZ (x+project L (step k))) =
      (longitudinal (inBox L ψ) (step false):ℂ) := by
  rw [UniformWave.z_pair (hg.invariant ht) hg.1,hg.axis_z ht]

theorem Ground.z_backward (hg : Ground t μ L ψ) (ht : 0 < t) (x : Site L) (k : Bool) :
    ev ψ (pauliZ x * pauliZ (x-project L (step k))) =
      (longitudinal (inBox L ψ) (step false):ℂ) := by
  rw [z_commute]
  simpa only [sub_add_cancel] using hg.z_forward ht (x-project L (step k)) k

theorem Ground.ladder_avg (hg : Ground t μ L ψ) (ht : 0 < t) (x : Site L) :
    ev ψ (ladder x true * adjacentOp x false) = (4:ℂ) * ↑(G (inBox L ψ)) := by
  have hi : UniformWave ψ := hg.invariant ht
  have he (k : Bool) : cBox ψ (project L (step k)) + conj (cBox ψ (project L (step k))) =
      2*(G (inBox L ψ):ℂ) := by
    rw [Complex.add_conj,cBox_project,Complex.ofReal_mul,Complex.ofReal_ofNat]
    exact congrArg (fun r : ℝ => 2*(r:ℂ)) (hg.axis_eq ht k)
  have hopdef (i j : Site L) : ladder i true * ladder j false = hop i j := rfl
  simp only [adjacentOp,mul_add,hopdef,ev_add,hi.hop_ev,
    hi.ev_hop_back,he,Fintype.sum_bool]
  ring

theorem ad_mode_z (p x : Site L) :
    adOp (bMode p)ᴴ (pauliZ x) = (2 * conj (coeffP p x)) • ladder x true := by
  have he : adOp (1 : Op (Site L)) (bMode p)ᴴ = 0 := by simp [adOp]
  rw [ad_swap,pauliZ,sub_ad,he,smul_ad,zero_sub,neg_neg,bMode,transform,Matrix.conjTranspose_sum]
  simp only [ad_sum,Matrix.conjTranspose_smul,Complex.star_def,ladder_adj,
    Bool.not_false,ad_smul,ad_number,ite_true,one_smul,smul_ite,smul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,smul_smul]

theorem Ground.z_neighbor (hg : Ground t μ L ψ) (ht : 0 < t) (p x : Site L) (k : Bool) :
    ev ψ (pauliZ x * adOp (bMode p)ᴴ (ladder (x+project L (step k)) false +
        ladder (x-project L (step k)) false)) =
    -2 * conj (coeffP p x) * (cosP p k:ℂ) * (longitudinal (inBox L ψ) (step false):ℂ) := by
  rw [ad_linear,ad_mode_create,ad_mode_create,mul_add,mul_neg,mul_neg,Matrix.mul_smul,
    Matrix.mul_smul,ev_add,ev_neg,ev_neg,ev_smul,ev_smul,hg.z_forward ht,hg.z_backward ht,
    coeffP_add,coeffP_sub,map_mul,map_mul,starRingEnd_self_apply,cosP,Complex.re_eq_add_conj]
  ring

end LongitudinalBox

section First

variable {t μ : ℝ} {L : ℕ} {ψ : Wave (Site L)}

theorem Ground.excite (hg : Ground t μ L ψ) (A : Op (Site L)) :
    shifted t μ (energy t μ L ψ) L *ᵥ (A *ᵥ ψ) =
      adOp (hamiltonian t μ L) A *ᵥ ψ := by
  rw [shifted,adOp,Matrix.sub_mulVec,Matrix.sub_mulVec,Matrix.smul_mulVec,
    Matrix.one_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    show hamiltonian t μ L *ᵥ ψ = _ from hg.eigen,Matrix.mulVec_smul]

theorem Ground.first_ev (hg : Ground t μ L ψ) (A : Op (Site L)) :
    ev (A *ᵥ ψ) (shifted t μ (energy t μ L ψ) L) =
      ev ψ (Aᴴ * adOp (hamiltonian t μ L) A) := by
  rw [← br_ev,hg.excite,br_mul]

theorem Ground.first_both (hg : Ground t μ L ψ) (A : Op (Site L)) :
    (ev (Aᴴ *ᵥ ψ) (shifted t μ (energy t μ L ψ) L)).re +
        (ev (A *ᵥ ψ) (shifted t μ (energy t μ L ψ) L)).re =
      (ev ψ (adOp Aᴴ (adOp (hamiltonian t μ L) A))).re := by
  rw [hg.first_ev,hg.first_ev,Matrix.conjTranspose_conjTranspose]
  conv_rhs => rw [adOp,ev_sub,Complex.sub_re]
  have he := congrArg Complex.re (ev_adjoint ψ (adOp (hamiltonian t μ L) A * Aᴴ))
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,ad_adjoint,
    (hamiltonian_hermitian _ _ _).eq,ad_swap Aᴴ,mul_neg,ev_neg,Complex.neg_re,
    Complex.conj_re] at he
  linarith

theorem Ground.z_sum (hg : Ground t μ L ψ) (ht : 0 < t) (p x : Site L) :
    ev ψ (pauliZ x * adOp (bMode p)ᴴ (adjacentOp x false)) =
    -4 * conj (coeffP p x) * (gamma p:ℂ) * (longitudinal (inBox L ψ) (step false):ℂ) := by
  rw [adjacentOp,ad_sum,Finset.mul_sum,ev_sum,Fintype.sum_bool,hg.z_neighbor ht,
    hg.z_neighbor ht,gamma]
  push_cast
  ring

def bandMoment (t μ : ℝ) (ω : State) (g : ℝ) :=
  8 * G ω - (μ/t) * (1 - 2*rho ω) - 4 * longitudinal ω (step false) * g

theorem Ground.local_double (hg : Ground t μ L ψ) (ht : 0 < t) (p x : Site L) :
    ev ψ (adOp (bMode p)ᴴ (adOp (hamiltonian t μ L) (ladder x false))) =
    conj (coeffP p x) * (t:ℂ) * ↑(bandMoment t μ (inBox L ψ) (gamma p)) := by
  have hi : UniformWave ψ := hg.invariant ht
  rw [ad_hamiltonian,ad_linear,ad_smul,ad_product,ad_mode_z,Matrix.smul_mul,ad_smul,
    ad_mode_create,ev_add,ev_smul,ev_smul,ev_add,ev_smul,hg.ladder_avg ht,
    hg.z_sum ht,ev_neg,ev_smul,hi.z_ev hg.1,bandMoment]
  push_cast
  have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  field_simp
  ring

theorem Ground.first_identity (hg : Ground t μ L ψ) (ht : 0 < t) (p : Site L) :
    uP t μ ψ p + vP t μ ψ p = bandMoment t μ (inBox L ψ) (gamma p) := by
  rw [uP,vP,firstPlus,firstMinus,insertP,removeP,← add_div,hg.first_both]
  have he : adOp (hamiltonian t μ L) (bMode p) =
      ∑ x, coeffP p x • adOp (hamiltonian t μ L) (ladder x false) := by
    simp only [bMode,transform,ad_sum,ad_smul]
  rw [he,ad_sum,ev_sum]
  have hf (x : Site L) (z : ℂ) : coeffP p x * (conj (coeffP p x) * (t:ℂ) * z) =
      (volume L:ℂ)⁻¹ * ((t:ℂ) * z) := by
    rw [mul_assoc (conj _),← mul_assoc,mul_comm (coeffP _ _),coeffP_self]
  simp only [ad_smul,ev_smul,hg.local_double ht,hf,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,show (Fintype.card (Site L):ℂ) = (volume L:ℂ) by simp [volume],
    mul_inv_cancel_left₀ (volume_ne L),real_mul_re,Complex.ofReal_re,mul_div_cancel_left₀ _ ht.ne']

end First

section MomentBounds

variable {t μ : ℝ} {L : ℕ} {ψ : Wave (Site L)}

theorem transform_energy (f : Site L → Op (Site L)) (ψ : Wave (Site L)) (A : Op (Site L)) :
    ∑ p, (ev (transform f p *ᵥ ψ) A).re = ∑ x, (ev (f x *ᵥ ψ) A).re := by
  simp only [ev_post,← Complex.re_sum,← ev_sum,transform_pair]

theorem Ground.first_local (hg : Ground t μ L ψ) (ht : 0 < t) (x : Site L) :
    (ev (ladder x false *ᵥ ψ) (shifted t μ (energy t μ L ψ) L)).re =
      4*t*G (inBox L ψ) + μ*rho (inBox L ψ) := by
  rw [hg.first_ev,ad_hamiltonian,ladder_adj,Bool.not_false,mul_add,Matrix.mul_smul,
    Matrix.mul_smul,← mul_assoc,create_z,ev_add,ev_smul,hg.ladder_avg ht,ev_smul,
    show ladder x true * ladder x false = hop x x from rfl,
    UniformWave.hop_normal (hg.invariant ht)]
  simp
  ring

theorem Ground.v_sum (hg : Ground t μ L ψ) (ht : 0 < t) :
    ∑ p, vP t μ ψ p = volume L * (4*G (inBox L ψ) + μ/t*rho (inBox L ψ)) := by
  simp only [vP,firstMinus,removeP,bMode,← Finset.sum_div,transform_energy,
    hg.first_local ht,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,volume]
  field_simp

theorem abs_cosP (p : Site L) (k : Bool) : |cosP p k| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans_eq (norm_tone _ _)

theorem abs_gamma (p : Site L) : |gamma p| ≤ 1 := by
  rw [gamma,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [abs_add_le (cosP p false) (cosP p true),abs_cosP p false,abs_cosP p true]

theorem Ground.abs_z (hg : Ground t μ L ψ) (ht : 0 < t) :
    |longitudinal (inBox L ψ) (step false)| ≤ 1 := by
  let x : Site L := 0
  let y := x+project L (step false)
  have hu (z : Site L) : IsGate (pauliZ z) := by rw [IsGate,z_adj,z_square]
  have he := ev_bound ψ (pauliZ x * pauliZ y)
  rw [act_norm ((hu x).mul (hu y)),hg.1,show y = x + project L (step false) from rfl,
    hg.z_forward ht,Complex.norm_real,Real.norm_eq_abs] at he
  linarith

theorem Ground.rho_box (hg : Ground t μ L ψ) (ht : 0 < t) :
    0 ≤ rho (inBox L ψ) ∧ rho (inBox L ψ) ≤ 1 := by
  have he := ensemble_pair (pure_ensemble hg.1) (neighbor_ne L 0 false)
  rw [UniformWave.pair_self (hg.invariant ht)] at he
  exact ⟨he.1,he.2.1⟩

theorem Ground.G_le_box (hg : Ground t μ L ψ) (ht : 0 < t) :
    G (inBox L ψ) ≤ rho (inBox L ψ) := by
  have he := (ensemble_pair (pure_ensemble hg.1) (neighbor_ne L 0 false)).2.2.1
  have hi : UniformWave ψ := hg.invariant ht
  rw [hi.pair_self,hi.pair_self,pair_pure,hi.hop_ev,cBox_project] at he
  unfold G
  linarith

theorem Ground.first_bound (hg : Ground t μ L ψ) (ht : 0 < t) (hμ : μ ∈ band t) (p : Site L) :
    uP t μ ψ p + vP t μ ψ p ≤ 16 := by
  have hu : |μ/t| ≤ 4 := by
    rw [abs_div,abs_of_pos ht,div_le_iff₀ ht,abs_le]
    exact ⟨by linarith [hμ.1],hμ.2.le⟩
  have hd : |1-2*rho (inBox L ψ)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [(hg.rho_box ht).1,(hg.rho_box ht).2]
  have hh := (abs_le.mp ((abs_mul _ _).trans_le
    (mul_le_of_le_one_right (abs_nonneg (μ/t)) hd |>.trans hu))).1
  have hz := (abs_le.mp ((abs_mul _ _).trans_le
    (mul_le_of_le_one_right (abs_nonneg _) (abs_gamma p) |>.trans (hg.abs_z ht)))).1
  rw [hg.first_identity ht,bandMoment]
  linarith only [hh,hz,hg.G_le_box ht,(hg.rho_box ht).2]

theorem Ground.cube (hg : Ground t μ L ψ) (ht : 0 < t) (hμ : μ ∈ band t)
    {m : ℤ} (hn : HasCount m ψ) (hr : rho (inBox L ψ) ≤ 1/2) (p : Site L) :
    weightP p * (occP ψ p)^3 ≤ 16 * bubble t μ ψ p := by
  have hv : occP ψ p ≤ vacP ψ p := by
    rw [UniformWave.vac_eq (hg.invariant ht) hg.1]; linarith
  rw [pow_succ,← mul_assoc,mul_comm (16:ℝ)]
  exact (mul_le_mul_of_nonneg_left hv (mul_nonneg (weightP_nonneg _) (sq_nonneg _))).trans
    ((hg.cubic_bound ht hn p hv).trans
      (mul_le_mul_of_nonneg_left (hg.first_bound ht hμ p) (hg.bubble_nonneg ht.le p)))

end MomentBounds

section BoxDensity

variable {t μ : ℝ} {L : ℕ} {ψ : Wave (Site L)}

theorem Ground.density_interior (hg : Ground t μ L ψ) (ht : 0 < t) (hμ : μ ∈ band t) :
    0 < rho (inBox L ψ) ∧ rho (inBox L ψ) < 1 ∧ 0 < minority (inBox L ψ) := by
  obtain ⟨h₁,h₂⟩ := trial_lower ht hμ (P:=boxPressure t μ L) (fun _ hs => box_trial _ _ _ hs)
  obtain ⟨hl,hu⟩ := hg.rho_box ht
  have hi : UniformWave ψ := hg.invariant ht
  have h := (ensemble_pair (pure_ensemble hg.1) (neighbor_ne L 0 false)).2.2.2
  rw [hi.pair_self,hi.pair_self,pair_pure,hi.hop_ev,cBox_project] at h
  have he := hg.averaged_energy
  rw [hg.averaged_eq ht,densityEnergy,Fintype.sum_bool] at he
  change -2*t*(axisPair ψ true + axisPair ψ false) - _ = _ at he
  rw [hg.axis_eq ht,hg.axis_eq ht] at he
  have hp : μ*rho (inBox L ψ) < boxPressure t μ L := by
    rcases _root_.le_total μ 0 with hm | hm
    · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hm hl) h₁
    exact lt_of_le_of_lt (mul_le_of_le_one_right hm hu) h₂
  have hG : 0 < G (inBox L ψ) := pos_of_mul_pos_right (a:=4*t) (by linarith only [he,hp])
    (by positivity)
  have hh := hG.trans_le (hg.G_le_box ht)
  have hk : rho (inBox L ψ) < 1 := by
    unfold G at hG
    linarith only [h,hG]
  exact ⟨hh,hk,lt_min hh (sub_pos.mpr hk)⟩

end BoxDensity

section Dispersion

variable {L : ℕ} {X : Type} [Fintype X]

theorem coord_two (L : ℕ) : (1 : Coord L) + 1 ≠ 0 := by
  intro he
  have h : ((2:ℕ) : Coord L) = 0 := by norm_num at he ⊢; exact he
  have hz := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_zero] at hz
  omega

theorem axis_plus_ne (L : ℕ) (i j : Bool) :
    project L (step i) + project L (step j) ≠ 0 := by
  cases i <;> cases j <;> simp [step,project,Prod.ext_iff,coord_one,coord_two]

theorem axis_inj (L : ℕ) (i j : Bool) :
    project L (step i) = project L (step j) ↔ i=j := by
  cases i <;> cases j <;> simp [step,project,Prod.ext_iff,coord_one,Ne.symm (coord_one L)]

theorem tone_real_sum (u : Site L) :
    ∑ p, (tone p u).re = if u=0 then volume L else 0 := by
  simp_rw [fun p => tone_symm p u]
  rw [← Complex.re_sum,sum_tone]
  split <;> simp

theorem cosP_inner (L : ℕ) (i j : Bool) :
    ∑ p : Site L, cosP p i * cosP p j = if i=j then volume L / 2 else 0 := by
  have he (p : Site L) : cosP p i * cosP p j =
      ((tone p (project L (step i) + project L (step j))).re +
        (tone p (project L (step i) - project L (step j))).re) / 2 := by
    rw [cosP,cosP,tone_add,tone_sub]
    simp
  simp only [he,← Finset.sum_div,Finset.sum_add_distrib,tone_real_sum,axis_plus_ne,
    ite_false,sub_eq_zero,axis_inj,zero_add]
  split <;> simp

theorem gamma_square_sum (L : ℕ) :
    ∑ p : Site L, gamma p ^ 2 = volume L / 4 := by
  simp only [gamma,div_pow]
  simp only [sq,add_mul,mul_add,← Finset.sum_div,
    Finset.sum_add_distrib,cosP_inner,Bool.false_eq_true,Bool.true_eq_false,ite_false,ite_true]
  ring

omit [Fintype X] in
theorem transform_plus (f g : Site L → Op X) (p : Site L) :
    transform (fun x => f x + g x) p = transform f p + transform g p := by
  simp only [transform,smul_add,Finset.sum_add_distrib]

omit [Fintype X] in
theorem transform_adj (f : Site L → Op X) (p : Site L) :
    (transform f p)ᴴ = transform (fun x => (f x)ᴴ) (-p) := by
  simp only [transform,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,
    Complex.star_def,coeffP_adjoint]

theorem transform_neighbors (p : Site L) :
    transform (fun x => adjacentOp x false) p = ((4*gamma p:ℝ):ℂ) • bMode p := by
  let f (x : Site L) := ladder x false
  have he (k : Bool) : transform
      (fun x => f (x+project L (step k)) + f (x-project L (step k))) p =
      ((2*cosP p k:ℝ):ℂ) • bMode p := by
    simp only [sub_eq_add_neg,transform_plus,transform_shift,tone_neg,
      starRingEnd_self_apply,← add_smul]
    rw [add_comm (conj _),Complex.add_conj]
    rfl
  simp only [adjacentOp,Fintype.sum_bool]
  rw [transform_plus,he,he,← add_smul,← Complex.ofReal_add]
  congr 2
  unfold gamma
  ring

theorem transform_mass (f : Site L → Op X) (ψ : Wave X) :
    ∑ p, mass (transform f p *ᵥ ψ) = ∑ x, mass (f x *ᵥ ψ) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,← ev_square,← ev_sum]
  simpa only [mul_one] using congrArg (ev ψ) (transform_pair f f 1)

theorem transform_mass_adj (f : Site L → Op X) (ψ : Wave X) :
    ∑ p, mass ((transform f p)ᴴ *ᵥ ψ) = ∑ x, mass ((f x)ᴴ *ᵥ ψ) := by
  simp only [transform_adj]
  exact (Equiv.sum_comp (Equiv.neg (Site L))
    (fun p => mass (transform (fun x => (f x)ᴴ) p *ᵥ ψ))).trans (transform_mass _ _)

end Dispersion

section SecondLocal

variable {L : ℕ} {X : Type} [Fintype X] {t μ : ℝ}

def bothSquares (A : Op X) := Aᴴ * A + A * Aᴴ

theorem ev_both (v : Wave X) (A : Op X) :
    (ev v (bothSquares A)).re = mass (A *ᵥ v) + mass (Aᴴ *ᵥ v) := by
  have he := ev_square v Aᴴ
  rw [Matrix.conjTranspose_conjTranspose] at he
  rw [bothSquares,ev_add,ev_square,he,Complex.add_re,Complex.ofReal_re,Complex.ofReal_re]

theorem both_ladder (x : X) : bothSquares (ladder x false) = 1 := by
  rw [bothSquares,ladder_adj,Bool.not_false,add_comm (_ * _)]
  exact anti_commute x

theorem both_linear (A B : Op X) (s : ℝ) :
    bothSquares (A + (s:ℂ) • B) =
    bothSquares A + ((s^2:ℝ):ℂ) • bothSquares B +
      (s:ℂ) • (Aᴴ * B + Bᴴ * A + (A * Bᴴ + B * Aᴴ)) := by
  simp only [bothSquares,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,
    Complex.star_def,Complex.conj_ofReal,add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,
    smul_add,smul_smul,Complex.ofReal_mul,sq]
  abel

theorem adjacent_commute (x : Site L) (a b : Bool) :
    Commute (ladder x a) (adjacentOp x b) := by
  apply Commute.sum_right
  intro i _
  have hm : x ≠ x - project L (step i) := by
    intro he
    have hz := eq_sub_iff_add_eq.mp he
    exact neighbor_ne L x i hz.symm
  exact Commute.add_right (ladder_commute (neighbor_ne _ _ _) _ _) (ladder_commute hm _ _)

theorem adjacent_z (x : Site L) (b : Bool) :
    Commute (pauliZ x) (adjacentOp x b) := by
  exact (Commute.one_left _).sub_left (((adjacent_commute x true b).mul_left
    (adjacent_commute x false b)).smul_left _)

theorem both_cancel (x : Site L) :
    bothSquares (pauliZ x * adjacentOp x false) = bothSquares (adjacentOp x false) := by
  rw [bothSquares,bothSquares,Matrix.conjTranspose_mul,z_adj,adjacent_adj]
  congr 1
  · rw [mul_assoc,← mul_assoc (pauliZ _),z_square,one_mul]
  · rw [(adjacent_z x false).eq,mul_assoc,← (adjacent_z x true).eq,
      ← mul_assoc (pauliZ _),z_square,one_mul]

theorem both_shift (x : Site L) (s : ℝ) :
    bothSquares (pauliZ x * adjacentOp x false + (s:ℂ) • ladder x false) =
      bothSquares (adjacentOp x false) + ((s^2:ℝ):ℂ) • 1 := by
  have he : pauliZ x * ladder x true = -ladder x true := by
    simpa [Matrix.conjTranspose_mul,z_adj,ladder_adj] using
      congrArg Matrix.conjTranspose (destroy_z x)
  rw [both_linear,both_cancel,both_ladder,Matrix.conjTranspose_mul,z_adj,adjacent_adj,
    ladder_adj,Bool.not_false]
  have hz :
      adjacentOp x true * pauliZ x * ladder x false +
        ladder x true * (pauliZ x * adjacentOp x false) +
      (pauliZ x * adjacentOp x false * ladder x true +
        ladder x false * (adjacentOp x true * pauliZ x)) = 0 := by
    rw [mul_assoc,z_destroy,← mul_assoc (ladder _ true),create_z,
      mul_assoc (pauliZ _),← (adjacent_commute x true false).eq,← mul_assoc (pauliZ _),
      he,neg_mul,← mul_assoc (ladder _ false),(adjacent_commute x false true).eq,
      mul_assoc (adjacentOp _ true),destroy_z,mul_neg]
    abel
  rw [hz,smul_zero,add_zero]

def exciteOp (t μ S : ℝ) (A : Op (Site L)) :=
  (t:ℂ)⁻¹ • adOp (hamiltonian t μ L) A + (S:ℂ) • A

theorem excite_site (ht : 0 < t) (μ S : ℝ) (x : Site L) :
    exciteOp t μ S (ladder x false) =
      pauliZ x * adjacentOp x false + ((μ/t+S:ℝ):ℂ) • ladder x false := by
  have hn : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [exciteOp,ad_hamiltonian,smul_add,inv_smul_smul₀ hn,smul_smul,add_assoc,← add_smul,
    Complex.ofReal_add,Complex.ofReal_div,div_eq_inv_mul]

theorem excite_mode (t μ S : ℝ) (p : Site L) :
    exciteOp t μ S (bMode p) = transform (fun x => exciteOp t μ S (ladder x false)) p := by
  simp only [exciteOp,bMode,transform,ad_sum,ad_smul,Finset.smul_sum,smul_add,
    Finset.sum_add_distrib,smul_comm (coeffP _ _)]

end SecondLocal

section Second

variable {t μ : ℝ} {L : ℕ} {ψ : Wave (Site L)} {X : Type} [Fintype X]

theorem vector_test (u v : Wave X) (y : ℝ) :
    2*y*(br u v).re-y^2*mass u ≤ mass v := by
  have he := ev_line (1 : Op X) v u (-y)
  simp only [Matrix.one_mulVec,ev_one,Complex.ofReal_re,br_re_flip v u] at he
  linarith only [he,mass_nonneg (v+((-y:ℝ):ℂ) • u)]

theorem Ground.test_minus (hg : Ground t μ L ψ) (S : ℝ) (p : Site L) :
    (br (removeP ψ p) (exciteOp t μ S (bMode p) *ᵥ ψ)).re =
      vP t μ ψ p + S * occP ψ p := by
  rw [removeP,exciteOp,Matrix.add_mulVec,br_add,Matrix.smul_mulVec,Matrix.smul_mulVec,
    br_smul,br_smul,br_self,br_mul,← hg.first_ev,Complex.add_re,← Complex.ofReal_inv,
    real_mul_re,real_mul_re,Complex.ofReal_re,vP,firstMinus,occP,removeP,div_eq_inv_mul]

theorem br_neg (u v : Wave X) : br u (-v) = -br u v := by simp [br]

theorem Ground.test_plus (hg : Ground t μ L ψ) (S : ℝ) (p : Site L) :
    (br (insertP ψ p) ((exciteOp t μ S (bMode p))ᴴ *ᵥ ψ)).re =
      -(uP t μ ψ p) + S * vacP ψ p := by
  rw [insertP,exciteOp,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,Matrix.conjTranspose_smul,
    Complex.star_def,map_inv₀,Complex.conj_ofReal,Complex.conj_ofReal,
    ad_adjoint,(hamiltonian_hermitian _ _ _).eq,ad_swap,Matrix.add_mulVec,br_add,
    Matrix.smul_mulVec,Matrix.smul_mulVec,br_smul,br_smul,br_self,Matrix.neg_mulVec,
    br_neg,br_mul,← hg.first_ev,Complex.add_re,← Complex.ofReal_inv,real_mul_re,
    real_mul_re,Complex.ofReal_re,Complex.neg_re,uP,firstPlus,vacP,insertP,div_eq_inv_mul,mul_neg]

def secondP (t μ S : ℝ) (ψ : Wave (Site L)) (p : Site L) :=
  (ev ψ (bothSquares (exciteOp t μ S (bMode p)))).re

theorem Ground.second_test (hg : Ground t μ L ψ) (ht : 0 < t) (p : Site L) (S y : ℝ) :
    2*y*(bandMoment t μ (inBox L ψ) (gamma p) - S*(1-2*rho (inBox L ψ))) -
        y^2*(2*occP ψ p + (1-2*rho (inBox L ψ))) ≤ secondP t μ S ψ p := by
  have ha := vector_test (removeP ψ p) (exciteOp t μ S (bMode p) *ᵥ ψ) y
  have hb := vector_test (insertP ψ p) ((exciteOp t μ S (bMode p))ᴴ *ᵥ ψ) (-y)
  rw [hg.test_minus,← occP] at ha
  rw [hg.test_plus,← vacP,UniformWave.vac_eq (hg.invariant ht) hg.1] at hb
  rw [secondP,ev_both,← hg.first_identity ht]
  linarith only [ha,hb]

theorem transform_both (f : Site L → Op X) (v : Wave X) :
    ∑ p, (ev v (bothSquares (transform f p))).re = ∑ x, (ev v (bothSquares (f x))).re := by
  simp only [ev_both,Finset.sum_add_distrib,transform_mass,transform_mass_adj]

theorem adjacent_both (ψ : Wave (Site L)) (p : Site L) :
    (ev ψ (bothSquares (transform (fun x => adjacentOp x false) p))).re =
      16 * gamma p ^ 2 * (occP ψ p + vacP ψ p) := by
  rw [ev_both,transform_neighbors,Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    Matrix.smul_mulVec,Matrix.smul_mulVec,mass_smul,mass_smul,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,occP,vacP,insertP,removeP]
  ring

theorem Ground.second_sum (hg : Ground t μ L ψ) (ht : 0 < t) (S : ℝ) :
    ∑ p, secondP t μ S ψ p = 32 * ∑ p, gamma p ^ 2 * occP ψ p +
      volume L * (4*(1-2*rho (inBox L ψ)) + (μ/t+S)^2) := by
  simp only [secondP,excite_mode,transform_both,excite_site ht,both_shift,ev_add,ev_smul,
    ev_one,hg.1,Complex.add_re,real_mul_re,Complex.ofReal_re,mul_one,
    Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [← transform_both (fun x : Site L => adjacentOp x false)]
  have he (p : Site L) : 16*gamma p^2*(occP ψ p + vacP ψ p) =
      32 * (gamma p^2*occP ψ p) + 16 * gamma p^2 * (1-2*rho (inBox L ψ)) := by
    rw [UniformWave.vac_eq (hg.invariant ht) hg.1]; ring
  simp only [adjacent_both,he,Finset.sum_add_distrib,← Finset.sum_mul,
    ← Finset.mul_sum,gamma_square_sum,volume]
  ring

end Second

end XY

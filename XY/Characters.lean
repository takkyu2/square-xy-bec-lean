module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import XY.Fold

/-!
# Finite Fourier transform and commutators
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY

section Bracket

variable {X ι : Type} [Fintype X]

def br (v w : Wave X) : ℂ := ∑ σ, conj (v σ) * w σ

theorem br_self (v : Wave X) : br v v = ↑(mass v) := by
  simp [br,mass,Complex.conj_mul']

theorem br_flip (v w : Wave X) : br v w = conj (br w v) := by
  simp [br,map_sum,mul_comm]

theorem br_re_flip (v w : Wave X) : (br v w).re = (br w v).re := by
  rw [br_flip,Complex.conj_re]

@[simp] theorem br_zero (v : Wave X) : br v 0 = 0 := by simp [br]
@[simp] theorem zero_br (v : Wave X) : br 0 v = 0 := by simp [br]

theorem br_add (u v w : Wave X) : br u (v + w) = br u v + br u w := by
  simp [br,mul_add,Finset.sum_add_distrib]

theorem br_sub (u v w : Wave X) : br u (v - w) = br u v - br u w := by
  simp [br,mul_sub,Finset.sum_sub_distrib]

theorem add_br (u v w : Wave X) : br (u + v) w = br u w + br v w := by
  simp [br,add_mul,Finset.sum_add_distrib]

theorem sub_br (u v w : Wave X) : br (u - v) w = br u w - br v w := by
  simp [br,sub_mul,Finset.sum_sub_distrib]

theorem br_smul (u : Wave X) (z : ℂ) (v : Wave X) : br u (z • v) = z * br u v := by
  simp [br,Finset.mul_sum,mul_left_comm]

theorem smul_br (z : ℂ) (u v : Wave X) : br (z • u) v = conj z * br u v := by
  simp [br,Finset.mul_sum,mul_assoc]

theorem br_sum (u : Wave X) (s : Finset ι) (v : ι → Wave X) :
    br u (∑ i ∈ s, v i) = ∑ i ∈ s, br u (v i) := by
  simp only [br,Finset.sum_apply,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem sum_br (s : Finset ι) (v : ι → Wave X) (u : Wave X) :
    br (∑ i ∈ s, v i) u = ∑ i ∈ s, br (v i) u := by
  simp only [br,Finset.sum_apply,map_sum,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem br_adj (A : Op X) (u v : Wave X) : br (A *ᵥ u) v = br u (Aᴴ *ᵥ v) := by
  simp only [br,Matrix.mulVec,dotProduct,map_sum,map_mul,Matrix.conjTranspose_apply,
    Complex.star_def,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm,mul_comm]

theorem br_ev (v : Wave X) (A : Op X) : br v (A *ᵥ v) = ev v A := rfl

theorem br_mul (v : Wave X) (A B : Op X) :
    br (A *ᵥ v) (B *ᵥ v) = ev v (Aᴴ*B) := by rw [br_adj,Matrix.mulVec_mulVec,br_ev]

theorem br_symm {A : Op X} (ha : A.IsHermitian) (u v : Wave X) :
    (br u (A *ᵥ v)).re = (br v (A *ᵥ u)).re := by
  rw [br_re_flip,br_adj,ha.eq]

theorem br_tensor (u v w z : Wave X) :
    br (tensorWave u v) (tensorWave w z) = br u w * br v z := by
  rw [br,← twins.symm.sum_comp,Fintype.sum_prod_type]
  simp only [tensorWave,Equiv.apply_symm_apply,map_mul,br,Finset.mul_sum,Finset.sum_mul]
  simp only [mul_left_comm,mul_assoc,mul_comm]
  rw [Finset.sum_comm]

theorem mass_tensor (v w : Wave X) :
    mass (tensorWave v w) = mass v * mass w := by
  apply Complex.ofReal_injective
  rw [← br_self,br_tensor,br_self,br_self,Complex.ofReal_mul]

theorem real_mul_re (s : ℝ) (z : ℂ) : ((s:ℂ)*z).re = s*z.re := by simp

theorem ev_line (A : Op X) (u v : Wave X) (s : ℝ) :
    (ev (u + (s:ℂ) • v) A).re =
    (ev u A).re + s * ((br u (A *ᵥ v)).re + (br v (A *ᵥ u)).re) +
      s^2 * (ev v A).re := by
  rw [← br_ev,Matrix.mulVec_add,Matrix.mulVec_smul]
  simp only [add_br,br_add,smul_br,br_smul,Complex.conj_ofReal,br_ev,Complex.add_re,
    real_mul_re]
  ring

end Bracket

section Character

open Real

variable {L : ℕ}

def tone (p x : Site L) : ℂ := ZMod.stdAddChar (p.1*x.1+p.2*x.2)

theorem tone_symm (p x : Site L) : tone p x = tone x p := by
  simp only [tone,mul_comm]

@[simp] theorem tone_zero (p : Site L) : tone p 0 = 1 := by
  simp [tone,AddChar.map_zero_eq_one]

@[simp] theorem zero_tone (x : Site L) : tone 0 x = 1 := by rw [tone_symm,tone_zero]

theorem tone_add (p x y : Site L) : tone p (x+y) = tone p x * tone p y := by
  rw [tone,tone,tone,← AddChar.map_add_eq_mul]
  congr 1
  simp only [Prod.fst_add,Prod.snd_add,mul_add]
  abel

theorem add_tone (p q x : Site L) : tone (p+q) x = tone p x * tone q x := by
  rw [tone_symm,tone_add,tone_symm x,tone_symm x]

@[simp] theorem norm_tone (p x : Site L) : ‖tone p x‖ = 1 := by
  rw [tone,ZMod.stdAddChar_apply,Circle.norm_coe]

theorem tone_conj (p x : Site L) : conj (tone p x) * tone p x = 1 := by
  rw [Complex.conj_mul',norm_tone]
  norm_num

theorem tone_neg (p x : Site L) : tone p (-x) = conj (tone p x) := by
  apply mul_right_cancel₀ (norm_ne_zero_iff.mp (by simp : ‖tone p x‖ ≠ 0))
  rw [← tone_add,neg_add_cancel,tone_zero,tone_conj]

theorem neg_tone (p x : Site L) : tone (-p) x = conj (tone p x) := by
  rw [tone_symm,tone_neg,tone_symm x]

theorem tone_sub (p x y : Site L) : tone p (x-y) = tone p x * conj (tone p y) := by
  rw [sub_eq_add_neg,tone_add,tone_neg]

theorem sub_tone (p q x : Site L) : tone (p-q) x = tone p x * conj (tone q x) := by
  rw [sub_eq_add_neg,add_tone,neg_tone]

def component (p : Site L) (k : Bool) : Coord L := if k then p.2 else p.1

theorem tone_axis (p : Site L) (k : Bool) :
    tone p (project L (step k)) = ZMod.stdAddChar (component p k) := by
  cases k <;> simp [tone,project,step,component]

theorem eq_of_tone {p q : Site L} (h : ∀ x, tone p x = tone q x) : p = q := by
  have he (k) := h (project L (step k))
  simp only [tone_axis,ZMod.injective_stdAddChar.eq_iff] at he
  exact Prod.ext (he false) (he true)

theorem sum_tone (p : Site L) : ∑ x, tone p x = if p=0 then (volume L:ℂ) else 0 := by
  split
  · rename_i hp
    simp [hp,volume]
  · rename_i hp
    by_contra hn
    apply hp
    apply eq_of_tone
    intro y
    apply mul_right_cancel₀ hn
    rw [zero_tone,one_mul,Finset.mul_sum]
    simp only [← tone_add]
    exact Equiv.sum_comp (Equiv.addLeft y) (tone p)

theorem sum_conj_tone (p q : Site L) :
    ∑ x, conj (tone p x) * tone q x = if p=q then (volume L:ℂ) else 0 := by
  have he := sum_tone (q-p)
  simp only [sub_tone,sub_eq_zero] at he
  simpa only [mul_comm,eq_comm] using he

theorem sum_kernel (x y : Site L) :
    ∑ p, conj (tone p x) * tone p y = if x=y then (volume L:ℂ) else 0 := by
  simp_rw [fun p => tone_symm p x,fun p => tone_symm p y]
  exact sum_conj_tone x y

def angle (z : Coord L) := 2 * π * (z.val : ℝ) / (L+3:ℝ)
def sinP (p : Site L) (k : Bool) := (tone p (project L (step k))).im
def cosP (p : Site L) (k : Bool) := (tone p (project L (step k))).re
def gamma (p : Site L) := (cosP p false + cosP p true)/2
def weightP (p : Site L) := sinP p false ^ 2 + sinP p true ^ 2

theorem tone_angle (p : Site L) (k) :
    tone p (project L (step k)) = Complex.exp (↑(angle (component p k)) * Complex.I) := by
  rw [tone_axis,ZMod.stdAddChar_apply,ZMod.toCircle_apply,angle]
  push_cast
  congr 1
  ring

theorem sinP_eq (p : Site L) (k) : sinP p k = Real.sin (angle (component p k)) := by
  rw [sinP,tone_angle,Complex.exp_ofReal_mul_I_im]

theorem cosP_eq (p : Site L) (k) : cosP p k = Real.cos (angle (component p k)) := by
  rw [cosP,tone_angle,Complex.exp_ofReal_mul_I_re]

end Character

section Transform

variable {L : ℕ} {X : Type} [Fintype X] {M : Type} [AddCommMonoid M] [Module ℂ M]

def coeffP (p x : Site L) : ℂ := ((Real.sqrt (volume L) : ℂ))⁻¹ * tone p x

def transform (f : Site L → M) (p : Site L) := ∑ x, coeffP p x • f x

theorem volume_ne (L : ℕ) : (volume L:ℂ) ≠ 0 := by exact_mod_cast (volume_pos L).ne'

theorem coeffP_mul (p x y : Site L) :
    conj (coeffP p x) * coeffP p y =
      (volume L:ℂ)⁻¹ * (conj (tone p x) * tone p y) := by
  have he : (((Real.sqrt (volume L) : ℂ))⁻¹)^2 = (volume L:ℂ)⁻¹ := by
    rw [inv_pow,← Complex.ofReal_pow,Real.sq_sqrt (volume_pos L).le]
  simp only [coeffP,map_mul,map_inv₀,Complex.conj_ofReal,← he]
  ring

theorem coeffP_self (p x : Site L) :
    conj (coeffP p x) * coeffP p x = (volume L:ℂ)⁻¹ := by rw [coeffP_mul,tone_conj,mul_one]

theorem coeffP_add (p x y : Site L) : coeffP p (x+y) = coeffP p x * tone p y := by
  rw [coeffP,coeffP,tone_add,mul_assoc]

theorem coeffP_sub (p x y : Site L) :
    coeffP p (x-y) = coeffP p x * conj (tone p y) := by
  rw [coeffP,coeffP,tone_sub,mul_assoc]

theorem coeffP_adjoint (p x : Site L) : conj (coeffP p x) = coeffP (-p) x := by
  simp only [coeffP,map_mul,map_inv₀,Complex.conj_ofReal,neg_tone]

theorem sum_coeffP (x y : Site L) :
    ∑ p, conj (coeffP p x) * coeffP p y = if x=y then 1 else 0 := by
  simp only [coeffP_mul,← Finset.mul_sum,sum_kernel]
  split <;> simp [volume_ne L]

theorem transform_inv (f : Site L → M) (x : Site L) :
    ∑ p, conj (coeffP p x) • transform f p = f x := by
  simp only [transform,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp [← Finset.sum_smul,sum_coeffP,ite_smul]

theorem transform_shift (f : Site L → M) (p u : Site L) :
    transform (fun x => f (x+u)) p = conj (tone p u) • transform f p := by
  rw [transform,transform,Finset.smul_sum,← Equiv.sum_comp (Equiv.addRight u)
    (fun x => conj (tone p u) • coeffP p x • f x)]
  apply Finset.sum_congr rfl
  intro x _
  rw [Equiv.coe_addRight,coeffP_add,smul_smul,mul_left_comm,tone_conj,mul_one]

theorem transform_gram (f g : Site L → Op X) (u : Site L) :
    ∑ p, conj (tone p u) • ((transform f p)ᴴ * transform g p) =
    ∑ x, (f x)ᴴ * g (x+u) := by
  have he (p : Site L) :
      conj (tone p u) • ((transform f p)ᴴ * transform g p) =
      ∑ x, (f x)ᴴ * (conj (coeffP p (x+u)) • transform g p) := by
    rw [show transform f p = ∑ x, coeffP p x • f x from rfl, Matrix.conjTranspose_sum,
      Finset.sum_mul,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [Matrix.conjTranspose_smul,Complex.star_def,Matrix.smul_mul,smul_smul,Matrix.mul_smul,
      coeffP_add,map_mul,mul_comm]
  simp only [he]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,transform_inv]

theorem transform_pair (f g : Site L → Op X) (A : Op X) :
    ∑ p, (transform f p)ᴴ * A * transform g p = ∑ x, (f x)ᴴ * A * g x := by
  have hh := transform_gram f (fun x => A*g x) 0
  have he (p) : transform (fun x => A*g x) p = A * transform g p := by
    simp only [transform,Finset.mul_sum,Matrix.mul_smul]
  simpa only [tone_zero,map_one,one_smul,add_zero,he,mul_assoc] using hh

def bMode (p : Site L) := transform (fun x => ladder x false) p

theorem bMode_adj (p : Site L) :
    (bMode p)ᴴ = transform (fun x => ladder x true) (-p) := by
  simp only [bMode,transform,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,
    Complex.star_def,coeffP_adjoint,ladder_adj,Bool.not_false]

theorem hop_mode (u : Site L) :
    ∑ p : Site L, conj (tone p u) • ((bMode p)ᴴ * bMode p) = ∑ x, hop x (x+u) := by
  simpa only [ladder_adj,Bool.not_false,hop,bMode] using
    transform_gram (fun x => ladder x false) (fun x => ladder x false) u

end Transform

section Ad

variable {X ι : Type} [Fintype X]

def adOp (A B : Op X) := A*B - B*A

theorem ad_swap (A B : Op X) : adOp A B = -adOp B A := (neg_sub _ _).symm
theorem ad_linear (A B C : Op X) : adOp A (B+C) = adOp A B + adOp A C := by
  simp only [adOp,add_mul,mul_add]
  abel
theorem linear_ad (A B C : Op X) : adOp (A+B) C = adOp A C + adOp B C := by
  simp only [adOp,add_mul,mul_add]
  abel
theorem ad_sub (A B C : Op X) : adOp A (B-C) = adOp A B - adOp A C := by
  simp only [adOp,sub_mul,mul_sub]
  abel
theorem sub_ad (A B C : Op X) : adOp (A-B) C = adOp A C - adOp B C := by
  simp only [adOp,sub_mul,mul_sub]
  abel
theorem ad_smul (A : Op X) (z : ℂ) (B : Op X) : adOp A (z • B) = z • adOp A B := by
  simp [adOp,smul_sub]
theorem smul_ad (z : ℂ) (A B : Op X) : adOp (z • A) B = z • adOp A B := by
  simp [adOp,smul_sub]
theorem ad_sum (A : Op X) (S : Finset ι) (B : ι → Op X) :
    adOp A (∑ i ∈ S, B i) = ∑ i ∈ S, adOp A (B i) := by
  simp only [adOp,Finset.mul_sum,Finset.sum_mul,Finset.sum_sub_distrib]
theorem sum_ad (S : Finset ι) (B : ι → Op X) (A : Op X) :
    adOp (∑ i ∈ S, B i) A = ∑ i ∈ S, adOp (B i) A := by
  simp only [adOp,Finset.mul_sum,Finset.sum_mul,Finset.sum_sub_distrib]
theorem ad_product (A B C : Op X) : adOp A (B*C) = adOp A B * C + B * adOp A C := by
  unfold adOp; noncomm_ring
theorem product_ad (A B C : Op X) : adOp (A*B) C = adOp A C * B + A * adOp B C := by
  unfold adOp; noncomm_ring
theorem ad_adjoint (A B : Op X) : (adOp A B)ᴴ = adOp Bᴴ Aᴴ := by
  simp only [adOp,Matrix.conjTranspose_sub,Matrix.conjTranspose_mul]

def pauliZ (x : X) : Op X := 1 - ((2:ℂ) • hop x x)

theorem z_adj (x : X) : (pauliZ x)ᴴ = pauliZ x := by
  simp [pauliZ,Matrix.conjTranspose_smul,hop_adj]

theorem z_square (x : X) : pauliZ x * pauliZ x = 1 := by
  have hn : hop x x * hop x x = hop x x := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    funext σ
    rw [← Matrix.mulVec_mulVec,number_action,number_action]
    split <;> simp
  simp only [pauliZ,two_smul,sub_mul,mul_one,one_mul,add_mul,mul_sub,mul_add,hn]
  abel

theorem create_z (x : X) : ladder x true * pauliZ x = ladder x true := by
  rw [pauliZ,mul_sub,mul_one,Matrix.mul_smul,hop,← mul_assoc,ladder_nilpotent,zero_mul,
    smul_zero,sub_zero]

theorem z_destroy (x : X) : pauliZ x * ladder x false = ladder x false := by
  have hh := congrArg Matrix.conjTranspose (create_z x)
  simpa [Matrix.conjTranspose_mul,z_adj,ladder_adj] using hh

theorem destroy_z (x : X) : ladder x false * pauliZ x = -ladder x false := by
  have h := site_charge x false
  simp only [Bool.false_eq_true,ite_false,neg_one_smul] at h
  rw [pauliZ,two_smul,mul_sub,mul_one,mul_add,
    show ladder x false * hop x x = ladder x false by
      rw [show hop x x * ladder x false = 0 by
        rw [hop,mul_assoc,ladder_nilpotent,mul_zero],zero_sub,neg_inj] at h
      exact h]
  abel

theorem ad_equal_ladder (x y : X) (c : Bool) : adOp (ladder x c) (ladder y c) = 0 := by
  by_cases h : x = y
  · rw [h,adOp,sub_self]
  rw [adOp,ladder_commute h,sub_self]

theorem ad_ladder [DecidableEq X] (x y : X) :
    adOp (ladder x false) (ladder y true) = if x=y then pauliZ x else 0 := by
  unfold adOp
  split
  · rename_i h
    subst y
    rw [eq_sub_of_add_eq (anti_commute x),pauliZ,two_smul,hop]
    abel
  rename_i h
  rw [ladder_commute h,sub_self]

theorem ad_number [DecidableEq X] (x y : X) (c : Bool) :
    adOp (hop x x) (ladder y c) =
    if x=y then (if c then (1:ℂ) else -1) • ladder x c else 0 := by
  split
  · rename_i h
    rw [← h]; exact site_charge _ _
  rename_i h
  rw [adOp,hop,mul_assoc,ladder_commute h false c,← mul_assoc,
    ladder_commute h true c,mul_assoc,sub_self]

end Ad

end XY

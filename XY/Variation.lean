module

public import XY.Characters
public import XY.Exchange

/-!
# Two independent Peierls phases and the current inequality
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY

section Deformation

open scoped ComplexOrder

variable {X ι : Type} [Fintype X] {A B C D E F : Op X}

/-- A quadratic perturbation small enough to stay inside the unit disk. -/
def bend (s : ℝ) := (1 + |s|) / 2 * s ^ 2

def Deforms (A B C : Op X) : Prop :=
  ∀ᶠ s : ℝ in 𝓝 0, ∀ v, (ev (modulus v) A).re ≤
    (ev v A).re - s * (ev v B).re + bend s * (ev v C).re

theorem Deforms.add (h : Deforms A B C) (k : Deforms D E F) :
    Deforms (A+D) (B+E) (C+F) := by
  filter_upwards [h,k] with s hs ks v
  simp only [ev_add,Complex.add_re]
  linarith only [hs v,ks v]

theorem Deforms.adj (h : Deforms A B C) : Deforms Aᴴ Bᴴ Cᴴ := by
  filter_upwards [h] with s hs v
  simp only [ev_adjoint,Complex.conj_re]
  exact hs v

theorem Deforms.scale (h : Deforms A B C) {t : ℝ} (ht : 0 ≤ t) :
    Deforms ((t:ℂ) • A) ((t:ℂ) • B) ((t:ℂ) • C) := by
  filter_upwards [h] with s hs v
  simp only [ev_smul,real_mul_re]
  linarith only [mul_le_mul_of_nonneg_left (hs v) ht]

theorem deform_sum (a b c : ι → Op X) (S : Finset ι)
    (h : ∀ i ∈ S, Deforms (a i) (b i) (c i)) :
    Deforms (∑ i ∈ S, a i) (∑ i ∈ S, b i) (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Eventually.of_forall fun s v => by simp [ev]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem deform_static (h : ∀ v, (ev (modulus v) A).re ≤ (ev v A).re) :
    Deforms A 0 0 :=
  Eventually.of_forall fun s v => by simpa [ev] using h v

theorem deform_constant (t : ℝ) : Deforms ((t:ℂ) • (1 : Op X)) 0 0 := by
  apply deform_static
  intro v
  rw [ev_smul,ev_smul,ev_one,ev_one,mass_modulus]

def EntryPos (A : Op X) := ∀ i j, 0 ≤ A i j

omit [Fintype X] in
theorem EntryPos.add (h : EntryPos A) (k : EntryPos B) : EntryPos (A + B) :=
  fun i j => add_nonneg (h i j) (k i j)

theorem EntryPos.mul (h : EntryPos A) (k : EntryPos B) : EntryPos (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun z _ => mul_nonneg (h i z) (k z j)

omit [Fintype X] in
theorem EntryPos.adj (h : EntryPos A) : EntryPos Aᴴ := by
  intro i j
  rw [Matrix.conjTranspose_apply,Complex.star_def,Complex.eq_coe_norm_of_nonneg (h j i)]
  simp

theorem EntryPos.dominate (h : EntryPos A) (v : Wave X) :
    ‖ev v A‖ ≤ (ev (modulus v) A).re := by
  simp only [ev,Matrix.mulVec,dotProduct,Finset.mul_sum,Complex.re_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  rw [Complex.eq_coe_norm_of_nonneg (h i j)]
  simp [modulus]

theorem bend_bound (q : ℝ) :
    ∀ᶠ s : ℝ in 𝓝 0, ‖(1:ℂ) + (s:ℂ) * (Complex.I * q) - ↑(bend s) * ↑(q^2)‖ ≤ 1 := by
  have ha : Continuous (fun s : ℝ => |s| * q^2) := by fun_prop
  have hb : Continuous (fun s : ℝ => |s|) := continuous_abs
  filter_upwards [ha.continuousAt.eventually (gt_mem_nhds (show |(0:ℝ)| * q^2 < 1 by simp)),
    hb.continuousAt.eventually (gt_mem_nhds (show |(0:ℝ)| < 1 by simp))] with s h h'
  change |s| * q^2 < 1 at h
  change |s| < 1 at h'
  have hp : 0 ≤ bend s := by unfold bend; positivity
  have hu : bend s ≤ s^2 := by
    rw [bend]
    nlinarith only [mul_le_mul_of_nonneg_right h'.le (sq_nonneg s)]
  have hv : bend s * q^2 ≤ |s| := calc
    _ ≤ s^2 * q^2 := by gcongr
    _ = |s| * (|s| * q^2) := by rw [← mul_assoc,← sq,sq_abs]
    _ ≤ |s| := mul_le_of_le_one_right (abs_nonneg _) h.le
  have hw := mul_le_mul_of_nonneg_right
    (hv.trans_eq rfl) (show 0 ≤ s^2 * q^2 by positivity)
  have hq := mul_le_mul_of_nonneg_right hu (show 0 ≤ bend s * q^2 * q^2 by positivity)
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one,Complex.sq_norm]
  simp [Complex.normSq_apply,-Complex.ofReal_pow]
  unfold bend at hw hq ⊢
  linarith only [hw,hq]

theorem EntryPos.deform (h : EntryPos A) (q : ℝ) :
    Deforms (-A) ((Complex.I * (q:ℂ)) • A) (((q^2:ℝ):ℂ) • A) := by
  filter_upwards [bend_bound q] with s hs v
  have hb : _ ≤ (ev (modulus v) A).re := (Complex.re_le_norm ((1 + (s:ℂ) * (Complex.I * q) - ↑(bend s) * ↑(q^2)) *
      ev v A)).trans (by
          rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans (h.dominate v))
  have hn (v : Wave X) : ev v (-A) = -ev v A := by
    simpa using ev_smul v (-1) A
  rw [hn,hn,ev_smul,ev_smul,Complex.neg_re,Complex.neg_re]
  rw [sub_mul,add_mul,one_mul,mul_assoc (s:ℂ),mul_assoc (bend s:ℂ),Complex.sub_re,Complex.add_re,
    real_mul_re,real_mul_re] at hb
  linarith

end Deformation

section Hessian

variable {X : Type} [Fintype X] {A B C U : Op X} {ψ : Wave X}

/-- Trial states for either sign of the perturbation are allowed. -/
def Perturbation (A B C : Op X) : Prop :=
  ∀ᶠ s : ℝ in 𝓝 0, ∀ v, 0 ≤ (ev v A).re - s * (ev v B).re + bend s * (ev v C).re

theorem deformation_pos (hu : IsGate U) (h : Deforms (act U A) (act U B) (act U C))
    (ha : ∀ v, 0 ≤ (ev v A).re) : Perturbation A B C := by
  have hv (M : Op X) (v : Wave X) : ev v (act U M) = ev (U *ᵥ v) M := (ev_post _ _ _).symm
  filter_upwards [h] with s hs v
  have he := hs (Uᴴ *ᵥ v)
  simp only [hv,Matrix.mulVec_mulVec,hu.rev,Matrix.one_mulVec] at he
  exact (ha _).trans he

theorem Perturbation.hessian (h : Perturbation A B C) (hψ : (ev ψ A).re = 0)
    (hb : B.IsHermitian) (v : Wave X) :
    2*(br v (B *ᵥ ψ)).re - (ev v A).re ≤ (ev ψ C).re/2 := by
  let f (s : ℝ) := (ev v A).re - 2*(br v (B *ᵥ ψ)).re +
    (1+|s|)/2 * ((ev ψ C).re + s^2 * (ev v C).re)
  have hc : Continuous f := by unfold f; fun_prop
  have hf : 0 ≤ f 0 := by
    have hf : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := hc.continuousAt.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hf ?_
    have ht : Tendsto (fun s : ℝ => -s) (𝓝[>] 0) (𝓝 0) := by
      simpa using (show Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).neg
    filter_upwards [h.filter_mono nhdsWithin_le_nhds,ht.eventually h,self_mem_nhdsWithin]
      with s hs hn hp
    change 0 < s at hp
    have he := add_nonneg (hs (ψ + (s:ℂ) • v)) (hn (ψ + ((-s:ℝ):ℂ) • v))
    simp only [ev_line,hψ,br_symm hb ψ v,bend,abs_neg] at he
    apply nonneg_of_mul_nonneg_left _ (show 0 < 2*s^2 by positivity)
    unfold f
    linarith only [he]
  simp [f] at hf
  linarith

end Hessian

section Lift

variable {X ι : Type} [Fintype X]

def lift2 (A : Op X) := ∑ b, extendOp (layer X b) A

theorem lift2_sum (S : Finset ι) (A : ι → Op X) :
    lift2 (∑ i ∈ S, A i) = ∑ i ∈ S, lift2 (A i) := by
  simp only [lift2,extend_sum]
  rw [Finset.sum_comm]

theorem lift2_add (A B : Op X) : lift2 (A+B) = lift2 A + lift2 B := by
  simp only [lift2,extend_add,Finset.sum_add_distrib]

theorem lift2_sub (A B : Op X) : lift2 (A-B) = lift2 A - lift2 B := by
  simp only [lift2,extend_sub,Finset.sum_sub_distrib]

theorem lift2_smul (z : ℂ) (A : Op X) : lift2 (z • A) = z • lift2 A := by
  simp only [lift2,extend_smul,Finset.smul_sum]

theorem lift2_adj (A : Op X) : lift2 Aᴴ = (lift2 A)ᴴ := by
  simp only [lift2,extend_adj,Matrix.conjTranspose_sum]

theorem lift2_hop (x y : X) : lift2 (hop x y) = duplex x y := by
  simp only [lift2,duplex,← hop_word,extend_word,relabel_cons,relabel_nil,layer_apply]

theorem lift2_one : lift2 (1 : Op X) = 1 + 1 := by simp only [lift2,Fintype.sum_bool,extend_one]

theorem lift2_ladder (x : X) (c : Bool) :
    lift2 (ladder x c) = ladder (x,true) c + ladder (x,false) c := by
  have he (b : Bool) : extendOp (layer X b) (ladder x c) = ladder (x,b) c := by
    simpa using extend_word (layer X b) [(x,c)]
  rw [lift2,Fintype.sum_bool,he,he]

theorem ev_lift2_nonneg {A : Op X} (h : ∀ v, 0 ≤ (ev v A).re) (v) :
    0 ≤ (ev v (lift2 A)).re := by
  simp only [lift2,ev_sum,Complex.re_sum,extend_ev]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => h _

theorem layer_action (b : Bool) (u v : Wave X) (A : Op X) :
    extendOp (layer X b) A *ᵥ tensorWave u v =
      if b then tensorWave u (A *ᵥ v) else tensorWave (A *ᵥ u) v := by
  rw [matrix_expansion A]
  funext σ
  cases b <;> simp only [extend_sum,extend_smul,extend_word,Matrix.sum_mulVec,
    Matrix.smul_mulVec,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,tensor_action,
    selectW_layer,Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false,wordOp_nil,
    Matrix.one_mulVec,tensorWave,Finset.mul_sum,mul_left_comm,mul_comm]

theorem lift2_action (A : Op X) (u v : Wave X) :
    lift2 A *ᵥ tensorWave u v =
      tensorWave (A *ᵥ u) v + tensorWave u (A *ᵥ v) := by
  simp only [lift2,Fintype.sum_bool,Matrix.add_mulVec,layer_action,ite_true,Bool.false_eq_true,
    ite_false,add_comm]

theorem br_lift2 (A : Op X) (u v w z : Wave X) :
    br (tensorWave u v) (lift2 A *ᵥ tensorWave w z) =
    br u (A *ᵥ w) * br v z + br u w * br v (A *ᵥ z) := by
  rw [lift2_action,br_add,br_tensor,br_tensor]

theorem ev_lift2 (A : Op X) (u : Wave X) (hu : mass u = 1) :
    ev (tensorWave u u) (lift2 A) = 2 * ev u A := by
  rw [← br_ev,br_lift2,br_ev,br_self,hu,Complex.ofReal_one,one_mul,mul_one,two_mul]

theorem cross_action (x y : X) (u v : Wave X) :
    hop (x,false) (y,true) *ᵥ tensorWave u v =
    tensorWave (ladder x true *ᵥ u) (ladder y false *ᵥ v) := by
  funext σ
  rw [← hop_word,tensor_action]
  simp [selectW,tensorWave]

theorem other_action (x y : X) (u v : Wave X) :
    hop (x,true) (y,false) *ᵥ tensorWave u v =
    tensorWave (ladder y false *ᵥ u) (ladder x true *ᵥ v) := by
  funext σ
  rw [← hop_word,tensor_action]
  simp [selectW,tensorWave]

end Lift

section Twist

open Tile
open scoped ComplexOrder

variable {X : Type} [Fintype X]

def crossover (x y : X) := ∑ b : Bool, hop (x,b) (y,!b)

def twist (x y : X) (a d : ℝ) :=
  (a:ℂ) • duplex x y + (d:ℂ) • crossover x y

theorem cross_inner (A B C D : Op X) :
    (∑ b : Bool, (rt • (A + modeSign b • B))ᴴ * (rt • (C + modeSign (!b) • D))) =
    Aᴴ*C - Bᴴ*D := by
  rw [Fintype.sum_bool]
  simp only [modeSign,ite_true,Bool.false_eq_true,ite_false,Bool.not_true,Bool.not_false,
    Matrix.conjTranspose_smul,Matrix.conjTranspose_add,Complex.star_def,rt_conj,
    Complex.conj_I,map_neg,neg_neg,Matrix.smul_mul,Matrix.mul_smul,add_mul,mul_add]
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
  ring_nf
  norm_num [rt_sq,Complex.I_sq]
  ring

theorem fold_cross (x y : X) :
    foldOp (crossover x y) = (pipeAt x c)ᴴ * pipeAt y c - (pipeAt x s)ᴴ * pipeAt y s := by
  have he (b) : foldOp (hop (x,b) (y,!b)) =
      (rt • (pipeAt x c + modeSign b • pipeAt x s))ᴴ *
      (rt • (pipeAt y c + modeSign (!b) • pipeAt y s)) := by
    rw [hop,fold_mul,← show (ladder (x,b) false)ᴴ = ladder (x,b) true from ladder_adj _ _,
      show foldOp (ladder (x,b) false)ᴴ = (foldOp (ladder (x,b) false))ᴴ from act_adj _ _,
      fold_destroy,fold_destroy]
  rw [crossover,show foldOp (∑ b, hop (x,b) (y,!b)) = ∑ b, foldOp (hop (x,b) (y,!b)) from
    act_sum _ _ _]
  simp only [he]
  exact cross_inner _ _ _ _

theorem fold_add (A B : Op (X × Bool)) :
    foldOp (A+B) = foldOp A + foldOp B := act_add _ _ _
theorem fold_sub (A B : Op (X × Bool)) :
    foldOp (A-B) = foldOp A - foldOp B := act_sub _ _ _
theorem fold_smul (z : ℂ) (A : Op (X × Bool)) :
    foldOp (z • A) = z • foldOp A := act_smul _ _ _
theorem fold_adj (A : Op (X × Bool)) : foldOp Aᴴ = (foldOp A)ᴴ := act_adj _ _
theorem fold_sum {ι : Type} (S : Finset ι) (A : ι → Op (X × Bool)) :
    foldOp (∑ i ∈ S, A i) = ∑ i ∈ S, foldOp (A i) := act_sum _ _ _
theorem fold_one : foldOp (1 : Op (X × Bool)) = 1 := (mixers_unit _).one

theorem fold_twist (x y : X) (a d : ℝ) :
    foldOp (twist x y a d) = ((a+d:ℝ):ℂ) • ((pipeAt x c)ᴴ * pipeAt y c) +
      ((a-d:ℝ):ℂ) • ((pipeAt x s)ᴴ * pipeAt y s) := by
  rw [twist,fold_add,fold_smul,fold_smul,fold_duplex,fold_cross,conduct]
  simp only [Complex.ofReal_add,Complex.ofReal_sub,smul_add,smul_sub,add_smul,sub_smul]
  abel

theorem entry_pipe (x : X) (a : Tile) : EntryPos (pipeAt x a) := by
  have he : EntryPos (pipe a) := by
    intro σ τ
    obtain ⟨i,rfl⟩ := base.surjective σ
    obtain ⟨j,rfl⟩ := base.surjective τ
    simp only [pipe,Matrix.add_apply,ket_entry]
    apply add_nonneg <;> split <;> first | exact le_rfl | exact zero_le_one
  intro σ τ
  rw [pipeAt,onSite,extendOp,Matrix.of_apply]
  split
  · exact he _ _
  exact le_rfl

theorem twist_deform (x y : X) (a d : ℝ) : Deforms (-(conduct x y))
    (Complex.I • foldOp (twist x y a d))
    (foldOp (twist x y (a^2+d^2) (2*a*d))) := by
  have hp (b : Tile) := (entry_pipe x b).adj.mul (entry_pipe y b)
  have h := ((hp c).deform (a+d)).add ((hp s).deform (a-d))
  rw [conduct,neg_add,fold_twist,fold_twist,smul_add,smul_smul,smul_smul,
    show a^2+d^2+2*a*d=(a+d)^2 by ring,show a^2+d^2-2*a*d=(a-d)^2 by ring]
  exact h

theorem bond_deform (x y : X) (a d : ℝ) :
    Deforms (-(conduct x y + (conduct x y)ᴴ))
      (foldOp (Complex.I • (twist x y a d - (twist x y a d)ᴴ)))
      (foldOp (twist x y (a^2+d^2) (2*a*d) + (twist x y (a^2+d^2) (2*a*d))ᴴ)) := by
  have h := twist_deform x y a d
  have h' := h.add h.adj
  simp only [Matrix.conjTranspose_neg,Matrix.conjTranspose_smul,Complex.star_def,
    Complex.conj_I,neg_smul,← sub_eq_add_neg] at h'
  simp only [fold_smul,fold_sub,fold_adj,fold_add,smul_sub,neg_add]
  exact h'

end Twist

section Field

open Tile
open scoped ComplexOrder

variable {X ι : Type} [Fintype X] {A B C D : Op X}
  {t μ h E : ℝ} {L : ℕ} {ψ : Wave (Site L)}

def transverse (X : Type) [Fintype X] : Op X :=
  ∑ x, (ladder x false + (ladder x false)ᴴ)

def fieldOp (t μ h : ℝ) (L : ℕ) :=
  hamiltonian t μ L - (h:ℂ) • transverse (Site L)

def gapOp (t μ h E : ℝ) (L : ℕ) :=
  fieldOp t μ h L - (E:ℂ) • (1 : Op (Site L))

structure FieldGround (t μ h E : ℝ) (L : ℕ) (ψ : Wave (Site L)) : Prop where
  unit : mass ψ = 1
  zero : gapOp t μ h E L *ᵥ ψ = 0
  lower : ∀ v, 0 ≤ (ev v (gapOp t μ h E L)).re

theorem field_hermitian (t μ h : ℝ) (L : ℕ) : (fieldOp t μ h L).IsHermitian := by
  apply (hamiltonian_hermitian _ _ _).sub
  simp only [Matrix.IsHermitian,transverse,Matrix.conjTranspose_smul,Complex.star_def,
    Complex.conj_ofReal,Matrix.conjTranspose_sum,Matrix.conjTranspose_add,
    Matrix.conjTranspose_conjTranspose,add_comm]

theorem gap_hermitian (t μ h E : ℝ) (L : ℕ) : (gapOp t μ h E L).IsHermitian := by
  apply (field_hermitian _ _ _ _).sub
  simp [Matrix.IsHermitian,Matrix.conjTranspose_smul]

@[simp] theorem gap_zero_field (t μ E : ℝ) (L : ℕ) :
    gapOp t μ 0 E L = shifted t μ E L := by simp [gapOp,fieldOp,shifted]

theorem Ground.toField (hg : Ground t μ L ψ) : FieldGround t μ 0 (energy t μ L ψ) L ψ := by
  constructor
  · exact hg.1
  · rw [gap_zero_field,← quadratic_kernel hg.positive,ev_shifted,hg.1,mul_one,sub_self]
  · intro v
    rw [gap_zero_field,ev_shifted]
    exact sub_nonneg.mpr (hg.rayleigh v)

theorem FieldGround.ev_zero (hg : FieldGround t μ h E L ψ) :
    ev ψ (gapOp t μ h E L) = 0 := by
  rw [← br_ev, hg.zero,br_zero]

theorem Deforms.plus_static (ha : Deforms A B C) (hd : Deforms D 0 0) :
    Deforms (A+D) B C := by simpa using ha.add hd

theorem deform_sum_static (S : Finset ι) (a : ι → Op X) (ha : ∀ i, Deforms (a i) 0 0) :
    Deforms (∑ i ∈ S, a i) 0 0 := by
  simpa using deform_sum a (fun _ => 0) (fun _ => 0) S (fun i _ => ha i)

theorem EntryPos.static (hp : EntryPos A) : Deforms (-A) 0 0 := by simpa using hp.deform 0

omit [Fintype X] in
theorem EntryPos.smul {z : ℂ} (hp : EntryPos A) (hz : 0 ≤ z) : EntryPos (z • A) :=
  fun i j => mul_nonneg hz (hp i j)

theorem entry_lowering (x : X) : EntryPos (foldOp (lift2 (ladder x false))) := by
  have he : foldOp (lift2 (ladder x false)) = rt • pipeAt x c + rt • pipeAt x c := by
    rw [lift2_ladder,fold_add,fold_destroy,fold_destroy]
    simp only [modeSign,Bool.false_eq_true,ite_false,ite_true,neg_smul,smul_add,smul_neg]
    abel
  rw [he]
  have hr : 0 ≤ rt := by
    rw [rt,← show ((2:ℝ):ℂ) = 2 by norm_num,← Complex.ofReal_div]
    exact_mod_cast show 0 ≤ Real.sqrt 2 / 2 by positivity
  exact ((entry_pipe x c).smul hr).add ((entry_pipe x c).smul hr)

theorem deform_field (X : Type) [Fintype X] (hh : 0 ≤ h) :
    Deforms (-foldOp (lift2 ((h:ℂ) • transverse X))) 0 0 := by
  rw [lift2_smul,fold_smul,transverse,lift2_sum,fold_sum,Finset.smul_sum,← Finset.sum_neg_distrib]
  apply deform_sum_static
  intro i
  rw [lift2_add,lift2_adj,fold_add,fold_adj]
  exact ((EntryPos.add (entry_lowering i) (entry_lowering i).adj).smul
    (by exact_mod_cast hh : 0 ≤ (h : ℂ))).static

theorem deform_density (x : X) (μ : ℝ) :
    Deforms (-foldOp (lift2 ((μ:ℂ) • hop x x))) 0 0 := by
  rw [lift2_smul,lift2_hop,fold_smul,fold_duplex,number_diagonal,← neg_smul]
  apply deform_static
  intro v
  have hl : law (pureMoments (modulus v)) = law (pureMoments v) := by
    funext σ
    simp [law,panel_pure,modulus,Complex.conj_mul',← Complex.ofReal_pow]
    ring
  rw [ev_smul,ev_smul,← moment_pure,← moment_pure,
    diag_moment (rep_pure _),diag_moment (rep_pure _),hl]

end Field

section Drive

variable {t μ h E : ℝ} {L : ℕ} {ψ : Wave (Site L)}

def stir (x : Site L) (k : Bool) (a d : ℝ) :=
  let T := twist x (x + project L (step k)) a d
  Complex.I • (T - Tᴴ)

def curvature (x : Site L) (k : Bool) (a d : ℝ) :=
  let T := twist x (x + project L (step k)) (a^2+d^2) (2*a*d)
  T + Tᴴ

def drive (t : ℝ) (L : ℕ) (k : Bool) (a d : ℝ) :=
  ∑ x : Site L, (t:ℂ) • stir x k a d

def diamagnetic (t : ℝ) (L : ℕ) (k : Bool) (a d : ℝ) :=
  ∑ x : Site L, (t:ℂ) • curvature x k a d

theorem stir_hermitian (x : Site L) (k : Bool) (a d : ℝ) :
    (stir x k a d).IsHermitian := by
  dsimp only [Matrix.IsHermitian,stir]
  rw [Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_I,Matrix.conjTranspose_sub,
    Matrix.conjTranspose_conjTranspose,neg_smul,← smul_neg,neg_sub]

theorem drive_hermitian (t : ℝ) (L : ℕ) (k : Bool) (a d : ℝ) :
    (drive t L k a d).IsHermitian := by
  have he (x : Site L) := (stir_hermitian x k a d).eq
  simp only [Matrix.IsHermitian,drive,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,
    Complex.star_def,Complex.conj_ofReal,he]

theorem deform_stir (x : Site L) (k : Bool) (a d : ℝ) :
    Deforms (-(foldOp (lift2 (bond L x k + (bond L x k)ᴴ))))
      (foldOp (stir x k a d)) (foldOp (curvature x k a d)) := by
  rw [bond,lift2_add,lift2_adj,lift2_hop,fold_add,fold_adj,fold_duplex]
  exact bond_deform _ _ _ _

theorem deform_still (x : Site L) (k : Bool) :
    Deforms (-(foldOp (lift2 (bond L x k + (bond L x k)ᴴ)))) 0 0 := by
  have hz : foldOp (0 : Op (Site L × Bool)) = 0 := by simp [foldOp,act]
  simpa [stir,curvature,twist,hz] using deform_stir x k 0 0

theorem deform_both (x : Site L) (k : Bool) (a d : ℝ) (ht : 0 ≤ t) :
    Deforms (foldOp (lift2 ((-(t:ℂ)) • (∑ i, (bond L x i + (bond L x i)ᴴ)))))
      (foldOp ((t:ℂ) • stir x k a d)) (foldOp ((t:ℂ) • curvature x k a d)) := by
  rw [lift2_smul,fold_smul,fold_smul,fold_smul,neg_smul,← smul_neg,Fintype.sum_bool,
    lift2_add,fold_add,neg_add]
  apply Deforms.scale _ ht
  cases k
  · rw [add_comm (-foldOp _)]
    exact (deform_stir x false a d).plus_static (deform_still x true)
  exact (deform_stir x true a d).plus_static (deform_still x false)

theorem deform_total (ht : 0 ≤ t) (μ : ℝ) (L : ℕ) (k : Bool) (a d : ℝ) :
    Deforms (foldOp (lift2 (hamiltonian t μ L))) (foldOp (drive t L k a d))
      (foldOp (diamagnetic t L k a d)) := by
  rw [hamiltonian,lift2_sum,fold_sum,drive,diamagnetic,fold_sum,fold_sum]
  apply deform_sum
  intro x _
  rw [lift2_sub,fold_sub,sub_eq_add_neg]
  exact (deform_both x k a d ht).plus_static (deform_density x μ)

theorem deform_gap (ht : 0 ≤ t) (hh : 0 ≤ h) (μ E : ℝ) (L : ℕ) (k : Bool) (a d : ℝ) :
    Deforms (foldOp (lift2 (gapOp t μ h E L))) (foldOp (drive t L k a d))
      (foldOp (diamagnetic t L k a d)) := by
  rw [gapOp,fieldOp,lift2_sub,lift2_sub,fold_sub,fold_sub,sub_eq_add_neg,sub_eq_add_neg]
  apply ((deform_total ht μ L k a d).plus_static (deform_field (Site L) hh)).plus_static
  rw [lift2_smul,lift2_one,fold_smul,fold_add,fold_one,smul_add,neg_add,
    ← neg_smul,← Complex.ofReal_neg]
  exact (deform_constant (-E)).plus_static (deform_constant (-E))

theorem FieldGround.response (hg : FieldGround t μ h E L ψ) (ht : 0 ≤ t) (hh : 0 ≤ h)
    (k : Bool) (a d : ℝ) (v : Wave (Site L × Bool)) :
    2 * (br v (drive t L k a d *ᵥ tensorWave ψ ψ)).re -
        (ev v (lift2 (gapOp t μ h E L))).re ≤
      (ev (tensorWave ψ ψ) (diamagnetic t L k a d)).re / 2 := by
  have hp := deformation_pos (mixers_unit _) (deform_gap ht hh μ E L k a d)
    (ev_lift2_nonneg hg.lower)
  exact hp.hessian (by rw [ev_lift2 _ _ hg.unit,hg.ev_zero,mul_zero,Complex.zero_re])
    (drive_hermitian _ _ _ _ _) v

end Drive

section Contact

variable {t μ h E : ℝ} {L : ℕ} {ψ : Wave (Site L)}

def UniformWave {L : ℕ} (ψ : Wave (Site L)) : Prop := ∀ x, translate L x ψ = ψ

def axisPair (ψ : Wave (Site L)) (k : Bool) := (corr (inBox L ψ) 0 (step k)).re

theorem UniformWave.word (hi : UniformWave ψ) (x : Site L) (w) :
    pureMoments ψ (relabel (x + ·) w) = pureMoments ψ w := by
  have he := move_moment (Equiv.addLeft x) ψ w
  rw [show move (Equiv.addLeft x) ψ = ψ from hi x] at he
  exact he

theorem UniformWave.destroy (hi : UniformWave ψ) (x : Site L) :
    ev ψ (ladder x false) = amplitude (inBox L ψ) := by
  simpa [amplitude,inBox,pureMoments] using hi.word x [(0,false)]

theorem UniformWave.create (hi : UniformWave ψ) (x : Site L) :
    ev ψ (ladder x true) = conj (amplitude (inBox L ψ)) := by
  rw [← show (ladder x false)ᴴ = ladder x true from ladder_adj _ _,ev_adjoint,hi.destroy]

theorem UniformWave.bond_ev (hi : UniformWave ψ) (x : Site L) (k : Bool) :
    ev ψ (bond L x k) = corr (inBox L ψ) 0 (step k) := by
  simpa [corr,inBox,pureMoments,bond,hop] using
    hi.word x [(0,true),(project L (step k),false)]

theorem UniformWave.total_bond (hi : UniformWave ψ) (k : Bool) :
    (ev ψ (∑ x, bond L x k)).re = volume L * axisPair ψ k := by
  rw [ev_sum,Complex.re_sum]
  simp only [hi.bond_ev,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,volume,axisPair]

theorem crossover_adj {X : Type} [Fintype X] (x y : X) :
    (crossover x y)ᴴ = crossover y x := by
  simp only [crossover,Fintype.sum_bool,Bool.not_true,Bool.not_false,Matrix.conjTranspose_add,
    hop_adj,add_comm]

theorem crossover_act {X : Type} [Fintype X] (x y : X) (u v : Wave X) :
    crossover x y *ᵥ tensorWave u v =
      tensorWave (ladder x true *ᵥ u) (ladder y false *ᵥ v) +
      tensorWave (ladder y false *ᵥ u) (ladder x true *ᵥ v) := by
  simp only [crossover,Fintype.sum_bool,Bool.not_true,Bool.not_false,Matrix.add_mulVec,
    cross_action,other_action,add_comm]

theorem UniformWave.cross_ev (hi : UniformWave ψ) (x y : Site L) :
    ev (tensorWave ψ ψ) (crossover x y) = ((2 * ‖amplitude (inBox L ψ)‖^2 : ℝ):ℂ) := by
  rw [← br_ev,crossover_act,br_add,br_tensor,br_tensor,br_ev,br_ev,hi.destroy,hi.create,
    mul_comm (amplitude _),← two_mul,Complex.conj_mul']
  push_cast
  rfl

theorem UniformWave.curve_ev (hi : UniformWave ψ) (hu : mass ψ = 1)
    (x : Site L) (k : Bool) (a d : ℝ) :
    (ev (tensorWave ψ ψ) (curvature x k a d)).re =
    4*((a^2+d^2)*axisPair ψ k + 2*a*d*‖amplitude (inBox L ψ)‖^2) := by
  dsimp only [curvature,twist]
  rw [ev_add,ev_adjoint,Complex.add_re,Complex.conj_re,ev_add,ev_smul,ev_smul,
    ← lift2_hop,ev_lift2 _ _ hu,hi.cross_ev]
  have he := hi.bond_ev x k
  unfold bond at he
  simp only [Complex.add_re,real_mul_re,Complex.ofReal_re,two_mul,he,axisPair]
  ring

theorem UniformWave.diamagnetic_ev (hi : UniformWave ψ) (hu : mass ψ = 1)
    (t : ℝ) (k : Bool) (a d : ℝ) :
    (ev (tensorWave ψ ψ) (diamagnetic t L k a d)).re =
    4*t*volume L*((a^2+d^2)*axisPair ψ k + 2*a*d*‖amplitude (inBox L ψ)‖^2) := by
  simp only [diamagnetic,ev_sum,Complex.re_sum,ev_smul,real_mul_re,hi.curve_ev hu,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,volume]
  ring

end Contact

section Response

variable {t μ h E : ℝ} {L : ℕ} {ψ : Wave (Site L)}

def auxiliary (t : ℝ) (L : ℕ) (k : Bool) :=
  (Complex.I * (t:ℂ)) • (∑ x : Site L, (crossover x (x+project L (step k)) -
    (crossover x (x+project L (step k)))ᴴ))

theorem current_hermitian (t : ℝ) (L : ℕ) (k : Bool) : (current t L k).IsHermitian := by
  rw [Matrix.IsHermitian,current,Matrix.conjTranspose_smul,Complex.star_def,map_mul,
    Complex.conj_I,Complex.conj_ofReal,neg_mul,neg_smul,← smul_neg,Matrix.conjTranspose_sum,
    ← Finset.sum_neg_distrib]
  simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_conjTranspose,neg_sub]

theorem drive_eq (t : ℝ) (L : ℕ) (k : Bool) (a d : ℝ) :
    drive t L k a d =
    (a:ℂ) • lift2 (current t L k) + (d:ℂ) • auxiliary t L k := by
  simp only [drive,current,auxiliary,lift2_smul,lift2_sum,lift2_sub,lift2_adj,
    bond,lift2_hop,Finset.smul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only [stir,twist]
  simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,Complex.star_def,
    Complex.conj_ofReal]
  ext σ τ : 1
  simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
  ring

theorem FieldGround.response_bound (hg : FieldGround t μ h E L ψ) (ht : 0 ≤ t)
    (hh : 0 ≤ h) (hi : UniformWave ψ) (k : Bool) (a d : ℝ)
    (v : Wave (Site L × Bool)) :
    2 * (a * (br v (lift2 (current t L k) *ᵥ tensorWave ψ ψ)).re +
      d * (br v (auxiliary t L k *ᵥ tensorWave ψ ψ)).re) -
      (ev v (lift2 (gapOp t μ h E L))).re ≤
    2*t*volume L*((a^2+d^2)*axisPair ψ k + 2*a*d*‖amplitude (inBox L ψ)‖^2) := by
  have he := hg.response ht hh k a d v
  rw [hi.diamagnetic_ev hg.unit,drive_eq,Matrix.add_mulVec,Matrix.smul_mulVec,
    Matrix.smul_mulVec,br_add,br_smul,br_smul,Complex.add_re,real_mul_re,real_mul_re] at he
  linarith

theorem Ground.aux_bound (hg : Ground t μ L ψ) (ht : 0 < t) (k : Bool)
    (v : Wave (Site L × Bool)) :
    2 * (br v (auxiliary t L k *ᵥ tensorWave ψ ψ)).re -
      (ev v (lift2 (shifted t μ (energy t μ L ψ) L))).re ≤
    2*t*volume L*axisPair ψ k := by
  simpa using hg.toField.response_bound ht.le le_rfl (hg.invariant ht) k 0 1 v

def tangent {X : Type} (u v : Wave X) := tensorWave v u + tensorWave u v

theorem tangent_lift {X : Type} [Fintype X] {u v : Wave X}
    (hu : mass u = 1) (hv : br v u = 0) (A : Op X) :
    br (tangent u v) (lift2 A *ᵥ tensorWave u u) = 2 * br v (A *ᵥ u) := by
  rw [tangent,add_br,br_lift2,br_lift2,br_self,hu,hv]
  simp [two_mul]

theorem tangent_energy {X : Type} [Fintype X] {u v : Wave X}
    (hu : mass u = 1) (hv : br v u = 0) {A : Op X} (he : ev u A = 0) :
    ev (tangent u v) (lift2 A) = 2 * ev v A := by
  have hw : br u v = 0 := by rw [br_flip,hv,map_zero]
  rw [← br_ev]
  simp only [tangent,Matrix.mulVec_add,br_add,add_br,br_lift2,hv,hw]
  simp only [br_self,hu,Complex.ofReal_one,br_ev,he,zero_mul,mul_zero,one_mul,mul_one,
    add_zero,zero_add,two_mul]

theorem UniformWave.tangent_cross (hi : UniformWave ψ) (v : Wave (Site L)) (x y : Site L) :
    br (tangent ψ v) (crossover x y *ᵥ tensorWave ψ ψ) =
    2 * (br v (ladder x true *ᵥ ψ) * amplitude (inBox L ψ) +
      br v (ladder y false *ᵥ ψ) * conj (amplitude (inBox L ψ))) := by
  simp only [tangent,crossover_act,add_br,br_add,br_tensor,br_ev,hi.create,hi.destroy]
  ring

theorem UniformWave.tangent_aux (hi : UniformWave ψ) (t : ℝ) (k : Bool)
    (v : Wave (Site L)) : br (tangent ψ v) (auxiliary t L k *ᵥ tensorWave ψ ψ) = 0 := by
  let f (x : Site L) := br v (ladder x true *ᵥ ψ) * amplitude (inBox L ψ) -
    br v (ladder x false *ᵥ ψ) * conj (amplitude (inBox L ψ))
  let e := project L (step k)
  rw [auxiliary,Matrix.smul_mulVec,br_smul,Matrix.sum_mulVec,br_sum]
  have hz (x : Site L) :
      br (tangent ψ v) ((crossover x (x+e) - (crossover x (x+e))ᴴ) *ᵥ tensorWave ψ ψ) =
      2 * (f x - f (x+e)) := by
    rw [crossover_adj,Matrix.sub_mulVec,br_sub,hi.tangent_cross,hi.tangent_cross]
    unfold f
    ring
  have hs : ∑ x, f (x+e) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight e) f
  dsimp only [e] at hz hs
  simp only [hz,← Finset.mul_sum,Finset.sum_sub_distrib,hs,sub_self,mul_zero]

theorem FieldGround.optical_bound (hg : FieldGround t μ h E L ψ) (ht : 0 ≤ t)
    (hh : 0 ≤ h) (hi : UniformWave ψ) (k : Bool) (d : ℝ)
    (v : Wave (Site L)) (hv : br v ψ = 0) :
    2 * (br v (current t L k *ᵥ ψ)).re - (ev v (gapOp t μ h E L)).re ≤
      t*volume L*((1+d^2)*axisPair ψ k + 2*d*‖amplitude (inBox L ψ)‖^2) := by
  have he := hg.response_bound ht hh hi k 1 d (tangent ψ v)
  rw [tangent_lift hg.unit hv,hi.tangent_aux,tangent_energy hg.unit hv hg.ev_zero,
    Complex.zero_re] at he
  simp only [two_mul,Complex.add_re] at he
  linarith

end Response

end XY

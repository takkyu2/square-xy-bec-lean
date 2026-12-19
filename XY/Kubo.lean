module

public import XY.SpectralLines
public import XY.Fourier

/-!
# Finite-volume Kubo formula and symmetries of the current moments
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY

section FilterOp

open Matrix

variable {X : Type} [Fintype X] {H : Op X}

theorem resolve_add (hh : H.IsHermitian) (f g : Config X → ℂ) :
    resolve hh f + resolve hh g = resolve hh (fun i => f i + g i) := by
  unfold resolve
  dsimp only
  rw [← add_mul,← mul_add,← diagonal_add]

theorem resolve_pow (hh : H.IsHermitian) (n : ℕ) :
    H^n = resolve hh (fun i => ((hh.eigenvalues i : ℂ)^n)) := by
  induction n with
  | zero => simp only [pow_zero,resolve_one]
  | succ n ih =>
    rw [pow_succ,ih]
    conv_lhs => rhs; rw [← resolve_eq hh]
    simp only [resolve_mul,pow_succ]

theorem resolve_real (hh : H.IsHermitian) (f : Config X → ℝ) :
    (resolve hh (fun i => (f i:ℂ))).IsHermitian := by
  have hd : (diagonal (fun i => (f i:ℂ)))ᴴ = diagonal (fun i => (f i:ℂ)) := by
    ext i j : 1
    by_cases h : i = j
    · subst j; simp
    simp [h,Ne.symm h]
  simp only [Matrix.IsHermitian,resolve,Matrix.conjTranspose_mul,hd,
    Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem resolve_ev (hh : H.IsHermitian) (f : Config X → ℝ) (v : Wave X) :
    (ev v (resolve hh (fun i => (f i:ℂ)))).re =
      ∑ i, ‖br (mode hh i) v‖^2*f i := by
  let U : Op X := hh.eigenvectorUnitary
  let T := diagonal (fun i => (f i:ℂ))
  have he : ev v (resolve hh (fun i => (f i:ℂ))) =
      ev (Uᴴ *ᵥ v) T := by
    change ev v (U*T*Uᴴ) = _
    rw [← br_ev,← br_ev,br_adj,Matrix.conjTranspose_conjTranspose,
      Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mul_assoc]
  have hv (i : Config X) : (Uᴴ *ᵥ v) i = br (mode hh i) v := by
    simp only [Matrix.mulVec,dotProduct,Matrix.conjTranspose_apply,Complex.star_def,
      U,IsHermitian.eigenvectorUnitary_apply,br,mode]
  rw [he,← br_ev,br,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (T *ᵥ (Uᴴ *ᵥ v)) i = (f i:ℂ) * (Uᴴ *ᵥ v) i from mulVec_diagonal _ _ _,
    hv,mul_left_comm,Complex.conj_mul']
  rw [← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re,mul_comm]

def filterOp (H : Op X) (ν : ℝ) :=
  H * (H^2 + ((ν:ℂ)^2) • (1:Op X))⁻¹

variable {ν : ℝ}

theorem resolve_inv_square (hh : H.IsHermitian) (hν : 0 < ν) :
    (H^2+((ν:ℂ)^2) • (1:Op X))⁻¹ =
      resolve hh (fun i => ((((hh.eigenvalues i)^2+ν^2:ℝ):ℂ))⁻¹) := by
  rw [resolve_pow hh]
  conv_lhs => rw [← resolve_one hh,resolve_smul,resolve_add]
  rw [resolve_inv]
  · simp only [Complex.ofReal_add,Complex.ofReal_pow,mul_one]
  intro i
  rw [mul_one,← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_add]
  exact_mod_cast (by positivity : hh.eigenvalues i ^ 2 + ν^2 ≠ 0)

theorem resolve_filter (hh : H.IsHermitian) (hν : 0 < ν) :
    filterOp H ν = resolve hh (fun i => (Lines.kernel ν (hh.eigenvalues i):ℂ)) := by
  rw [filterOp,resolve_inv_square hh hν]
  conv_lhs => lhs; rw [← resolve_eq hh]
  simp only [resolve_mul,Lines.kernel,Complex.ofReal_mul,Complex.ofReal_inv,div_eq_mul_inv]

theorem filter_hermitian (hh : H.IsHermitian) (hν : 0 < ν) :
    (filterOp H ν).IsHermitian := by
  rw [resolve_filter hh hν]
  exact resolve_real hh _

theorem filter_zero (hh : H.IsHermitian) (hν : 0 < ν) {v : Wave X}
    (hv : H *ᵥ v = 0) : filterOp H ν *ᵥ v = 0 := by
  have he : filterOp H ν = (H^2+((ν:ℂ)^2) • (1:Op X))⁻¹ * H := by
    rw [resolve_filter hh hν,resolve_inv_square hh hν]
    conv_rhs => rhs; rw [← resolve_eq hh]
    simp only [resolve_mul,Lines.kernel,Complex.ofReal_mul,Complex.ofReal_inv,div_eq_mul_inv,mul_comm]
  rw [he,← Matrix.mulVec_mulVec,hv,Matrix.mulVec_zero]

end FilterOp

section Intensity

variable {ν t μ h E : ℝ} {L : ℕ} {ψ : Wave (Site L)}

theorem Lines.kernel_quadratic (hν : 0 < ν) {x : ℝ} (hx : 0 ≤ x) :
    kernel ν x*x*kernel ν x ≤ kernel ν x := by
  apply mul_le_of_le_one_left (kernel_nn ν hx)
  rw [kernel,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [sq_nonneg ν]

theorem filter_energy {X : Type} [Fintype X] {H : Op X} (hh : H.IsHermitian)
    (hx : ∀ i, 0 ≤ hh.eigenvalues i) (hν : 0 < ν) (v : Wave X) :
    (ev (filterOp H ν *ᵥ v) H).re ≤ (ev v (filterOp H ν)).re := by
  rw [← br_ev,Matrix.mulVec_mulVec,br_mul,(filter_hermitian hh hν).eq,
    ← Matrix.mul_assoc,resolve_filter hh hν]
  have he : resolve hh (fun i => (Lines.kernel ν (hh.eigenvalues i):ℂ)) * H =
      resolve hh (fun i => ((Lines.kernel ν (hh.eigenvalues i)*hh.eigenvalues i:ℝ):ℂ)) := by
    conv_lhs => rhs; rw [← resolve_eq hh]
    simp only [resolve_mul,Complex.ofReal_mul]
  rw [he,resolve_mul]
  simp only [← Complex.ofReal_mul,resolve_ev]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (Lines.kernel_quadratic hν (hx i)) (sq_nonneg _)

namespace FieldGround

variable (hg : FieldGround t μ h E L ψ)

include hg in
theorem nonneg (i : Config (Site L)) : 0 ≤ (gap_hermitian t μ h E L).eigenvalues i :=
  (hg.lower (mode (gap_hermitian t μ h E L) i)).trans_eq (mode_energy _ i)

def lines (k : Bool) : Lines where
  box := L
  gap := (gap_hermitian t μ h E L).eigenvalues
  weight i := ‖br (mode (gap_hermitian t μ h E L) i) (current t L k *ᵥ ψ)‖^2/volume L
  gap_nn := hg.nonneg
  weight_nn _ := div_nonneg (sq_nonneg _) (volume_pos _).le

theorem expectation (k : Bool) (f : ℝ → ℝ) :
    ∑ i, (hg.lines k).weight i*f ((hg.lines k).gap i) =
      (ev (current t L k *ᵥ ψ) (resolve (gap_hermitian t μ h E L)
        (fun i => (f ((gap_hermitian t μ h E L).eigenvalues i):ℂ)))).re / volume L := by
  rw [resolve_ev,Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _

theorem lines_moment (k : Bool) (n : ℕ) :
    (hg.lines k).moment n = (ev (current t L k *ᵥ ψ) (gapOp t μ h E L ^ n)).re / volume L := by
  rw [resolve_pow (gap_hermitian t μ h E L)]
  simpa only [Complex.ofReal_pow,Lines.moment] using hg.expectation k (fun x => x^n)

theorem lines_response (hν : 0 < ν) (k : Bool) :
    (hg.lines k).response ν =
      (ev (current t L k *ᵥ ψ) (filterOp (gapOp t μ h E L) ν)).re / volume L := by
  rw [resolve_filter (gap_hermitian t μ h E L) hν]
  exact hg.expectation k (Lines.kernel ν)

theorem response_le (ht : 0 < t) (hh : 0 ≤ h) (hi : UniformWave ψ)
    (hν : 0 < ν) (k : Bool) (d : ℝ) :
    (hg.lines k).response ν ≤
      t*((1+d^2)*axisPair ψ k+2*d*‖amplitude (inBox L ψ)‖^2) := by
  let v := current t L k *ᵥ ψ
  have he := gap_hermitian t μ h E L
  have hv : br (filterOp (gapOp t μ h E L) ν *ᵥ v) ψ = 0 := by
    rw [br_adj,(filter_hermitian he hν).eq,filter_zero he hν hg.zero,br_zero]
  have hu := hg.optical_bound ht.le hh hi k d _ hv
  rw [br_adj,(filter_hermitian he hν).eq,br_ev] at hu
  rw [hg.lines_response hν,div_le_iff₀ (volume_pos _)]
  unfold v at hu
  linarith only [hu,filter_energy he hg.nonneg hν (current t L k *ᵥ ψ)]

end FieldGround

theorem Ground.kubo_eq (hg : Ground t μ L ψ) (ht : 0 < t) (hν : 0 < ν) (k : Bool) :
    kubo t μ k ν L ψ = 2*t*G (inBox L ψ) - 2*(hg.toField.lines k).response ν := by
  rw [kubo,hg.toField.lines_response hν,gap_zero_field,(show
    shifted t μ (energy t μ L ψ) L = hamiltonian t μ L -
      (energy t μ L ψ:ℂ) • (1:Op (Site L)) from rfl)]
  rw [(show UniformWave ψ from hg.invariant ht).total_bond,hg.axis_eq ht]
  unfold filterOp
  have hv := volume_pos L
  field_simp

end Intensity

section OddCurrent

variable {X : Type} [Fintype X] {H J : Op X} {ψ : Wave X}

theorem iter_adjoint (hh : H.IsHermitian) (hj : J.IsHermitian) (n : ℕ) :
    ((adOp H)^[n] J)ᴴ = (-1:ℂ)^n • (adOp H)^[n] J := by
  induction n with
  | zero => simp [hj.eq]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ad_adjoint,hh.eq,ih,ad_swap,ad_smul,
      pow_succ',mul_smul,neg_one_smul]

theorem iter_action (hz : H *ᵥ ψ = 0) (J : Op X) (n : ℕ) :
    ((adOp H)^[n] J) *ᵥ ψ = H^n *ᵥ (J *ᵥ ψ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',adOp,Matrix.sub_mulVec,← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec,hz,Matrix.mulVec_zero,sub_zero,ih,pow_succ' H,
      Matrix.mulVec_mulVec]

theorem iter_odd (hh : H.IsHermitian) (hj : J.IsHermitian) (hz : H *ᵥ ψ = 0)
    {n : ℕ} (hn : Odd n) :
    (ev ψ (adOp J ((adOp H)^[n] J))).re = 2*(ev (J *ᵥ ψ) (H^n)).re := by
  let K := (adOp H)^[n] J
  have hk : Kᴴ = -K := by
    unfold K
    rw [iter_adjoint hh hj,hn.neg_one_pow,neg_one_smul]
  have he : ev ψ (J*K) = ev (J *ᵥ ψ) (H^n) := by
    rw [← br_ev,← br_ev,br_adj,hj.eq,← iter_action hz,Matrix.mulVec_mulVec]
  have hr := ev_adjoint ψ (K*J)
  rw [Matrix.conjTranspose_mul,hj.eq,hk,mul_neg,← neg_one_smul ℂ (J*K),ev_smul,he,neg_one_mul] at hr
  change (ev ψ (J*K-K*J)).re = _
  rw [ev_sub,he,Complex.sub_re]
  have hm := congrArg Complex.re hr
  rw [Complex.neg_re,Complex.conj_re] at hm
  linarith

variable {t μ h E : ℝ} {L : ℕ} {φ : Wave (Site L)}

theorem ad_field (t μ h E : ℝ) (L : ℕ) :
    adOp (gapOp t μ h E L) = adOp (fieldOp t μ h L) := by
  funext A
  rw [gapOp,sub_ad,smul_ad,show adOp 1 A = 0 by simp [adOp],smul_zero,sub_zero]

theorem FieldGround.moment_odd (hg : FieldGround t μ h E L φ) (k : Bool)
    {n : ℕ} (hn : Odd n) :
    (hg.lines k).moment n =
      (ev φ (adOp (current t L k) ((adOp (fieldOp t μ h L))^[n] (current t L k)))).re /
        (2*volume L) := by
  rw [hg.lines_moment,← ad_field t μ h E L,iter_odd
    (gap_hermitian t μ h E L) (current_hermitian t L k) hg.zero hn]
  rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

end OddCurrent

section Covariance

variable {X ι : Type} [Fintype X] {e : Equiv.Perm X} {A B C D : Op X}

def MovesOp (e : Equiv.Perm X) (A B : Op X) : Prop :=
  ∀ v : Wave X, B *ᵥ move e v = move e (A *ᵥ v)

namespace MovesOp

theorem word (e : Equiv.Perm X) (w : Word X) :
    MovesOp e (wordOp w) (wordOp (relabel e w)) :=
  fun ψ => funext (move_word e ψ w)

theorem edge (e : Equiv.Perm X) (x y : X) : MovesOp e (hop x y) (hop (e x) (e y)) := by
  simpa [hop] using word e [(x,true),(y,false)]

theorem one (e : Equiv.Perm X) : MovesOp e 1 1 := fun ψ => by simp

theorem add (h : MovesOp e A B) (k : MovesOp e C D) : MovesOp e (A+C) (B+D) := by
  intro v
  rw [Matrix.add_mulVec,Matrix.add_mulVec,h,k]
  rfl

theorem sub (h : MovesOp e A B) (k : MovesOp e C D) : MovesOp e (A-C) (B-D) := by
  intro v
  rw [Matrix.sub_mulVec,Matrix.sub_mulVec,h,k]
  rfl

theorem mul (h : MovesOp e A B) (k : MovesOp e C D) : MovesOp e (A*C) (B*D) := by
  intro v
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,k,h]

theorem smul (z : ℂ) (h : MovesOp e A B) : MovesOp e (z • A) (z • B) := by
  intro v
  rw [Matrix.smul_mulVec,Matrix.smul_mulVec,h]
  rfl

theorem pow (h : MovesOp e A B) (n : ℕ) : MovesOp e (A^n) (B^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact one e
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem sum [Fintype ι] (p : Equiv.Perm ι) {F G : ι → Op X}
    (h : ∀ i, MovesOp e (F i) (G (p i))) :
    MovesOp e (∑ i, F i) (∑ i, G i) := by
  intro v
  rw [← Equiv.sum_comp p G,Matrix.sum_mulVec,Matrix.sum_mulVec]
  simp only [fun i => h i v]
  funext σ
  simp only [move,Finset.sum_apply]

theorem expectation (h : MovesOp e A B) (v : Wave X) : ev (move e v) B = ev v A := by
  rw [← br_ev,← br_ev,h]
  exact Equiv.sum_comp (actConfig e) (fun σ => conj (v σ)*(A *ᵥ v) σ)

end MovesOp

def PreservesSteps {L : ℕ} (p : Equiv.Perm (Site L)) (q : Equiv.Perm Bool) :=
  ∀ x k, p (x+project L (step k)) = p x+project L (step (q k))

namespace PreservesSteps

variable {L : ℕ} {p : Equiv.Perm (Site L)} {q : Equiv.Perm Bool}
  (g : PreservesSteps p q)
include g

theorem bond_eq (x : Site L) (k : Bool) :
    MovesOp p (bond L x k) (bond L (p x) (q k)) := by
  rw [bond,bond,← g x k]
  exact MovesOp.edge _ _ _

theorem bond_adj (x : Site L) (k : Bool) :
    MovesOp p (bond L x k)ᴴ (bond L (p x) (q k))ᴴ := by
  rw [bond,bond,← g x k,hop_adj,hop_adj]
  exact MovesOp.edge _ _ _

theorem ham (t μ : ℝ) : MovesOp p (hamiltonian t μ L) (hamiltonian t μ L) :=
  MovesOp.sum p fun x => MovesOp.sub (MovesOp.smul _ (MovesOp.sum q fun k =>
    (g.bond_eq x k).add (g.bond_adj x k))) (MovesOp.smul _ (MovesOp.edge _ _ _))

theorem gap (t μ h E : ℝ) : MovesOp p (gapOp t μ h E L) (gapOp t μ h E L) := by
  refine MovesOp.sub ((g.ham t μ).sub (MovesOp.smul _ (MovesOp.sum p ?_)))
    (MovesOp.smul _ (.one _))
  intro x
  simp only [ladder_adj]
  exact MovesOp.add (by simpa using MovesOp.word p [(x,false)])
    (by simpa using MovesOp.word p [(x,true)])

theorem flux (t : ℝ) (k : Bool) : MovesOp p (current t L k) (current t L (q k)) :=
  MovesOp.smul _ (MovesOp.sum p fun x => (g.bond_eq x k).sub (g.bond_adj x k))

end PreservesSteps

end Covariance

section AxisMoment

variable {t μ h E : ℝ} {L : ℕ} {ψ : Wave (Site L)}

theorem translation_steps (L : ℕ) (x : Site L) :
    PreservesSteps (Equiv.addLeft x) (Equiv.refl Bool) := by
  intro u k
  exact (add_assoc _ _ _).symm

theorem FieldGround.translate_zero (hg : FieldGround t μ h E L ψ) (x : Site L) :
    gapOp t μ h E L *ᵥ translate L x ψ = 0 := by
  rw [translate,(translation_steps L x).gap t μ h E ψ,hg.zero]
  rfl

def flipAxes : Equiv.Perm Bool := ⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩

theorem square_steps (L : ℕ) : PreservesSteps (exchangeAxes L) flipAxes := by
  intro u k
  rw [exchange_add,exchange_step]
  rfl

theorem Ground.equal_moments (hg : Ground t μ L ψ) (ht : 0 < t) (k : Bool) (n : ℕ) :
    (hg.toField.lines k).moment n = (hg.toField.lines false).moment n := by
  cases k
  · rfl
  rw [hg.toField.lines_moment,hg.toField.lines_moment]
  have hp := ((square_steps L).gap t μ 0 (energy t μ L ψ)).pow n
  have he := hp.expectation (current t L false *ᵥ ψ)
  rw [← (square_steps L).flux t false ψ,hg.axes ht] at he
  exact congrArg (fun z : ℂ => z.re/volume L) he

end AxisMoment

section UniformField

variable {L : ℕ} {ψ : Wave (Site L)} {t μ h E : ℝ}

theorem exists_field (t μ h : ℝ) (L : ℕ) : ∃ E ψ, FieldGround t μ h E L ψ := by
  let A := field_hermitian t μ h L
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ A.eigenvalues Finset.univ_nonempty
  refine ⟨A.eigenvalues i,mode A i,mode_unit A i,?_,?_⟩
  · rw [gapOp,Matrix.sub_mulVec,mode_vector A,Matrix.smul_mulVec,Matrix.one_mulVec,sub_self]
  intro v
  rw [gapOp,resolve_shift A,resolve_ev]
  exact Finset.sum_nonneg fun j hj => mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hi j hj))

theorem gap_energy (t μ h E : ℝ) (v : Wave (Site L)) :
    (ev v (gapOp t μ h E L)).re =
      energy t μ L v - h*(ev v (transverse (Site L))).re - E*mass v := by
  rw [gapOp,fieldOp,ev_sub,ev_sub,ev_smul,ev_smul,ev_one]
  simp [energy]

theorem transverse_ev {X : Type} [Fintype X] (v : Wave X) :
    (ev v (transverse X)).re = 2*∑ x, (ev v (ladder x false)).re := by
  rw [transverse,ev_sum,Complex.re_sum,Finset.mul_sum]
  simp only [ev_add,ev_adjoint,Complex.add_re,Complex.conj_re,two_mul]

theorem transverse_modulus {X : Type} [Fintype X] (v : Wave X) :
    (ev v (transverse X)).re ≤ (ev (modulus v) (transverse X)).re := by
  rw [transverse_ev,transverse_ev]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine Finset.sum_le_sum fun x _ => ?_
  rw [ev,ev,Complex.re_sum,Complex.re_sum]
  refine Finset.sum_le_sum fun σ _ => ?_
  rw [ladder_action_dec,ladder_action_dec]
  split
  · simpa [modulus,norm_mul] using
      Complex.re_le_norm (conj (v σ) * v (Function.update σ x true))
  simp

theorem FieldGround.modulus (hg : FieldGround t μ h E L ψ) (ht : 0 ≤ t) (hh : 0 ≤ h) :
    FieldGround t μ h E L (XY.modulus ψ) := by
  refine ⟨(mass_modulus _).trans hg.unit,?_,hg.lower⟩
  apply (quadratic_kernel (ev_real_le_posSemidef (gap_hermitian _ _ _ _ _) hg.lower)).mp
  refine le_antisymm (le_trans ?_ (le_of_eq (congrArg Complex.re hg.ev_zero))) (hg.lower _)
  rw [gap_energy,gap_energy,mass_modulus]
  exact sub_le_sub (sub_le_sub (energy_modulus ht _ _ _)
    (mul_le_mul_of_nonneg_left (transverse_modulus _) hh)) le_rfl

theorem uniform_field (ht : 0 < t) (μ : ℝ) (hh : 0 ≤ h) (L : ℕ) :
    ∃ E ψ, FieldGround t μ h E L ψ ∧ UniformWave ψ := by
  obtain ⟨E,v,hv⟩ := exists_field t μ h L
  have hm := hv.modulus ht.le hh
  have hn : ∃ σ, v σ ≠ 0 := by
    by_contra! ha
    have hu := hv.unit
    simp [mass,ha] at hu
  obtain ⟨σ,hσ⟩ := hn
  obtain ⟨z,hz⟩ := normalize_wave _ (mass_pos_at (reference_nonzero σ hσ))
  refine ⟨E,z • reference L v,⟨hz,?_,hv.lower⟩,?_⟩
  · rw [Matrix.mulVec_smul,reference,Matrix.mulVec_sum]
    simp only [hm.translate_zero,Finset.sum_const_zero,smul_zero]
  intro x
  funext τ
  exact congrArg (fun u : ℂ => z • u) (reference_invariant (ψ:=v) x τ)

end UniformField

section FieldCompare

variable {L : ℕ} {ψ : Wave (Site L)} {t μ h E : ℝ} {ω : State}

def bias (L : ℕ) (m : Word (Site L) → ℂ) := ∑ x, (m [(x,false)]).re

theorem bias_mix (L : ℕ) (m n : Word (Site L) → ℂ) (a b : ℝ) :
    bias L (a • m+b • n) = a*bias L m + b*bias L n := by
  simp only [bias,Pi.add_apply,Pi.smul_apply,Complex.add_re,Complex.smul_re,smul_eq_mul,
    Finset.sum_add_distrib,Finset.mul_sum]

theorem bias_pure (ψ : Wave (Site L)) :
    2*bias L (pureMoments ψ) = (ev ψ (transverse (Site L))).re := by
  simp [bias,pureMoments,transverse_ev]

theorem TI.bias_eq (h : TI ω) (L : ℕ) :
    bias L (fun w => ω (relabel (liftSite L) w)) = volume L * (amplitude ω).re := by
  have he (x : Site L) :
      ω (relabel (liftSite L) [(x,false)]) = amplitude ω := by
    simpa [amplitude] using h.2 (liftSite L x) [(0,false)]
  simp only [bias,he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,volume]

theorem FieldGround.le_total (hg : FieldGround t μ h E L ψ) {m}
    (hm : m ∈ ensembles (Site L)) : E ≤ total t μ L m - h*(2*bias L m) := by
  refine ensemble_induction hm (fun n => E ≤ total t μ L n - h*(2*bias L n))
    (isClosed_le continuous_const ?_) ?_ ?_
  · unfold total pair bias; fun_prop
  · intro x hx y hy a b ha hb hab
    rw [total_convex,bias_mix]
    linarith only [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb,
      congrArg (· * E) hab]
  · intro φ hφ
    rw [total_pure,bias_pure]
    have he := hg.lower φ
    rw [gap_energy,hφ,mul_one] at he
    exact sub_nonneg.mp he

theorem UniformWave.energy (hi : UniformWave ψ) (t μ : ℝ) :
    densityEnergy t μ (inBox L ψ) = XY.energy t μ L ψ / volume L := by
  rw [← average_eq_of_invariant L ψ hi,averaged_energy]

theorem FieldGround.value (hg : FieldGround t μ h E L ψ) (hi : UniformWave ψ) :
    densityEnergy t μ (inBox L ψ) - 2*h*(amplitude (inBox L ψ)).re = E / volume L := by
  have hv := congrArg Complex.re hg.ev_zero
  rw [gap_energy,hg.unit,mul_one,Complex.zero_re,transverse_ev] at hv
  simp only [hi.destroy,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hv
  rw [hi.energy]
  have hh := volume_pos L
  field_simp
  unfold volume
  linarith only [hv]

theorem FieldGround.compare (hg : FieldGround t μ h E L ψ) (hi : UniformWave ψ) (hw : TI ω) :
    densityEnergy t μ (inBox L ψ) - 2*h*(amplitude (inBox L ψ)).re ≤
      densityEnergy t μ ω - 2*h*(amplitude ω).re + 8*|t|/(L+3:ℝ) := by
  have hx := hg.le_total (hw.1 (Site L) (liftSite L))
  rw [hw.bias_eq] at hx
  rw [hg.value hi,div_le_iff₀ (volume_pos L)]
  refine (hx.trans (sub_le_sub (seam_total _ _ _ hw) le_rfl)).trans_eq ?_
  rw [volume_eq]
  have hl : 0 < (L:ℝ)+3 := by positivity
  field_simp
  ring

theorem UniformWave.lower (hi : UniformWave ψ) (hw : mass ψ = 1) (t μ : ℝ) :
    -boxPressure t μ L ≤ densityEnergy t μ (inBox L ψ) := by
  obtain ⟨v,hv⟩ := exists_ground t μ L
  rw [hi.energy,← hv.averaged_energy,averaged_energy]
  exact div_le_div_of_nonneg_right (hv.2 _ hw) (volume_pos L).le

end FieldCompare

end XY

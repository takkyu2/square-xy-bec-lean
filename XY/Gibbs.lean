module

public import XY.Thermodynamics

/-!
# The finite spectral decomposition and uniform cooling estimates
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY

section Spectral

open Matrix

variable {X : Type} [Fintype X] {H : Op X}

def mode (hH : H.IsHermitian) (i : Config X) : Wave X := hH.eigenvectorBasis i

theorem mode_unit (hH : H.IsHermitian) (i : Config X) : mass (mode hH i) = 1 := by
  unfold mode mass
  rw [← EuclideanSpace.norm_sq_eq, hH.eigenvectorBasis.orthonormal.1, one_pow]

theorem mode_energy (hH : H.IsHermitian) (i : Config X) :
    (ev (mode hH i) H).re = hH.eigenvalues i := (hH.eigenvalues_eq i).symm

theorem mode_vector (hH : H.IsHermitian) (i : Config X) :
    H *ᵥ mode hH i = (hH.eigenvalues i : ℂ) • mode hH i := by
  simpa only [mode, Complex.coe_smul] using hH.mulVec_eigenvectorBasis i

def resolve (hH : H.IsHermitian) (f : Config X → ℂ) : Op X :=
  let U : Op X := hH.eigenvectorUnitary
  U * diagonal f * Uᴴ

theorem resolve_eq (hH : H.IsHermitian) :
    resolve hH (fun i => (hH.eigenvalues i : ℂ)) = H := hH.spectral_theorem.symm

theorem resolve_exp (hH : H.IsHermitian) (β : ℝ) :
    NormedSpace.exp ((β : ℂ) • H) =
      resolve hH (fun i => (Real.exp (β * hH.eigenvalues i) : ℂ)) := by
  let U : Op X := hH.eigenvectorUnitary
  let d : Config X → ℂ := fun i => (hH.eigenvalues i : ℂ)
  have hu : U⁻¹ = Uᴴ := Matrix.inv_eq_left_inv hH.eigenvectorUnitary.property.1
  have he : (β : ℂ) • H = U * diagonal ((β : ℂ) • d) * U⁻¹ := by
    rw [hu, diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]
    exact congrArg ((β : ℂ) • ·) (resolve_eq hH).symm
  rw [he, Matrix.exp_conj _ _ (show IsUnit U from Unitary.isUnit_coe), hu, Matrix.exp_diagonal]
  have hd : NormedSpace.exp ((β : ℂ) • d) = fun i => (Real.exp (β * hH.eigenvalues i) : ℂ) := by
    funext i
    rw [Pi.coe_exp, Pi.smul_apply, smul_eq_mul, Complex.ofReal_exp, Complex.ofReal_mul,
      Complex.exp_eq_exp_ℂ]
  rw [hd]
  rfl

theorem trace_resolve (hH : H.IsHermitian) (f : Config X → ℂ) (A : Op X) :
    (resolve hH f * A).trace = ∑ i, f i * ev (mode hH i) A := by
  let U : Op X := hH.eigenvectorUnitary
  change (U * diagonal f * Uᴴ * A).trace = _
  rw [Matrix.mul_assoc, Matrix.trace_mul_cycle]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]
  congr 1
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, ev, Matrix.mulVec,
    dotProduct, U, IsHermitian.eigenvectorUnitary_apply, mode]

theorem trace_resolve_one (hH : H.IsHermitian) (f : Config X → ℂ) :
    (resolve hH f).trace = ∑ i, f i := by
  simpa only [mul_one, ev_one, mode_unit, Complex.ofReal_one] using trace_resolve hH f 1

theorem resolve_mul (hH : H.IsHermitian) (f g : Config X → ℂ) :
    resolve hH f * resolve hH g = resolve hH (fun i => f i * g i) := by
  let U : Op X := hH.eigenvectorUnitary
  have hu : Uᴴ * U = 1 := hH.eigenvectorUnitary.property.1
  change U * diagonal f * Uᴴ * (U * diagonal g * Uᴴ) = U * diagonal _ * Uᴴ
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ Uᴴ U, hu, mul_one,
    Matrix.mul_assoc _ (diagonal f), Matrix.diagonal_mul_diagonal]

theorem resolve_one (hH : H.IsHermitian) : resolve hH (fun _ => 1) = 1 := by
  unfold resolve
  dsimp only
  rw [diagonal_one, mul_one]
  exact hH.eigenvectorUnitary.property.2

theorem resolve_sub (hH : H.IsHermitian) (f g : Config X → ℂ) :
    resolve hH f - resolve hH g = resolve hH (fun i => f i - g i) := by
  unfold resolve
  dsimp only
  rw [← sub_mul, ← mul_sub, ← diagonal_sub]

theorem resolve_smul (hH : H.IsHermitian) (f : Config X → ℂ) (c : ℂ) :
    c • resolve hH f = resolve hH (fun i => c * f i) := by
  unfold resolve
  dsimp only
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
  rfl

theorem resolve_shift (hH : H.IsHermitian) (e : ℝ) :
    H - (e : ℂ) • (1 : Op X) = resolve hH (fun i => ((hH.eigenvalues i - e : ℝ) : ℂ)) := by
  conv_lhs => rw [← resolve_eq hH, ← resolve_one hH, resolve_smul, resolve_sub]
  simp only [mul_one, Complex.ofReal_sub]

theorem resolve_inv (hH : H.IsHermitian) (f : Config X → ℂ) (hf : ∀ i, f i ≠ 0) :
    (resolve hH f)⁻¹ = resolve hH (fun i => (f i)⁻¹) := by
  apply Matrix.inv_eq_left_inv
  rw [resolve_mul]
  simp_rw [fun i => inv_mul_cancel₀ (hf i), resolve_one]

end Spectral

section Boltzmann

variable {ι : Type} [Fintype ι] [Nonempty ι]

def partition (E : ι → ℝ) (β : ℝ) := ∑ i, Real.exp (-β * E i)

def weight (E : ι → ℝ) (β : ℝ) (i : ι) := Real.exp (-β * E i) / partition E β

theorem partition_pos (E : ι → ℝ) (β : ℝ) : 0 < partition E β :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem weight_pos (E : ι → ℝ) (β : ℝ) (i : ι) : 0 < weight E β i :=
  div_pos (Real.exp_pos _) (partition_pos E β)

theorem weight_sum (E : ι → ℝ) (β : ℝ) : ∑ i, weight E β i = 1 := by
  unfold weight
  rw [← Finset.sum_div]
  exact div_self (partition_pos E β).ne'

omit [Nonempty ι] in
theorem weight_shift (E : ι → ℝ) (β c : ℝ) :
    weight (fun i => E i - c) β = weight E β := by
  have he (i) : Real.exp (-β*(E i-c)) = Real.exp (-β*E i) * Real.exp (β*c) := by
    rw [← Real.exp_add]; congr 1; ring
  funext i
  simp only [weight, partition, he, ← Finset.sum_mul]
  rw [mul_div_mul_right _ _ (Real.exp_pos _).ne']

omit [Nonempty ι] in
theorem weight_limit {E : ι → ℝ} {c : ℝ} (h : ∀ i, c ≤ E i) (he : ∃ i, E i = c) (i : ι) :
    Tendsto (fun β => weight E β i) atTop
      (𝓝 ((if E i = c then (1 : ℝ) else 0) /
        (∑ j, if E j = c then (1 : ℝ) else 0))) := by
  have hx (j) : Tendsto (fun β : ℝ => Real.exp (-β * (E j-c))) atTop
      (𝓝 (if E j = c then (1 : ℝ) else 0)) := by
    by_cases hj : E j = c
    · simp [hj]
    · have hp := sub_pos.mpr ((h j).lt_of_ne (Ne.symm hj))
      simpa only [Function.comp_def, id_eq, neg_mul, ite_eq_right hj] using
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hp)
  have hd : 0 < ∑ j, if E j = c then (1 : ℝ) else 0 := by
    obtain ⟨j,hj⟩ := he
    exact Finset.sum_pos' (fun _ _ => by split <;> norm_num) ⟨j,Finset.mem_univ _,by simp [hj]⟩
  exact ((hx i).div (tendsto_finsetSum _ (fun j _ => hx j)) hd.ne').congr
    (fun β => congrFun (weight_shift E β c) i)

/-- A finite entropy estimate proved pointwise by 1 + x ≤ exp x. -/
theorem thermal_excess {E : ι → ℝ} {v β c : ℝ} (hβ : 0 < β)
    (hd : (Fintype.card ι : ℝ) ≤ Real.exp v) (he : ∃ i, E i = c) :
    ∑ i, weight E β i * (E i - c) ≤ v / β := by
  let e := fun i => E i - c
  have hz : 1 ≤ partition e β := by
    obtain ⟨i,hi⟩ := he
    have hn := Finset.single_le_sum (s := Finset.univ) (f := fun j => Real.exp (-β*e j))
      (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ i)
    simpa [partition, e, hi] using hn
  have hb (i) : Real.exp (-β*e i) * (β*e i - v + 1) ≤ Real.exp (-v) := by
    apply (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le).trans
    rw [← Real.exp_add]
    exact le_of_eq (by congr 1; ring)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.exp_neg, ← div_eq_mul_inv] at hsum
  have hs : (∑ i, Real.exp (-β * e i) * (β*e i-v+1)) ≤ partition e β :=
    hsum.trans (((div_le_one (Real.exp_pos v)).mpr hd).trans hz)
  have hpt : (∑ i, Real.exp (-β * e i) * (β*e i-v+1)) =
      β * (∑ i, Real.exp (-β*e i) * e i) - v * partition e β + partition e β := by
    unfold partition
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hpt] at hs
  rw [← weight_shift E β c]
  change (∑ i, (Real.exp (-β * e i) / partition e β) * e i) ≤ v / β
  simp only [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [div_le_div_iff₀ (partition_pos e β) hβ]
  linarith

variable {X : Type} [Fintype X] {H : Op X}

theorem card_configs (X : Type) [Fintype X] :
    (Fintype.card (Config X) : ℝ) ≤ Real.exp (Fintype.card X : ℝ) := by
  have he : Real.exp (Fintype.card X : ℝ) = Real.exp 1 ^ Fintype.card X := by
    simp
  rw [he, show Fintype.card (Config X) = 2 ^ Fintype.card X by simp [Config]]
  push_cast
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _

theorem gibbs_expansion (hH : H.IsHermitian) (β : ℝ) (A : Op X) :
    (NormedSpace.exp ((-(β : ℂ)) • H) * A).trace /
        (NormedSpace.exp ((-(β : ℂ)) • H)).trace =
    ∑ i, weight hH.eigenvalues β i • ev (mode hH i) A := by
  rw [← Complex.ofReal_neg, resolve_exp hH, trace_resolve, trace_resolve_one]
  simp only [weight, partition, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_sum,
    Finset.sum_div, div_mul_eq_mul_div]

theorem ground_min_mode {t μ : ℝ} {L : ℕ} {ψ : Wave (Site L)} (h : Ground t μ L ψ) :
    (∀ i, energy t μ L ψ ≤ (hamiltonian_hermitian t μ L).eigenvalues i) ∧
    ∃ i, (hamiltonian_hermitian t μ L).eigenvalues i = energy t μ L ψ := by
  let a := hamiltonian_hermitian t μ L
  constructor
  · intro i
    rw [← mode_energy]
    exact h.2 _ (mode_unit a i)
  by_contra! hn
  let f := fun i => ((a.eigenvalues i - energy t μ L ψ : ℝ) : ℂ)
  have hf (i) : f i ≠ 0 := by
    unfold f a
    exact_mod_cast sub_ne_zero.mpr (hn i)
  have he : resolve a f *ᵥ ψ = 0 := by
    rw [show resolve a f = shifted t μ (energy t μ L ψ) L from (resolve_shift a _).symm,
      shifted, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
    exact h.eigen
  have hp : ψ = 0 := by
    have hv := congrArg ((resolve a (fun i => (f i)⁻¹)).mulVec) he
    rw [Matrix.mulVec_mulVec, resolve_mul, Matrix.mulVec_zero] at hv
    simpa only [fun i => inv_mul_cancel₀ (hf i), resolve_one, Matrix.one_mulVec] using hv
  have := h.1
  simp [hp,mass] at this

end Boltzmann

section Thermal

variable {t μ β : ℝ} {L : ℕ} {ψ : Wave (Site L)}

def level (t μ : ℝ) (L : ℕ) := (hamiltonian_hermitian t μ L).eigenvalues

def eigenwave (t μ : ℝ) (L : ℕ) := mode (hamiltonian_hermitian t μ L)

theorem eigenwave_unit (t μ : ℝ) (L : ℕ) (i) : mass (eigenwave t μ L i) = 1 :=
  mode_unit _ i

theorem eigenwave_energy (t μ : ℝ) (L : ℕ) (i) :
    energy t μ L (eigenwave t μ L i) = level t μ L i := mode_energy _ i

theorem gibbs_mix (t μ β : ℝ) (L : ℕ) :
    gibbs t μ β L =
      ∑ i, weight (level t μ L) β i • averaged L (eigenwave t μ L i) := by
  funext w
  have hs (x : Site L) : gibbs t μ β L w =
      ∑ i, weight (level t μ L) β i •
        pureMoments (eigenwave t μ L i) (relabel (shiftMap L x) w) := by
    have he := thermal_shift t μ β L x (relabel (project L) w)
    rw [relabel_comp] at he
    exact he.symm.trans (gibbs_expansion (hamiltonian_hermitian t μ L) β
      (wordOp (relabel (shiftMap L x) w)))
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, averaged, Finset.sum_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _x : Site L, (volume L)⁻¹ • gibbs t μ β L w := by
      rw [← Finset.sum_smul, sum_weight, one_smul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      rw [hs x, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

theorem densityEnergy_mix {ι : Type} [Fintype ι] (t μ : ℝ) (p : ι → ℝ) (m : ι → State) :
    densityEnergy t μ (∑ i, p i • m i) = ∑ i, p i * densityEnergy t μ (m i) := by
  simp only [densityEnergy, rho, corr, Finset.sum_apply, Pi.smul_apply, Complex.re_sum,
    Complex.smul_re, smul_eq_mul]
  rw [Finset.sum_comm (s := Finset.univ (α := Bool)), Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum]
  ring

theorem gibbs_bounded (t μ β : ℝ) (L : ℕ) : gibbs t μ β L ∈ bounded := by
  rw [gibbs_mix]
  have hc : Convex ℝ bounded := convex_pi (fun _ _ => convex_closedBall _ _)
  exact hc.sum_mem (fun i _ => (weight_pos _ _ i).le) (weight_sum _ _)
    (fun i _ => averaged_bound (eigenwave_unit _ _ _ i))

theorem gibbs_restrict {X : Type} [Fintype X] (f : X ↪ Cell)
    (hf : Function.Injective (project L ∘ f)) :
    (fun w => gibbs t μ β L (relabel f w)) ∈ ensembles X := by
  rw [gibbs_mix]
  have he : (fun w => (∑ i, weight (level t μ L) β i • averaged L
      (eigenwave t μ L i)) (relabel f w)) =
      ∑ i, weight (level t μ L) β i • (fun w => averaged L (eigenwave t μ L i) (relabel f w)) := by
    funext w
    simp [Finset.sum_apply]
  rw [he]
  apply convex_closedConvexHull.sum_mem (fun i _ => (weight_pos _ _ i).le) (weight_sum _ _)
  intro i _
  exact averaged_restrict f (eigenwave_unit t μ L i) hf

theorem gibbs_energy (t μ β : ℝ) (L : ℕ) :
    densityEnergy t μ (gibbs t μ β L) =
    (∑ i, weight (level t μ L) β i * level t μ L i) / volume L := by
  rw [gibbs_mix, densityEnergy_mix]
  simp only [averaged_energy, eigenwave_energy, ← mul_div_assoc, ← Finset.sum_div]

theorem thermal_energy_bounds (t μ : ℝ) (L : ℕ) (hβ : 0 < β) :
    -boxPressure t μ L ≤ densityEnergy t μ (gibbs t μ β L) ∧
    densityEnergy t μ (gibbs t μ β L) ≤ -boxPressure t μ L + 1/β := by
  obtain ⟨ψ,hψ⟩ := exists_ground t μ L
  let p := weight (level t μ L) β
  let c := energy t μ L ψ
  have hp : ∑ i, p i * c = c := by rw [← Finset.sum_mul, weight_sum, one_mul]
  obtain ⟨hmin,he⟩ := ground_min_mode hψ
  have hb := thermal_excess (E := level t μ L) (c := c) (v := volume L)
    hβ (card_configs (Site L)) he
  simp only [mul_sub, Finset.sum_sub_distrib] at hb
  rw [gibbs_energy, hψ.pressure, neg_div, neg_neg]
  constructor
  · apply div_le_div_of_nonneg_right _ (volume_pos _).le
    change c ≤ ∑ i, p i * level t μ L i
    exact hp.symm.le.trans (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hmin i) (weight_pos _ _ i).le)
  · rw [div_le_iff₀ (volume_pos L), add_mul, div_mul_cancel₀ _ (volume_pos L).ne',
      div_mul_eq_mul_div, one_mul]
    change (∑ i, p i * level t μ L i) ≤ c + volume L / β
    change (∑ i, p i * level t μ L i) - (∑ i, p i * c) ≤ volume L / β at hb
    linarith

/-- The normalized spectral projection includes every vector in an
orthonormal basis of the bottom eigenspace, with equal weights. -/
def groundAverage (t μ : ℝ) (L : ℕ) : State :=
  let c := -(boxPressure t μ L) * volume L
  let a := fun i => if level t μ L i = c then (1 : ℝ) else 0
  ∑ i, (a i / ∑ j, a j) • averaged L (eigenwave t μ L i)

theorem groundAverage_limit (t μ : ℝ) (L : ℕ) :
    Tendsto (fun β => gibbs t μ β L) atTop (𝓝 (groundAverage t μ L)) := by
  obtain ⟨ψ,hψ⟩ := exists_ground t μ L
  obtain ⟨hmin,he⟩ := ground_min_mode hψ
  have hc : -boxPressure t μ L * volume L = energy t μ L ψ := by
    rw [hψ.pressure, neg_div, neg_neg, div_mul_cancel₀ _ (volume_pos _).ne']
  simp only [gibbs_mix, groundAverage, hc]
  apply tendsto_finsetSum
  intro i _
  exact (weight_limit (E := level t μ L) hmin he i).smul tendsto_const_nhds

end Thermal

section Cooling

variable {t μ : ℝ} {ω η : State}

/-- Every accumulation point with both scales diverging is a symmetric minimizer.
No assumption on the relative rates is needed. -/
theorem gibbs_limit {ι : Type} {l : Filter ι} [l.NeBot] {β : ι → ℝ} {L : ι → ℕ}
    (hβ : Tendsto β l atTop) (hL : Tendsto L l atTop)
    (hw : Tendsto (fun i => gibbs t μ (β i) (L i)) l (𝓝 ω)) :
    Minimizes t μ ω ∧ Symmetric ω := by
  have hloc : Local ω := by
    apply limit_local hw
    intro X _ f
    exact (hL.eventually (project_eventually_injective f)).mono fun i hi => gibbs_restrict f hi
  have ht : TI ω := ⟨hloc,limit_invariant hw (Eventually.of_forall fun i => gibbs_invariant _ _ _ _)⟩
  have he := (continuous_densityEnergy t μ).continuousAt.tendsto.comp hw
  have hp := ((box_pressure_limit t μ).comp hL).neg
  have hv : Tendsto (fun i => 1/β i) l (𝓝 0) := tendsto_const_nhds.div_atTop hβ
  have hle := le_of_tendsto_of_tendsto he (hp.add hv)
    ((hβ.eventually (eventually_gt_atTop 0)).mono fun i hi => (thermal_energy_bounds t μ _ hi).2)
  rw [add_zero] at hle
  obtain ⟨ξ,hξ⟩ := ti_exists t μ
  refine ⟨⟨ht,fun ζ hz => hle.trans (hξ.pressure.symm.le.trans (hξ.2 ζ hz))⟩,?_⟩
  intro w hw'
  exact tendsto_nhds_unique_of_eventuallyEq (tendsto_pi_nhds.mp hw w)
    tendsto_const_nhds (Eventually.of_forall fun i => gibbs_symmetric _ _ _ _ w hw')

theorem symmetric_exists (t μ : ℝ) : ∃ ω, Minimizes t μ ω ∧ Symmetric ω := by
  obtain ⟨ω,_,u,hu,hω⟩ := bounded_compact.tendsto_subseq
    (x := fun n : ℕ => gibbs t μ n n) (fun n => gibbs_bounded _ _ _ _)
  exact ⟨ω,gibbs_limit (tendsto_natCast_atTop_atTop.comp hu.tendsto_atTop)
    hu.tendsto_atTop hω⟩

def Agree (t μ : ℝ) : Prop :=
  ∀ ω η, Minimizes t μ ω → Minimizes t μ η → ∀ w, charge w = 0 → ω w = η w

theorem Agree.unique (ha : Agree t μ) (h : Minimizes t μ ω) (k : Minimizes t μ η)
    (hs : Symmetric ω) (hs' : Symmetric η) : ω = η := by
  funext w
  by_cases hw : charge w = 0
  · exact ha ω η h k w hw
  · exact (hs w hw).trans (hs' w hw).symm

theorem Agree.joint (ha : Agree t μ) (h : Minimizes t μ ω) (hs : Symmetric ω) :
    Tendsto (fun p : ℝ × ℕ => gibbs t μ p.1 p.2) atTop (𝓝 ω) := by
  rw [← prod_atTop_atTop_eq]
  apply tendsto_of_subseq_tendsto
  intro p hp
  obtain ⟨η,_,u,hu,hη⟩ := bounded_compact.tendsto_subseq
    (x := fun n => gibbs t μ (p n).1 (p n).2) (fun n => gibbs_bounded _ _ _ _)
  obtain ⟨k,ks⟩ := gibbs_limit (hp.fst.comp hu.tendsto_atTop)
    (hp.snd.comp hu.tendsto_atTop) hη
  rw [ha.unique h k hs ks]
  exact ⟨u,hη⟩

theorem groundAverage_tendsto
    (h : Tendsto (fun p : ℝ × ℕ => gibbs t μ p.1 p.2) atTop (𝓝 ω)) :
    Tendsto (groundAverage t μ) atTop (𝓝 ω) := by
  apply tendsto_pi_nhds.mpr
  intro w
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨⟨b,N⟩,hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp
    (tendsto_pi_nhds.mp h w) (ε/2) (half_pos hε))
  refine eventually_atTop.2 ⟨N,fun L hL => lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  have hv := tendsto_pi_nhds.mp (groundAverage_limit t μ L) w
  exact le_of_tendsto (hv.dist (tendsto_const_nhds (x := ω w)))
    ((eventually_ge_atTop b).mono fun β hβ => (hN (β,L) ⟨hβ,hL⟩).le)

theorem Agree.cool (ha : Agree t μ) :
    ∃ ω : State, Minimizes t μ ω ∧ Symmetric ω ∧
      Tendsto (fun p : ℝ × ℕ => gibbs t μ p.1 p.2) atTop (𝓝 ω) ∧
      ∃ g : ℕ → State, (∀ L, Tendsto (fun β => gibbs t μ β L) atTop (𝓝 (g L))) ∧
        Tendsto g atTop (𝓝 ω) := by
  obtain ⟨ω,h,hs⟩ := symmetric_exists t μ
  have hj := ha.joint h hs
  exact ⟨ω,h,hs,hj,groundAverage t μ,groundAverage_limit t μ,groundAverage_tendsto hj⟩

end Cooling

end XY

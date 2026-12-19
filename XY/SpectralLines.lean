module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import XY.Model

/-!
# Uniqueness of the imaginary-frequency response from odd moments
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY

section Jet

open Real Set

/-! An elementary propagation estimate for successive derivatives. -/
namespace Jet

def grow (R : ℝ) (k : ℕ) := R^k*(k.factorial:ℝ)

theorem grow_add {R : ℝ} (hr : 0 ≤ R) (n k : ℕ) :
    grow R (n+k) ≤ grow (2*R) n * grow (2*R) k := by
  have he : (((n+k).factorial):ℝ) ≤ 2^(n+k)*(n.factorial:ℝ)*(k.factorial:ℝ) := by
    exact_mod_cast (show (n+k).factorial ≤ 2^(n+k)*n.factorial*k.factorial by
      rw [← Nat.add_choose_mul_factorial_mul_factorial n k]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _)))
  unfold grow
  apply le_trans (mul_le_mul_of_nonneg_left he (pow_nonneg hr _))
  rw [pow_add,pow_add,mul_pow,mul_pow]
  exact le_of_eq (by ring)

theorem grow_mono {R S : ℝ} (hr : 0 ≤ R) (hs : R ≤ S) (n : ℕ) : grow R n ≤ grow S n :=
  mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hs _) (by positivity)

theorem grow_ge {R : ℝ} (hr : 0 ≤ R) (n : ℕ) : R^n ≤ grow R n :=
  le_mul_of_one_le_right (pow_nonneg hr _) (by exact_mod_cast Nat.factorial_pos n)

variable {x y : ℝ}

theorem comparison {f g f' g' : ℝ → ℝ}
    (hf : ∀ z, HasDerivAt f (f' z) z) (hg : ∀ z, HasDerivAt g (g' z) z)
    (hxy : x ≤ y) (h : ∀ z ∈ Icc x y, f' z ≤ g' z) (hx : f x ≤ g x) :
    f y ≤ g y := by
  have hh (z : ℝ) := (hg z).sub (hf z)
  have hm : MonotoneOn (g-f) (Icc x y) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f':=g'-f') (convex_Icc x y)
      (fun z _ => (hh z).continuousAt.continuousWithinAt)
      (fun z _ => (hh z).hasDerivWithinAt) (fun z hz => sub_nonneg.mpr (h z (interior_subset hz)))
  exact sub_nonneg.mp ((sub_nonneg.mpr hx).trans
    (hm (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy))

theorem compare_abs {f g f' g' : ℝ → ℝ}
    (hf : ∀ z, HasDerivAt f (f' z) z) (hg : ∀ z, HasDerivAt g (g' z) z)
    (hxy : x ≤ y) (h : ∀ z ∈ Icc x y, |f' z| ≤ g' z) (hx : |f x| ≤ g x) :
    |f y| ≤ g y :=
  abs_le'.mpr ⟨comparison hf hg hxy (fun z hz => (le_abs_self _).trans (h z hz))
    ((le_abs_self _).trans hx), comparison (f':= -f') (fun z => (hf z).neg) hg hxy
    (fun z hz => (neg_le_abs _).trans (h z hz)) ((neg_le_abs _).trans hx)⟩

def error (x ε M : ℝ) (k : ℕ) (z : ℝ) :=
  ε*exp (z-x) + M*(z-x)^k / k.factorial

theorem error_deriv (x ε M : ℝ) (k : ℕ) (z : ℝ) :
    HasDerivAt (error x ε M (k+1)) (error x ε M k z) z := by
  have hf : HasDerivAt (fun t : ℝ => t-x) 1 z := (hasDerivAt_id' z).sub_const x
  have hp := (hf.exp.const_mul ε).add
    (((hf.pow (k+1)).const_mul M).div_const ((k+1).factorial:ℝ))
  simp only [Nat.add_sub_cancel,mul_one] at hp
  unfold error
  convert hp using 1
  rw [Nat.factorial_succ,Nat.cast_mul]
  field_simp

variable {ι : Type} {l : Filter ι} {F : ι → ℕ → ℝ → ℝ}

def Vanishes (F : ι → ℕ → ℝ → ℝ) (l : Filter ι) (x : ℝ) :=
  ∀ n, Tendsto (fun i => F i n x) l (𝓝 0)

theorem local_error (hf : ∀ i n z, HasDerivAt (F i n) (F i (n+1) z) z)
    (hx : Vanishes F l x) {ε : ℝ} (he : 0 < ε) {M : ℝ} (n k : ℕ)
    (hm : ∀ i, ∀ z ∈ Icc x y, |F i (n+k) z| ≤ M) :
    ∀ᶠ i in l, ∀ z ∈ Icc x y, |F i n z| ≤ error x ε M k z := by
  induction k generalizing n with
  | zero =>
    filter_upwards with i z hz
    apply (hm i z hz).trans
    simp only [error,pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,div_one]
    exact le_add_of_nonneg_left (by positivity)
  | succ k ih =>
    rw [← Nat.add_assoc, Nat.add_right_comm n k 1] at hm
    filter_upwards [ih (n+1) hm,(Metric.tendsto_nhds.mp (hx n) ε he)] with i hi hn
    rw [Real.dist_eq,sub_zero] at hn
    intro z hz
    refine compare_abs (hf i n) (error_deriv x ε M k) hz.1
      (fun t ht => hi t ⟨ht.1,ht.2.trans hz.2⟩) ?_
    simpa [error] using hn.le

end Jet

end Jet

section Continuation

open Real Set

namespace Jet

variable {ι : Type} {l : Filter ι} {F : ι → ℕ → ℝ → ℝ}
  {x y M R : ℝ}

theorem small_step (hf : ∀ i n z, HasDerivAt (F i n) (F i (n+1) z) z)
    (hx : Vanishes F l x) (hxy : x ≤ y) (hm : 0 ≤ M) (hr : 0 < R)
    (hb : ∀ i n, ∀ z ∈ Icc x y, |F i n z| ≤ M*grow R n)
    (hd : 2*R*(y-x) < 1) : Vanishes F l y := by
  intro n
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have h₀ := sub_nonneg.mpr hxy
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ 2*R*(y-x) by positivity) hd
  have hz := ht.const_mul (M * grow (2*R) n)
  rw [mul_zero] at hz
  obtain ⟨k,hk⟩ := (hz.eventually (gt_mem_nhds (show 0 < ε/2 by positivity))).exists
  let δ := ε/(2*exp (y-x))
  have hδ : 0 < δ := by unfold δ; positivity
  let C := M*grow (2*R) n * grow (2*R) k
  have hC (i : ι) (z : ℝ) (h : z ∈ Icc x y) : |F i (n+k) z| ≤ C := by
    unfold C
    rw [mul_assoc]
    exact (hb i _ z h).trans (mul_le_mul_of_nonneg_left (grow_add hr.le n k) hm)
  filter_upwards [local_error hf hx hδ n k hC] with i hi
  rw [Real.dist_eq,sub_zero]
  apply lt_of_le_of_lt (hi y (right_mem_Icc.mpr hxy))
  have hh : δ*exp (y-x) = ε/2 := by unfold δ; field_simp
  rw [error,hh]
  have heq : C*(y-x)^k/k.factorial = M*grow (2*R) n * (2*R*(y-x))^k := by
    unfold C grow
    rw [mul_pow (2*R) (y-x)]
    field_simp
  rw [heq]
  change M*grow (2*R) n * (2*R*(y-x))^k < ε/2 at hk
  linarith

/-- Continue from the origin along the real axis. The multiplier may depend
on the compact interval but the growth rate is fixed. -/
theorem propagate (hf : ∀ i n z, HasDerivAt (F i n) (F i (n+1) z) z)
    (hx : Vanishes F l 0) (hr : 0 < R)
    (hb : ∀ T : ℝ, 0 ≤ T → ∃ M : ℝ, 0 ≤ M ∧
      ∀ i n, ∀ z ∈ Icc (0:ℝ) T, |F i n z| ≤ M*grow R n)
    (hy : 0 ≤ y) : Vanishes F l y := by
  obtain ⟨M,hm,hb⟩ := hb y hy
  let d := (4*R)⁻¹
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (y/d)
  have hi (n : ℕ) : Vanishes F l (min y (n*d)) := by
    induction n with
    | zero => simpa [min_eq_right hy] using hx
    | succ n ih =>
      have hu : (n:ℝ)*d ≤ (↑(n+1):ℝ)*d := by push_cast; linarith
      have hv := min_le_min_left y hu
      refine small_step hf ih hv hm hr (fun i m z hz => hb i m z
        ⟨(le_min hy (by positivity)).trans hz.1,hz.2.trans (min_le_left ..)⟩) ?_
      have heu : 2*R*d = 1/2 := by unfold d; field_simp; norm_num
      have hx' : min y ((↑(n+1):ℝ)*d)-min y (n*d) ≤ d := by
        rw [sub_le_iff_le_add,add_min]
        apply le_min
        · linarith [min_le_left y ((↑(n+1):ℝ)*d)]
        have ht := min_le_right y ((↑(n+1):ℝ)*d)
        push_cast at ht ⊢
        linarith
      linarith only [heu,mul_le_mul_of_nonneg_left hx' (by positivity : 0 ≤ 2*R)]
  simpa only [min_eq_left ((div_lt_iff₀ hd).mp hk).le] using hi k

end Jet

end Continuation

section Rigidity

open Real Set

namespace Jet

def evenExp (ν : ℝ) (n : ℕ) (x : ℝ) :=
  (ν^n*exp (ν*x)+(-ν)^n*exp (-ν*x))/2

theorem evenExp_deriv (ν : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (evenExp ν n) (evenExp ν (n+1) x) x := by
  have h (u : ℝ) := (((hasDerivAt_id' x).const_mul u).exp.const_mul (u^n))
  unfold evenExp
  convert ((h ν).add (h (-ν))).div_const 2 using 1
  ring

theorem evenExp_zero (ν : ℝ) : evenExp ν 0 0 = 1 := by norm_num [evenExp]
theorem evenExp_one (ν : ℝ) : evenExp ν 1 0 = 0 := by norm_num [evenExp]
theorem evenExp_next (ν : ℝ) (n : ℕ) :
    evenExp ν (n+2) 0 = ν^2*evenExp ν n 0 := by
  simp only [evenExp,pow_add]
  ring

theorem evenExp_bound {ν T x : ℝ} (hν : 0 < ν) (n : ℕ) (hx : x ∈ Icc (0:ℝ) T) :
    |evenExp ν n x| ≤ exp (ν*T)*ν^n := by
  rw [evenExp,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_iff₀ (by norm_num)]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_mul,abs_pow,abs_pow,abs_neg,abs_of_pos hν,abs_of_pos (exp_pos _),
    abs_of_pos (exp_pos _)]
  have hu := mul_le_mul_of_nonneg_left hx.2 hν.le
  have hl : -ν*x ≤ ν*T := by linarith only [hu,mul_nonneg hν.le hx.1]
  linarith only [mul_le_mul_of_nonneg_left (exp_le_exp.mpr hu) (pow_nonneg hν.le n),
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr hl) (pow_nonneg hν.le n)]

variable {ι : Type} {l : Filter ι} {F : ι → ℕ → ℝ → ℝ} {ν M R : ℝ}

def remove (ν : ℝ) (F : ι → ℕ → ℝ → ℝ) (i : ι) (n : ℕ) (z : ℝ) :=
  F i n z - F i 0 0 * evenExp ν n z

theorem remove_zero (h₁ : ∀ i, F i 1 0 = 0)
    (h₂ : ∀ n, Tendsto (fun i => F i (n+2) 0 - ν^2*F i n 0) l (𝓝 0)) :
    Vanishes (remove ν F) l 0 := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => simp [remove,evenExp_zero,tendsto_const_nhds]
  | one => simp [remove,h₁,evenExp_one,tendsto_const_nhds]
  | more n h _ =>
    have hr := (h₂ n).add (h.const_mul (ν^2))
    rw [mul_zero,zero_add] at hr
    apply hr.congr'
    filter_upwards with i
    simp only [remove,evenExp_next]
    ring

theorem remove_bound (hm : 0 ≤ M) (hr : 0 < R) (hν : 0 < ν)
    (hb : ∀ i n z, |F i n z| ≤ M*grow R n)
    (T : ℝ) (i : ι) (n : ℕ) (z : ℝ) (hz : z ∈ Icc (0:ℝ) T) :
    |remove ν F i n z| ≤ (M+M*exp (ν*T))*grow (R+ν) n := by
  have he : |F i 0 0| ≤ M := by simpa [grow] using hb i 0 0
  have hh := (grow_ge hν.le n).trans (grow_mono hν.le (show ν ≤ R+ν by linarith) n)
  apply le_trans (abs_sub _ _)
  rw [add_mul,abs_mul,mul_assoc M]
  refine add_le_add ((hb i n z).trans (mul_le_mul_of_nonneg_left
    (grow_mono hr.le (by linarith) n) hm)) ?_
  exact mul_le_mul he ((evenExp_bound hν n hz).trans
    (mul_le_mul_of_nonneg_left hh (exp_pos _).le)) (abs_nonneg _) hm

/-- The odd moments of the undamped spectrum determine the positive-frequency
response. Any surviving difference would generate an unbounded cosh mode. -/
theorem rigidity (hm : 0 ≤ M) (hr : 0 < R) (hν : 0 < ν)
    (hf : ∀ i n z, HasDerivAt (F i n) (F i (n+1) z) z)
    (hb : ∀ i n z, |F i n z| ≤ M*grow R n)
    (h₁ : ∀ i, F i 1 0 = 0)
    (h₂ : ∀ n, Tendsto (fun i => F i (n+2) 0 - ν^2*F i n 0) l (𝓝 0)) :
    Tendsto (fun i => F i 0 0) l (𝓝 0) := by
  have hd (i : ι) (n : ℕ) (z : ℝ) :
      HasDerivAt (remove ν F i n) (remove ν F i (n+1) z) z :=
    (hf i n z).sub ((evenExp_deriv ν n z).const_mul (F i 0 0))
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let x := 2*(M+1)/(ν*ε)
  have hx : 0 ≤ x := by unfold x; positivity
  have hh : M+1 ≤ ε*evenExp ν 0 x := by
    have h : 2*(M+1) = ν*ε*x := by unfold x; field_simp
    simp only [evenExp,pow_zero,one_mul]
    linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (ν*x)) he.le,
      mul_pos he (exp_pos (-ν*x)),he,h]
  have ht := propagate hd (remove_zero h₁ h₂) (add_pos hr hν)
    (fun T _ => ⟨_,by positivity,remove_bound hm hr hν hb T⟩) hx 0
  filter_upwards [Metric.tendsto_nhds.mp ht 1 zero_lt_one] with i hi
  rw [Real.dist_eq,sub_zero,remove,abs_lt] at hi
  have hg : |F i 0 x| ≤ M := by simpa [grow] using hb i 0 x
  rw [Real.dist_eq,sub_zero,abs_lt]
  have hc : 0 < evenExp ν 0 x := by unfold evenExp; rw [pow_zero,pow_zero]; positivity
  constructor
  · apply lt_of_mul_lt_mul_right _ hc.le
    linarith only [hi.2,(abs_le.mp hg).1,hh]
  apply lt_of_mul_lt_mul_right _ hc.le
  linarith only [hi.1,(abs_le.mp hg).2,hh]

end Jet

end Rigidity

section Lines

open Real Set

/-- A finite excitation spectrum with the nonnegative current intensities per site. -/
structure Lines where
  box : ℕ
  gap : Config (Site box) → ℝ
  weight : Config (Site box) → ℝ
  gap_nn : ∀ i, 0 ≤ gap i
  weight_nn : ∀ i, 0 ≤ weight i

namespace Lines

def phase : ℕ → ℝ → ℝ
  | 0 => cos
  | 1 => -sin
  | n+2 => -phase n

theorem phase_deriv (n : ℕ) (x : ℝ) : HasDerivAt (phase n) (phase (n+1) x) x := by
  induction n using Nat.twoStepInduction with
  | zero => exact hasDerivAt_cos x
  | one => exact (hasDerivAt_sin x).neg
  | more n ih _ => exact ih.neg

theorem phase_bound (n : ℕ) (x : ℝ) : |phase n x| ≤ 1 := by
  induction n using Nat.twoStepInduction with
  | zero => exact abs_cos_le_one _
  | one => simpa only [phase,Pi.neg_apply,abs_neg] using abs_sin_le_one x
  | more n ih _ => simpa only [phase,Pi.neg_apply,abs_neg] using ih

theorem phase_odd {n : ℕ} (hn : Odd n) : phase n 0 = 0 := by
  obtain ⟨k,rfl⟩ := hn
  induction k with
  | zero => simp [phase]
  | succ k ih =>
    rw [show 2*(k+1)+1=2*k+1+2 by omega,phase,Pi.neg_apply,ih,neg_zero]

def kernel (ν x : ℝ) := x/(x^2+ν^2)

def moment (s : Lines) (n : ℕ) := ∑ i, s.weight i * (s.gap i)^n
def response (s : Lines) (ν : ℝ) := ∑ i, s.weight i * kernel ν (s.gap i)
def wave (s : Lines) (ν : ℝ) (n : ℕ) (z : ℝ) :=
  ∑ i, s.weight i * kernel ν (s.gap i) * s.gap i^n * phase n (s.gap i*z)

def Controlled (s : Lines) (M R : ℝ) :=
  ∀ n : ℕ, Odd n → s.moment n ≤ M * Jet.grow R n

variable {s : Lines} {ν M R : ℝ}

theorem nonneg (s : Lines) (ν : ℝ) : 0 ≤ s.response ν :=
  Finset.sum_nonneg fun i _ => mul_nonneg (s.weight_nn i) (div_nonneg (s.gap_nn i) (by positivity))

theorem decreasing (s : Lines) {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    s.response v ≤ s.response u := by
  apply Finset.sum_le_sum
  intro i _
  have hi := s.weight_nn i
  have hg := s.gap_nn i
  unfold kernel
  gcongr

theorem wave_zero (s : Lines) (ν : ℝ) : s.wave ν 0 0 = s.response ν := by
  simp [wave,phase,response]

theorem wave_one (s : Lines) (ν : ℝ) : s.wave ν 1 0 = 0 := by
  simp [wave,phase]

theorem wave_next (s : Lines) (hν : 0 < ν) (n : ℕ) :
    s.wave ν (n+2) 0 - ν^2*s.wave ν n 0 = -phase n 0*s.moment (n+1) := by
  simp only [wave,phase,Pi.neg_apply,mul_zero,moment,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold kernel
  rw [pow_add,pow_succ]
  field_simp
  ring

theorem wave_deriv (s : Lines) (ν : ℝ) (n : ℕ) (z : ℝ) :
    HasDerivAt (s.wave ν n) (s.wave ν (n+1) z) z := by
  unfold wave
  apply HasDerivAt.fun_sum
  intro i _
  have h := (phase_deriv n _).comp z ((hasDerivAt_id' z).const_mul (s.gap i))
  convert h.const_mul (s.weight i * kernel ν (s.gap i) * s.gap i^n) using 1
  simp only [Function.comp_apply]
  ring

end Lines

end Lines

section LinesBound

open Real Set

namespace Lines

variable {s : Lines} {ν M R : ℝ}

theorem kernel_nn (ν : ℝ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ kernel ν x :=
  div_nonneg hx (by positivity)

theorem kernel_upper (hν : 0 < ν) {x : ℝ} : kernel ν x ≤ ν⁻¹ := by
  rw [kernel,← one_div,div_le_div_iff₀ (by positivity) hν]
  nlinarith [sq_nonneg (x-ν),sq_nonneg ν]

theorem kernel_times (hν : 0 < ν) {x : ℝ} (hx : 0 ≤ x) : kernel ν x ≤ (ν^2)⁻¹*x := by
  rw [kernel,inv_mul_eq_div]
  gcongr
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem wave_le (s : Lines) {n m : ℕ} {C : ℝ} (z : ℝ)
    (h : ∀ x : ℝ, 0 ≤ x → kernel ν x*x^n ≤ C*x^m) :
    |s.wave ν n z| ≤ C*s.moment m := by
  unfold wave moment
  rw [Finset.mul_sum]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  refine Finset.sum_le_sum fun i _ => ?_
  have hx := s.gap_nn i
  have hw := s.weight_nn i
  have hh := kernel_nn ν hx
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ s.weight i * kernel ν (s.gap i) * s.gap i^n)]
  apply le_trans (mul_le_of_le_one_right (by positivity) (phase_bound _ _))
  rw [mul_assoc,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (h _ hx) hw

def waveScale (M R ν : ℝ) := ν⁻¹*M+(ν^2)⁻¹*M*(2*R)

theorem Controlled.uniform (hs : s.Controlled M R) (hm : 0 ≤ M) (hr : 0 < R) (hν : 0 < ν)
    (n : ℕ) (z : ℝ) : |s.wave ν n z| ≤ waveScale M R ν*Jet.grow (2*R) n := by
  unfold waveScale
  rw [add_mul]
  rcases Nat.even_or_odd n with he|ho
  · have h₁ : Odd (n+1) := he.add_odd odd_one
    have h₂ := Jet.grow_add hr.le n 1
    rw [show Jet.grow (2*R) 1 = 2*R by simp [Jet.grow]] at h₂
    apply le_add_of_nonneg_of_le (by unfold Jet.grow; positivity)
    apply le_trans (s.wave_le (m:=n+1) (C:=(ν^2)⁻¹) z ?_)
    · apply le_trans (mul_le_mul_of_nonneg_left (hs (n+1) h₁) (by positivity))
      linarith only [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (ν^2)⁻¹*M by positivity)]
    intro x hx
    rw [pow_succ' x n,← mul_assoc _ x]
    exact mul_le_mul_of_nonneg_right (kernel_times hν hx) (pow_nonneg hx n)
  apply le_add_of_le_of_nonneg _ (by unfold Jet.grow; positivity)
  apply le_trans (s.wave_le (m:=n) (C:=ν⁻¹) z fun x hx =>
    mul_le_mul_of_nonneg_right (kernel_upper hν) (pow_nonneg hx n))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hs n ho).trans (mul_le_mul_of_nonneg_left
    (Jet.grow_mono hr.le (by linarith) n) hm)) (by positivity)

theorem response_match {ι : Type} {l : Filter ι} {A B : ι → Lines}
    (hm : 0 ≤ M) (hr : 0 < R) (hν : 0 < ν)
    (ha : ∀ i, (A i).Controlled M R) (hb : ∀ i, (B i).Controlled M R)
    (he : ∀ n : ℕ, Odd n → Tendsto (fun i => (A i).moment n - (B i).moment n) l (𝓝 0)) :
    Tendsto (fun i => (A i).response ν - (B i).response ν) l (𝓝 0) := by
  let F (i : ι) (n : ℕ) (z : ℝ) := (A i).wave ν n z - (B i).wave ν n z
  have hv : ∀ i n z, HasDerivAt (F i n) (F i (n+1) z) z :=
    fun i n z => ((A i).wave_deriv ν n z).sub ((B i).wave_deriv ν n z)
  have hf (i : ι) (n : ℕ) (z : ℝ) : |F i n z| ≤ 2*waveScale M R ν*Jet.grow (2*R) n := by
    apply le_trans (abs_sub _ _)
    rw [mul_assoc,two_mul]
    exact add_le_add ((ha i).uniform hm hr hν n z) ((hb i).uniform hm hr hν n z)
  have h₁ : ∀ i, F i 1 0 = 0 := by simp [F,wave_one]
  have h₂ (n : ℕ) : Tendsto (fun i => F i (n+2) 0 - ν^2*F i n 0) l (𝓝 0) := by
    have h (i : ι) :
        F i (n+2) 0 - ν^2*F i n 0 = -phase n 0*((A i).moment (n+1)-(B i).moment (n+1)) := by
      unfold F
      linear_combination (A i).wave_next hν n - (B i).wave_next hν n
    simp only [h]
    rcases Nat.even_or_odd n with hn|hn
    · simpa only [mul_zero] using (he _ (hn.add_odd odd_one)).const_mul (-phase n 0)
    simp [phase_odd hn,tendsto_const_nhds]
  simpa only [F,wave_zero] using Jet.rigidity (by unfold waveScale; positivity)
    (by positivity) hν hv hf h₁ h₂

end Lines

end LinesBound

end XY

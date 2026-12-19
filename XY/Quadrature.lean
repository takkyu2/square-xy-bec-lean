module

public import Mathlib.Analysis.Real.Pi.Bounds
public import XY.Integral

/-!
# Concavity, trapezoid bounds and exact integer certificates
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY

section Profile

open Real Set

/-- A rescaled radial integrand. The two square roots only depend on δ and e. -/
structure Profile where
  δ : ℝ
  e : ℝ
  c₀ : ℝ
  c₁ : ℝ
  c₂ : ℝ
  y : ℝ

namespace Profile

def Valid (p : Profile) : Prop := 0 ≤ p.δ ∧ 0 ≤ p.e ∧ p.δ + p.e < 1

def H (p : Profile) (x : ℝ) := p.δ*x^2
def dSq (p : Profile) (x τ : ℝ) := 1-p.H x+p.H x*τ/2
def jSq (p : Profile) (x τ : ℝ) := 1-p.H x+(p.H x)^2*τ/4-p.e
def num (p : Profile) (x τ : ℝ) := p.c₀+p.c₁*x^2+p.c₂*x^4-p.y*x*√(p.dSq x τ)
def den (p : Profile) (x τ : ℝ) := √(p.dSq x τ) * √(p.jSq x τ)
def value (p : Profile) (x τ : ℝ) := quadRatio (p.num x τ) (p.den x τ)
def avg (p : Profile) (x : ℝ) := threeMean (p.value x)
def area (p : Profile) := ∫ x in (0:ℝ)..1, p.avg x

variable {p : Profile} {x τ : ℝ}

theorem Valid.H_bounds (h : p.Valid) (hx : x ∈ Icc (0:ℝ) 1) :
    0 ≤ p.H x ∧ p.H x ≤ p.δ :=
  ⟨mul_nonneg h.1 (sq_nonneg _),mul_le_of_le_one_right h.1 (by nlinarith [hx.1,hx.2])⟩

theorem Valid.d_pos (h : p.Valid) (hx : x ∈ Icc (0:ℝ) 1) (ht : 0 ≤ τ) : 0 < p.dSq x τ :=
  add_pos_of_pos_of_nonneg (by linarith [(h.H_bounds hx).2,h.2.1,h.2.2])
    (div_nonneg (mul_nonneg (h.H_bounds hx).1 ht) (by norm_num))

theorem Valid.j_pos (h : p.Valid) (hx : x ∈ Icc (0:ℝ) 1) (ht : 0 ≤ τ) : 0 < p.jSq x τ := by
  have hh : 0 ≤ p.H x ^ 2*τ/4 := by positivity
  unfold jSq
  linarith [(h.H_bounds hx).2,h.2.2]

theorem Valid.den_pos (h : p.Valid) (hx : x ∈ Icc (0:ℝ) 1) (ht : 0 ≤ τ) : 0 < p.den x τ :=
  mul_pos (sqrt_pos.mpr (h.d_pos hx ht)) (sqrt_pos.mpr (h.j_pos hx ht))

theorem Valid.continuous (h : p.Valid) (ht : 0 ≤ τ) :
    ContinuousOn (fun x => p.value x τ) (Icc 0 1) := by
  unfold value quadRatio
  apply ContinuousOn.div
  · unfold num dSq H; fun_prop
  · unfold den dSq jSq H; fun_prop
  exact fun _ hx => (h.den_pos hx ht).ne'

theorem Valid.avg_cont (h : p.Valid) : ContinuousOn p.avg (Icc 0 1) :=
  (((h.continuous (τ:=0) le_rfl).add (h.continuous (τ:=1/2) (by norm_num))).add
    (h.continuous zero_le_one)).div_const 3

theorem Valid.integrable (h : p.Valid) :
    IntervalIntegrable p.avg MeasureTheory.volume 0 1 :=
  h.avg_cont.intervalIntegrable_of_Icc zero_le_one

theorem of_three {f g : ℝ → ℝ} (he : ∀ τ ∈ Icc (0:ℝ) 1, f τ ≤ g τ) :
    threeMean f ≤ threeMean g := by
  rw [threeMean,threeMean]
  exact div_le_div_of_nonneg_right
    (add_le_add (add_le_add (he 0 (by norm_num)) (he (1/2) (by norm_num)))
      (he 1 (by norm_num))) (by norm_num)

theorem area_interp {q r : Profile} (hp : p.Valid) (hq : q.Valid) (hr : r.Valid)
    {a b : ℝ} (hh : ∀ x ∈ Icc (0:ℝ) 1, ∀ τ ∈ Icc (0:ℝ) 1,
      p.value x τ ≤ a*q.value x τ+b*r.value x τ) :
    p.area ≤ a*q.area+b*r.area := by
  have he (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      p.avg x ≤ a*q.avg x + b*r.avg x := by
    refine (of_three (g:=fun t => a*q.value x t + b*r.value x t) (hh x hx)).trans_eq ?_
    unfold avg threeMean
    ring
  have hc := (hq.integrable.const_mul a).add (hr.integrable.const_mul b)
  have hi := intervalIntegral.integral_mono_on zero_le_one hp.integrable hc he
  rw [intervalIntegral.integral_add (hq.integrable.const_mul _) (hr.integrable.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hi
  exact hi

theorem radial_scale (p : Profile) (T : DualTest) (z : DualTest.Data) (s : ℝ)
    (hδ : p.δ = s^2) (he : p.e = 0) (hy : p.y = 4*T.b*z.1*s)
    (hp : ∀ x, T.poly z ((s*x)^2) = p.c₀+p.c₁*x^2+p.c₂*x^4) :
    (∫ x in (0:ℝ)..s, T.radial z x) = s*p.area := by
  have hv (x : ℝ) (τ : ℝ) :
      shape (T.poly z ((s*x)^2)) (4*T.b*z.1*(s*x)) ((s*x)^2) τ = p.value x τ := by
    rw [hp,shape,value,num,den,dSq,jSq,H,hy,he,hδ,mul_pow,sub_zero,
      show 4*T.b*z.1*(s*x)=4*T.b*z.1*s*x by ring]
    rfl
  have hh := intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=1) (T.radial z) s
  simp only [mul_zero,mul_one,smul_eq_mul,DualTest.radial,threeMean,hv] at hh
  exact hh.symm

end Profile

end Profile

section Chord

open Real Set

structure Chord (a b l h x : ℝ) : Prop where
  left : 0 ≤ a
  right : 0 ≤ b
  total : a+b=1
  mix : x = a*l+b*h

namespace Chord

variable {a b l h x : ℝ} (c : Chord a b l h x)
include c

theorem mem (hl : 0 ≤ l) (hle : l ≤ h) (hh : h ≤ 1) :
    x ∈ Icc l h ∧ x ∈ Icc (0:ℝ) 1 := by
  have h₁ : 0 ≤ a*(h-l) := mul_nonneg c.left (sub_nonneg.mpr hle)
  have h₂ : 0 ≤ b*(h-l) := mul_nonneg c.right (sub_nonneg.mpr hle)
  have hn : l ≤ x := by linarith [c.mix,congrArg (· * l) c.total]
  have hm : x ≤ h := by linarith [c.mix,congrArg (· * h) c.total]
  exact ⟨⟨hn,hm⟩,hl.trans hn,hm.trans hh⟩

theorem prod : a*b ≤ 1/4 := by nlinarith [c.total,sq_nonneg (a-b)]

theorem variance : a*l^2+b*h^2-x^2 = a*b*(h-l)^2 := by
  rw [c.mix]
  linear_combination -(a*l^2+b*h^2)*c.total

theorem variance_le : a*l^2+b*h^2-x^2 ≤ (h-l)^2/4 := by
  rw [c.variance]; linarith only [mul_le_mul_of_nonneg_right c.prod (sq_nonneg (h-l))]

theorem sq_le : x^2 ≤ a*l^2+b*h^2 := sub_nonneg.mp
  (c.variance.symm ▸ mul_nonneg (mul_nonneg c.left c.right) (sq_nonneg _))

theorem fourth_bounds (hl : l ∈ Icc (0:ℝ) 1) (hh : h ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (0:ℝ) 1) :
    0 ≤ a*l^4+b*h^4-x^4 ∧ a*l^4+b*h^4-x^4 ≤ 6*(a*l^2+b*h^2-x^2) := by
  let f (t : ℝ) := t^2+2*t*x+3*x^2
  have hf {t} (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ f t ∧ f t ≤ 6 := by
    unfold f
    have hx₁ := hx.1
    have ht₁ := ht.1
    exact ⟨by positivity,by nlinarith [ht.2,hx.2,sq_nonneg (t-x)]⟩
  have he : a*(l-x)+b*(h-x)=0 := by linear_combination -x*c.total - c.mix
  have h₂ : a*l^2+b*h^2-x^2 = a*(l-x)^2+b*(h-x)^2 := by
    linear_combination x^2*c.total + 2*x*he
  have h₄ : a*l^4+b*h^4-x^4 = a*(l-x)^2*f l+b*(h-x)^2*f h := by
    unfold f
    linear_combination x^4*c.total + 4*x^3*he
  rw [h₂,h₄]
  have h₁ := mul_nonneg c.left (sq_nonneg (l-x))
  have h₃ := mul_nonneg c.right (sq_nonneg (h-x))
  exact ⟨add_nonneg (mul_nonneg h₁ (hf hl).1) (mul_nonneg h₃ (hf hh).1),
    by linarith only [mul_le_mul_of_nonneg_left (hf hl).2 h₁,mul_le_mul_of_nonneg_left (hf hh).2 h₃]⟩

end Chord

end Chord

section RadialChord

open Real Set

namespace Profile

def widen (p : Profile) (E J : ℝ) : Profile := {p with e := p.e + J, c₀ := p.c₀ + E}

variable {p : Profile} {a b l h x τ : ℝ}

theorem d_chord (hp : p.Valid) (c : Chord a b l h x) (ht : τ ∈ Icc (0:ℝ) 1) :
    a*p.dSq l τ + b*p.dSq h τ ≤ p.dSq x τ := by
  have hh := mul_le_mul_of_nonneg_left c.sq_le
    (mul_nonneg hp.1 (show 0 ≤ 1-τ/2 by linarith [ht.2]))
  unfold dSq H
  linarith only [c.total,hh]

theorem j_chord (hp : p.Valid) (c : Chord a b l h x) (ht : τ ∈ Icc (0:ℝ) 1)
    (hl : l ∈ Icc (0:ℝ) 1) (hh : h ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1)
    {E J : ℝ} (hj : (h-l)^2/8 ≤ J) :
    a*(p.widen E J).jSq l τ + b*(p.widen E J).jSq h τ ≤ p.jSq x τ := by
  have hd := hp.1
  have ht0 := ht.1
  have h1 := mul_le_mul_of_nonneg_left (c.fourth_bounds hl hh hx).2
    (show 0 ≤ p.δ^2*τ/4 by positivity)
  have hm : p.δ^2*τ ≤ p.δ := by
    apply (mul_le_of_le_one_right (sq_nonneg _) ht.2).trans
    nlinarith [hp.2.1,hp.2.2]
  have h2 := mul_le_mul_of_nonneg_right
    (show 6*(p.δ^2*τ/4)-p.δ ≤ 1/2 by linarith [hp.2.1,hp.2.2])
    (sub_nonneg.mpr c.sq_le)
  simp only [widen,jSq,H]
  linarith only [c.variance_le,h1,h2,hj,congrArg (· * (1-(p.e+J))) c.total]

theorem xD_chord (hp : p.Valid) (c : Chord a b l h x) (ht : τ ∈ Icc (0:ℝ) 1)
    (hl : l ∈ Icc (0:ℝ) 1) (hh : h ∈ Icc (0:ℝ) 1) (hlh : l ≤ h) :
    a*(l*√(p.dSq l τ)) + b*(h*√(p.dSq h τ)) ≤ x*√(p.dSq x τ) := by
  have hu := sqrt_interp c.left c.right c.total (hp.d_pos hl ht.1).le
    (hp.d_pos hh ht.1).le (d_chord hp c ht)
  have hm : √(p.dSq h τ) ≤ √(p.dSq l τ) := by
    apply sqrt_le_sqrt
    have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.1 hlh 2)
      (mul_nonneg hp.1 (show 0 ≤ 1-τ/2 by linarith [ht.2]))
    unfold dSq H
    linarith only [he]
  have hn := mul_nonneg (mul_nonneg (sub_nonneg.mpr hlh) (sub_nonneg.mpr hm))
    (mul_nonneg c.left c.right)
  apply le_trans _ (mul_le_mul_of_nonneg_left hu (c.mem hl.1 hlh hh.2).2.1)
  rw [c.mix]
  linarith only [hn,congrArg (· * (a*(l*√(p.dSq l τ)) + b*(h*√(p.dSq h τ)))) c.total]

theorem radial_chord (hp : p.Valid) (c : Chord a b l h x) (ht : τ ∈ Icc (0:ℝ) 1)
    (hl : l ∈ Icc (0:ℝ) 1) (hh : h ∈ Icc (0:ℝ) 1) (hlh : l ≤ h)
    (hc : 0 ≤ p.c₂) (hy : 0 ≤ p.y) {B E J : ℝ}
    (hB : 0 ≤ B) (h₁ : -B ≤ p.c₁) (he : B*(h-l)^2/4 ≤ E)
    (hj : (h-l)^2/8 ≤ J) (hw : (p.widen E J).Valid) :
    p.value x τ ≤ a*(p.widen E J).value l τ+b*(p.widen E J).value h τ := by
  have hx := (c.mem hl.1 hlh hh.2).2
  refine quadRatio_interp (hp.den_pos hx ht.1) (hw.den_pos hl ht.1)
    (hw.den_pos hh ht.1) c.left c.right ?_ ?_
  · have h₂ := mul_nonneg hc (c.fourth_bounds hl hh hx).1
    have h₃ := mul_nonneg (show 0 ≤ p.c₁+B by linarith) (sub_nonneg.mpr c.sq_le)
    have h₄ := mul_le_mul_of_nonneg_left c.variance_le hB
    have h₅ := mul_le_mul_of_nonneg_left (xD_chord hp c ht hl hh hlh) hy
    have h₀ := congrArg (· * (p.c₀+E)) c.total
    change p.num x τ ≤ a*(p.c₀+E+p.c₁*l^2+p.c₂*l^4-p.y*l*√(p.dSq l τ)) +
      b*(p.c₀+E+p.c₁*h^2+p.c₂*h^4-p.y*h*√(p.dSq h τ))
    rw [num]
    linarith only [h₀,h₂,h₃,h₄,h₅,he]
  exact geo_interp (x:=p.dSq l τ) (y:=p.dSq h τ) (z:=p.dSq x τ) c.left c.right (hp.d_pos hl ht.1).le (hp.d_pos hh ht.1).le
    (hw.j_pos hl ht.1).le (hw.j_pos hh ht.1).le (d_chord hp c ht) (j_chord hp c ht hl hh hx hj)

end Profile

end RadialChord

section Trapezoid

open Real Set

open intervalIntegral

theorem chord_exists {l h x : ℝ} (h₀ : l < h) (hx : x ∈ Icc l h) :
    Chord ((h-x)/(h-l)) ((x-l)/(h-l)) l h x := by
  have hh := sub_pos.mpr h₀
  exact ⟨div_nonneg (sub_nonneg.mpr hx.2) hh.le,div_nonneg (sub_nonneg.mpr hx.1) hh.le,
    by field_simp; ring,by field_simp; ring⟩

theorem chord_integral {l h A B : ℝ} (hl : l < h) :
    (∫ x in l..h, (h-x)/(h-l)*A + (x-l)/(h-l)*B) = (h-l)*(A+B)/2 := by
  have he := sub_pos.mpr hl
  rw [integral_add,integral_mul_const,integral_mul_const,integral_div,integral_div,
    integral_sub,integral_sub,integral_const,integral_const,integral_id,smul_eq_mul,smul_eq_mul]
  · field_simp; ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

def stepPt (n k : ℕ) := (k:ℝ)/n
def trapWeight (n k : ℕ) : ℕ := if k = 0 ∨ k = n then 1 else 2
def trap (n : ℕ) (g : ℝ → ℝ) :=
  (∑ k ∈ Finset.range (n+1), trapWeight n k*g (stepPt n k))/(2*n)

theorem trap_identity {n : ℕ} (hn : 0 < n) (g : ℕ → ℝ) :
    (∑ k ∈ Finset.range (n+1), trapWeight n k*g k) =
      ∑ k ∈ Finset.range n, (g k+g (k+1)) := by
  have he (k : ℕ) :
      (trapWeight n k:ℝ)*g k =
      (g k - if k = 0 then g 0 else 0) + (g k - if k = n then g n else 0) := by
    by_cases h₁ : k = 0
    · simp [h₁,trapWeight,hn.ne]
    by_cases h₂ : k = n
    · simp [h₂,trapWeight,hn.ne']
    simp [trapWeight,h₁,h₂,two_mul]
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_ite_eq',
    Finset.mem_range,Nat.lt_succ_self,Nat.zero_lt_succ,ite_true]
  linarith only [Finset.sum_range_succ g n,Finset.sum_range_succ' g n]

theorem trap_bound {n : ℕ} (hn : 0 < n) {f g : ℝ → ℝ}
    (hc : ContinuousOn f (Icc 0 1))
    (he : ∀ a b l h x, Chord a b l h x → l ∈ Icc (0:ℝ) 1 → h ∈ Icc (0:ℝ) 1 →
      h-l=1/n → f x ≤ a*g l+b*g h) :
    (∫ x in (0:ℝ)..1, f x) ≤ trap n g := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hh (k : ℕ) : stepPt n (k+1)-stepPt n k = 1/n := by simp [stepPt,add_div]
  have hp (k : ℕ) : stepPt n k < stepPt n (k+1) :=
    sub_pos.mp ((show 0 < (1:ℝ)/n by positivity).trans_eq (hh k).symm)
  have hu (k : ℕ) (hk : k ≤ n) : stepPt n k ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hn'.le,(div_le_one hn').mpr (by exact_mod_cast hk)⟩
  have hi (k : ℕ) (hk : k < n) :
      IntervalIntegrable f MeasureTheory.volume (stepPt n k) (stepPt n (k+1)) :=
    (hc.mono (Icc_subset_Icc (hu k hk.le).1 (hu (k+1) hk).2)).intervalIntegrable_of_Icc (hp k).le
  have hg (k : ℕ) (hk : k ∈ Finset.range n) :
      (∫ x in stepPt n k..stepPt n (k+1), f x) ≤
      (g (stepPt n k) + g (stepPt n (k+1)))/(2*n) := by
    have hl := Finset.mem_range.mp hk
    have hx := integral_mono_on (hp k).le (hi k hl)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (fun x hx => he _ _ _ _ x (chord_exists (hp k) hx) (hu _ hl.le) (hu _ hl) (hh k))
    rw [chord_integral (hp k),hh] at hx
    exact hx.trans_eq (by ring)
  have h := Finset.sum_le_sum hg
  rw [sum_integral_adjacent_intervals hi,← Finset.sum_div,show stepPt n 0 = 0 by simp [stepPt],
    show stepPt n n = 1 from div_self hn'.ne'] at h
  rw [trap,trap_identity hn (fun k => g (stepPt n k))]
  exact h

theorem Profile.area_bound {n : ℕ} (hn : 0 < n) {p : Profile}
    (hp : p.Valid) (hc : 0 ≤ p.c₂) (hy : 0 ≤ p.y) {B E J : ℝ}
    (hB : 0 ≤ B) (h₁ : -B ≤ p.c₁) (he : B*(1/(n:ℝ))^2/4 ≤ E)
    (hj : (1/(n:ℝ))^2/8 ≤ J) (hw : (p.widen E J).Valid) :
    p.area ≤ trap n (p.widen E J).avg := by
  apply trap_bound hn hp.avg_cont
  intro a b l h x c hl hh heq
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have lh : l ≤ h := sub_nonneg.mp (by rw [heq]; positivity)
  rw [← heq] at he hj
  have ht (τ : ℝ) (hτ : τ ∈ Icc (0:ℝ) 1) :=
    radial_chord hp c hτ hl hh lh hc hy hB h₁ he hj hw
  apply (of_three (g:=fun τ => a*(p.widen E J).value l τ +
    b*(p.widen E J).value h τ) ht).trans_eq
  unfold avg threeMean
  ring

end Trapezoid

section Mesh

namespace Mesh

abbrev scale : ℕ := 100000000

/-- Eight integer iterations, with the result checked by squaring. -/
def root (m : ℕ) : ℕ :=
  let f (x : ℕ) := (x + m / x) / 2
  let x := f (f (f (f (f (f (f (f scale)))))))
  Nat.min x (m / x)

structure Rule where
  n : ℕ
  δ : ℕ
  e : ℕ

structure Node where
  d : ℕ
  w : ℕ

def Rule.den (r : Rule) := scale*r.n^2
def Rule.u (r : Rule) (i : ℕ) := r.δ*i^2
def Rule.dt (r : Rule) (i j : ℕ) := 4*r.den+r.u i*j
def Rule.db (r : Rule) (i : ℕ) := 4*r.u i
def Rule.dc (r : Rule) := 4*r.den
def Rule.jt (r : Rule) (i j : ℕ) := 8*r.den^2+(r.u i)^2*j
def Rule.jb (r : Rule) (i : ℕ) := 8*(r.u i+r.e*r.n^2)*r.den
def Rule.jc (r : Rule) := 8*r.den^2

def Rule.node (r : Rule) (i j : ℕ) : Node :=
  let d := root ((r.dt i j - r.db i)*scale^2/r.dc)
  let q := root ((r.jt i j - r.jb i)*scale^2/r.jc)
  ⟨d,scale^3/(d*q)+1⟩

def Rule.check (r : Rule) (i j : ℕ) (v : Node) : Bool :=
  (v.d^2*r.dc + r.db i*scale^2 ≤ r.dt i j*scale^2) &&
  (scale^4*r.jc + v.d^2*v.w^2*r.jb i ≤ v.d^2*v.w^2*r.jt i j)

def Rule.ok (r : Rule) (i j : ℕ) := r.check i j (r.node i j)

def Rule.pass (r : Rule) : ℕ → Bool
  | 0 => true
  | i+1 => r.pass i && r.ok i 0 && r.ok i 1 && r.ok i 2

theorem Rule.pass_iff (r : Rule) (n : ℕ) :
    r.pass n = true ↔ ∀ i < n, r.ok i 0 = true ∧ r.ok i 1 = true ∧ r.ok i 2 = true := by
  induction n with
  | zero => simp [pass]
  | succ n ih =>
    simp only [pass,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨⟨⟨h,a⟩,b⟩,c⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
      · exact h _ hi
      exact ⟨a,b,c⟩
    intro h
    obtain ⟨a,b,c⟩ := h n (Nat.lt_succ_self n)
    exact ⟨⟨⟨fun i hi => h i (Nat.lt_succ_of_lt hi),a⟩,b⟩,c⟩

variable {r : Rule} {p : Profile} {v : Node} {i j : ℕ}

structure Rule.Fits (r : Rule) (p : Profile) : Prop where
  size : 0 < r.n
  delta_eq : p.δ = (r.δ:ℝ)/scale
  gap_eq : p.e = (r.e:ℝ)/scale

theorem Rule.Fits.d_identity (h : r.Fits p) (i j : ℕ) :
    (r.dt i j:ℝ) - r.db i = (r.dc:ℝ) * p.dSq (stepPt r.n i) (j/2) := by
  have hn : (0:ℝ) < r.n := by exact_mod_cast h.size
  unfold dt db dc u den Profile.dSq Profile.H stepPt
  rw [h.delta_eq]
  push_cast
  field_simp
  ring

theorem Rule.Fits.j_identity (h : r.Fits p) (i j : ℕ) :
    (r.jt i j:ℝ) - r.jb i = (r.jc:ℝ) * p.jSq (stepPt r.n i) (j/2) := by
  have hn : (0:ℝ) < r.n := by exact_mod_cast h.size
  unfold jt jb jc u den Profile.jSq Profile.H stepPt
  rw [h.delta_eq,h.gap_eq]
  push_cast
  field_simp
  ring

theorem Rule.Fits.check_d (h : r.Fits p) (hv : r.check i j v = true) :
    (v.d:ℝ)/scale ≤ √(p.dSq (stepPt r.n i) (j/2)) := by
  have he : (v.d:ℝ)^2*r.dc+(r.db i:ℝ)*scale^2 ≤ (r.dt i j:ℝ)*scale^2 := by
    exact_mod_cast of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hv).1
  have hn := h.size
  have hc : 0 < (r.dc:ℝ) := by unfold dc den scale; positivity
  apply Real.le_sqrt_of_sq_le
  rw [div_pow,div_le_iff₀ (by unfold scale; positivity)]
  apply le_of_mul_le_mul_left _ hc
  rw [← mul_assoc,← h.d_identity]
  linear_combination he

theorem Rule.Fits.check_j (h : r.Fits p) (hv : r.check i j v = true) :
    (scale:ℝ)^4 ≤ (v.d:ℝ)^2*(v.w:ℝ)^2*p.jSq (stepPt r.n i) (j/2) := by
  have he : (scale:ℝ)^4*r.jc+(v.d:ℝ)^2*(v.w:ℝ)^2*r.jb i ≤
      (v.d:ℝ)^2*(v.w:ℝ)^2*r.jt i j := by
    exact_mod_cast of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hv).2
  have hn := h.size
  have hc : 0 < (r.jc:ℝ) := by unfold jc den scale; positivity
  apply le_of_mul_le_mul_left _ hc
  rw [mul_comm _ (p.jSq _ _),← mul_assoc,← h.j_identity]
  linear_combination he

end Mesh

end Mesh

section MeshPoint

open Real Set

namespace Mesh

variable {r : Rule} {p : Profile} {v : Node} {i j : ℕ}

theorem step_mem (h : r.Fits p) (hi : i ≤ r.n) : stepPt r.n i ∈ Icc (0:ℝ) 1 := by
  have hn := h.size
  exact ⟨by unfold stepPt; positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast hi)⟩

theorem Rule.Fits.check_weight (h : r.Fits p) (hp : p.Valid)
    (hi : i ≤ r.n) (hv : r.check i j v = true) :
    1 ≤ (v.w:ℝ)/scale * p.den (stepPt r.n i) (j/2) := by
  let J := p.jSq (stepPt r.n i) (j/2)
  have hJ : 0 < J := hp.j_pos (step_mem h hi) (by positivity)
  have hw : (scale:ℝ)^2 ≤ v.d*v.w*√J := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,sq_sqrt hJ.le,← pow_mul]
    exact h.check_j hv
  rw [Profile.den]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (h.check_d hv) (sqrt_nonneg _))
    (show 0 ≤ (v.w:ℝ)/scale by unfold scale; positivity))
  change 1 ≤ (v.w:ℝ)/scale * ((v.d:ℝ)/scale * √J)
  have hs : (0:ℝ) < scale := by norm_num [scale]
  field_simp
  exact hw.trans_eq (by ring)

def Node.sample (v : Node) (p : Profile) (x : ℝ) :=
  (v.w:ℝ)/scale * (p.c₀ + p.c₁*x^2 + p.c₂*x^4 - p.y*x*(v.d/scale))^2

theorem Rule.Fits.point_le (h : r.Fits p) (hp : p.Valid) (hy : 0 ≤ p.y)
    (hi : i ≤ r.n) (hv : r.check i j v = true) :
    p.value (stepPt r.n i) (j/2) ≤ v.sample p (stepPt r.n i) := by
  have he := h.check_weight hp hi hv
  have hpt := step_mem h hi
  have hd := hp.den_pos hpt (τ:=j/2) (by positivity)
  let X := p.c₀ + p.c₁*(stepPt r.n i)^2 + p.c₂*(stepPt r.n i)^4 -
    p.y*(stepPt r.n i)*(v.d/scale)
  have hm : p.num (stepPt r.n i) (j/2) ≤ X :=
    sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (h.check_d hv) (mul_nonneg hy hpt.1))
  have hsq : (max 0 (p.num (stepPt r.n i) (j/2)))^2 ≤ X^2 := by
    rw [← sq_abs X]
    exact pow_le_pow_left₀ (le_max_left ..) (max_le (abs_nonneg _) (hm.trans (le_abs_self X))) 2
  rw [Profile.value,quadRatio,div_le_iff₀ hd]
  apply hsq.trans
  change X^2 ≤ (v.w:ℝ)/scale*X^2*_
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg X)]

end Mesh

end MeshPoint

section MeshForm

namespace Mesh

/-- Coefficients of a quadratic form on the four parameters of a profile. -/
structure Form where
  aa : ℕ
  ab : ℕ
  ac : ℕ
  ad : ℕ
  bb : ℕ
  bc : ℕ
  bd : ℕ
  cc : ℕ
  cd : ℕ
  dd : ℕ

namespace Form

def empty : Form := ⟨0,0,0,0,0,0,0,0,0,0⟩
def plus (x y : Form) : Form :=
  ⟨x.aa+y.aa,x.ab+y.ab,x.ac+y.ac,x.ad+y.ad,x.bb+y.bb,x.bc+y.bc,
    x.bd+y.bd,x.cc+y.cc,x.cd+y.cd,x.dd+y.dd⟩

def rankOne (w a b c d : ℕ) : Form :=
  ⟨w*a*a,w*a*b,w*a*c,w*a*d,w*b*b,w*b*c,w*b*d,w*c*c,w*c*d,w*d*d⟩

def eval (m : Form) (p : Profile) :=
  m.aa*p.c₀^2 + m.bb*p.c₁^2 + m.cc*p.c₂^2 + m.dd*p.y^2 +
    2*(m.ab*p.c₀*p.c₁ + m.ac*p.c₀*p.c₂ + m.bc*p.c₁*p.c₂ -
      (m.ad*p.c₀+m.bd*p.c₁+m.cd*p.c₂)*p.y)

theorem plus_eval (x y : Form) (p : Profile) :
    (x.plus y).eval p = x.eval p + y.eval p := by
  simp only [plus,eval,Nat.cast_add]; ring

theorem rankOne_eval (w a b c d : ℕ) (p : Profile) :
    (rankOne w a b c d).eval p = w*(p.c₀*a + p.c₁*b + p.c₂*c - p.y*d)^2 := by
  simp only [rankOne,eval,Nat.cast_mul]; ring

end Form

def Node.form (v : Node) (n i : ℕ) : Form :=
  Form.rankOne (trapWeight n i * v.w) (n^4*scale) (i^2*n^2*scale)
    (i^4*scale) (v.d*i*n^3)

def factor (n : ℕ) : ℕ := n^8 * scale^3

theorem Node.form_eval (v : Node) {n : ℕ} (hn : 0 < n) (i : ℕ) (p : Profile) :
    (v.form n i).eval p = factor n * (trapWeight n i * v.sample p (stepPt n i)) := by
  have h : (0:ℝ) < scale := by norm_num [scale]
  rw [form,Form.rankOne_eval,sample,stepPt,factor]
  simp only [Nat.cast_mul,Nat.cast_pow]
  field_simp

def Rule.row (r : Rule) (i : ℕ) :=
  ((r.node i 0).form r.n i).plus
    (((r.node i 1).form r.n i).plus ((r.node i 2).form r.n i))

def Rule.total (r : Rule) : ℕ → Form
  | 0 => Form.empty
  | n+1 => (r.total n).plus (r.row n)

theorem Rule.total_eval (r : Rule) (p : Profile) (n : ℕ) :
    (r.total n).eval p = ∑ i ∈ Finset.range n, (r.row i).eval p := by
  induction n with
  | zero => simp [total,Form.eval,Form.empty]
  | succ n ih => rw [total,Form.plus_eval,ih,Finset.sum_range_succ]

end Mesh

end MeshForm

section MeshSum

namespace Mesh

variable {r : Rule} {p : Profile} {m : Form}

theorem factor_pos {n : ℕ} (hn : 0 < n) : 0 < (factor n:ℝ) := by
  unfold factor scale
  positivity

theorem Rule.row_le (h : r.Fits p) (hp : p.Valid) (hy : 0 ≤ p.y)
    (hc : r.pass (r.n+1) = true) (i : ℕ) (hi : i ∈ Finset.range (r.n+1)) :
    (3 * (factor r.n:ℝ)) * (trapWeight r.n i * p.avg (stepPt r.n i)) ≤ (r.row i).eval p := by
  have hl : i ≤ r.n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  obtain ⟨h₀,h₁,h₂⟩ := (r.pass_iff _).mp hc i (Finset.mem_range.mp hi)
  have ha := h.point_le hp hy hl (show r.check i 0 _ = true from h₀)
  have hb := h.point_le hp hy hl (show r.check i 1 _ = true from h₁)
  have hd := h.point_le hp hy hl (show r.check i 2 _ = true from h₂)
  norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,zero_div,div_self (by norm_num : (2:ℝ) ≠ 0)]
    at ha hb hd
  rw [row,Form.plus_eval,Form.plus_eval,Node.form_eval _ h.size,Node.form_eval _ h.size,
    Node.form_eval _ h.size,Profile.avg,threeMean]
  have hw : 0 ≤ (factor r.n:ℝ) * trapWeight r.n i := by positivity
  linarith only [mul_le_mul_of_nonneg_left (add_le_add ha (add_le_add hb hd)) hw]

def Form.bound (m : Form) (n : ℕ) (p : Profile) :=
  m.eval p / (6*n*factor n)

structure Rule.Certificate (r : Rule) (m : Form) : Prop where
  nodes : r.pass (r.n+1) = true
  coeffs : r.total (r.n+1) = m

theorem Rule.Certificate.trap_le (h : r.Certificate m) (hh : r.Fits p)
    (hp : p.Valid) (hy : 0 ≤ p.y) : trap r.n p.avg ≤ m.bound r.n p := by
  have he := Finset.sum_le_sum (row_le hh hp hy h.nodes)
  rw [← Finset.mul_sum,← total_eval,h.coeffs] at he
  rw [trap,Form.bound]
  have hn := hh.size
  have ht := factor_pos hn
  field_simp
  linarith only [he]

theorem Rule.Certificate.area_le (h : r.Certificate m)
    (hp : p.Valid) (hc : 0 ≤ p.c₂) (hy : 0 ≤ p.y) {B E J : ℝ}
    (hB : 0 ≤ B) (h₁ : -B ≤ p.c₁) (he : B*(1/(r.n:ℝ))^2/4 ≤ E)
    (hj : (1/(r.n:ℝ))^2/8 ≤ J) (hw : (p.widen E J).Valid)
    (hh : r.Fits (p.widen E J)) :
    p.area ≤ m.bound r.n (p.widen E J) :=
  (Profile.area_bound hh.size hp hc hy hB h₁ he hj hw).trans (h.trap_le hh hw hy)

end Mesh

end MeshSum

section Nodes

namespace Mesh

def middleRule : Rule := ⟨128,96040000,800⟩

def middleForm : Form :=
  ⟨98763584714720615503925084160000000000000000,
   50901750376800007078291701760000000000000000,
   37778496344291362320689397760000000000000000,
   41475443836597711765773952894789222400000000,
   37778496344291362320689397760000000000000000,
   30927780115078976772986306560000000000000000,
   24135851530430339923906663370719232000000000,
   26545683730587990367317047260000000000000000,
   17564467924431508098674498845697638400000000,
   20476316829301935460692432577941759481348096⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem middle_cert : middleRule.Certificate middleForm := by
  constructor
  · decide +kernel
  · rfl

def lower1LeftRule : Rule := ⟨32,0,2272500⟩

def lower1LeftForm : Form :=
  ⟨213546601581512459550720000000000000000,
   71216957461021977477120000000000000000,
   42778827395541164359680000000000000000,
   106773300790756229775360000000000000000,
   42778827395541164359680000000000000000,
   30610894232758009528320000000000000000,
   53438785796154851328000000000000000000,
   23866332916826490722880000000000000000,
   35677975627054196981760000000000000000,
   71216957461021977477120000000000000000⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem lower1Left_cert : lower1LeftRule.Certificate lower1LeftForm := by
  constructor
  · decide +kernel
  · rfl

def lower1RightRule : Rule := ⟨32,60084800,2272500⟩

def lower1RightForm : Form :=
  ⟨270644437774257325342720000000000000000,
   108415090627549677486080000000000000000,
   70702090019196045885440000000000000000,
   129728403934205521180220823961600000000,
   70702090019196045885440000000000000000,
   53092475923561306542080000000000000000,
   69475197205910026087879514521600000000,
   42751338730823313417140000000000000000,
   48080928543848680167322491289600000000,
   75713673707172321920052946130522079232⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem lower1Right_cert : lower1RightRule.Certificate lower1RightForm := by
  constructor
  · decide +kernel
  · rfl

def lower2LeftRule : Rule := ⟨32,53259300,566500⟩

def lower2LeftForm : Form :=
  ⟨258132573496414516019200000000000000000,
   100431042796871850393600000000000000000,
   64609339057824595968000000000000000000,
   124580850146249699019413730099200000000,
   64609339057824595968000000000000000000,
   48113533823643860275200000000000000000,
   65953892868784002499861073100800000000,
   38518311141041134049700000000000000000,
   45351940131284761846491132723200000000,
   74089796872834631703483167795572637696⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem lower2Left_cert : lower2LeftRule.Certificate lower2LeftForm := by
  constructor
  · decide +kernel
  · rfl

def lower2RightRule : Rule := ⟨32,83021850,566500⟩

def lower2RightForm : Form :=
  ⟨314249942987966177607680000000000000000,
   141584911340930869493760000000000000000,
   97842116890336281231360000000000000000,
   143615948206546596646929144217600000000,
   97842116890336281231360000000000000000,
   76282637739531152117760000000000000000,
   80207085951355854712654004224000000000,
   63122939066896161384660000000000000000,
   56893861639985922418141305241600000000,
   76985733202334082793884848420600938496⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem lower2Right_cert : lower2RightRule.Certificate lower2RightForm := by
  constructor
  · decide +kernel
  · rfl

def lower3LeftRule : Rule := ⟨32,78397600,136500⟩

def lower3LeftForm : Form :=
  ⟨300497816641745065082880000000000000000,
   131180292288181289615360000000000000000,
   89201377588505823150080000000000000000,
   139140533544443463445132188057600000000,
   89201377588505823150080000000000000000,
   68799099065198926069760000000000000000,
   76808458415523004878296186880000000000,
   56473276348997009098880000000000000000,
   54098276488588971256400943513600000000,
   76115671527122415231544683204064575488⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem lower3Left_cert : lower3LeftRule.Certificate lower3LeftForm := by
  constructor
  · decide +kernel
  · rfl

def lower3RightRule : Rule := ⟨32,92450000,136500⟩

def lower3RightForm : Form :=
  ⟨352250312085914821591040000000000000000,
   173131325917395177963520000000000000000,
   125427356673054154424320000000000000000,
   153260296004142255413130795417600000000,
   125427356673054154424320000000000000000,
   101101551022301915115520000000000000000,
   88046121988571671539062774169600000000,
   85862375192723144237020000000000000000,
   63603515866310753120271473049600000000,
   77806611999356758014448442483962544128⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem lower3Right_cert : lower3RightRule.Certificate lower3RightForm := by
  constructor
  · decide +kernel
  · rfl

end Mesh

end Nodes

section ScoreArea

open Real Set


theorem Profile.Valid.area_nonneg {p : Profile} (hp : p.Valid) : 0 ≤ p.area := by
  apply intervalIntegral.integral_nonneg zero_le_one
  intro x hx
  have h (τ : ℝ) (ht : 0 ≤ τ) : 0 ≤ p.value x τ :=
    quadRatio_nonneg _ (hp.den_pos hx ht)
  rw [avg,threeMean]
  exact div_nonneg (add_nonneg (add_nonneg (h 0 le_rfl) (h (1/2) (by norm_num)))
    (h 1 zero_le_one)) (by norm_num)

def Pays (s b v : ℝ) (p : Profile) : Prop := s*p.area ≤ 8*b*π*v

namespace Pays

variable {s b v v₁ v₂ a c : ℝ} {p q r : Profile}

theorem of_bound (hs : 0 ≤ s) (hb : 0 < b) (hp : p.Valid)
    {m : ℝ} (hm : p.area ≤ m) (hv : s*m ≤ 8*b*(314159/100000)*v) : Pays s b v p := by
  have hl := (mul_le_mul_of_nonneg_left hm hs).trans hv
  have hn := nonneg_of_mul_nonneg_right
    ((mul_nonneg hs hp.area_nonneg).trans hl) (by positivity)
  exact hl.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by linarith only [Real.pi_gt_d20]) (by positivity)) hn)

theorem interp (h₁ : Pays s b v₁ q) (h₂ : Pays s b v₂ r) (hs : 0 ≤ s) (hb : 0 < b)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hv : a*v₁+c*v₂ ≤ v)
    (hi : p.area ≤ a*q.area + c*r.area) : Pays s b v p := by
  unfold Pays at *
  linarith only [mul_le_mul_of_nonneg_left hi hs,mul_le_mul_of_nonneg_left h₁ ha,
    mul_le_mul_of_nonneg_left h₂ hc,mul_le_mul_of_nonneg_left hv
    (show 0 ≤ 8*b*π by positivity)]

theorem fixed_roots (h₁ : Pays s b v₁ q) (h₂ : Pays s b v₂ r) (hs : 0 ≤ s) (hb : 0 < b)
    (hp : p.Valid) (hq : q.Valid) (hr : r.Valid)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (he : a+c=1) (hv : a*v₁+c*v₂ ≤ v)
    (hqδ : q.δ=p.δ) (hrδ : r.δ=p.δ) (hqe : q.e=p.e) (hre : r.e=p.e)
    (hn : ∀ x ∈ Icc (0:ℝ) 1, ∀ τ ∈ Icc (0:ℝ) 1,
      p.num x τ ≤ a*q.num x τ + c*r.num x τ) : Pays s b v p := by
  refine interp h₁ h₂ hs hb ha hc hv (Profile.area_interp hp hq hr ?_)
  intro x hx τ ht
  refine quadRatio_interp (hp.den_pos hx ht.1) (hq.den_pos hx ht.1) (hr.den_pos hx ht.1)
    ha hc (hn x hx τ ht) ?_
  simp only [Profile.den,Profile.dSq,Profile.jSq,Profile.H,hqδ,hrδ,hqe,hre,← add_mul,he,one_mul]
  exact le_rfl

end Pays

end ScoreArea

end XY

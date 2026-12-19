module

public import XY.Quadrature
public import XY.TrialEstimate

/-!
# Rescaled integral estimates up to density 5/16
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY

section Strip

open Real Set

namespace Low

structure Strip where
  l : ℝ
  h : ℝ
  L : ℝ
  b : ℝ
  S : ℝ
  e : ℝ
  E : ℝ
  U : ℝ
  V : ℝ

namespace Strip

def c (s : Strip) := s.S^2
def cap (s : Strip) := s.c-1/100000
def R (s : Strip) := s.c/(s.U+s.V)

structure Good (s : Strip) : Prop where
  lo : 0 ≤ s.l
  sep : s.l < s.h
  hi : s.h ≤ 5/16
  slope : 0 < s.L
  price : 0 < s.b
  rad : 0 < s.S
  cap_pos : 0 < s.cap
  value : s.L*s.cap < 5
  budget : s.c*(s.L+4*s.b^2) ≤ 3
  gap : s.c*s.h + s.e + 1/8000 < 1
  left : 0 < s.U
  right : 0 < s.V
  sq_l : s.U^2 ≤ 1-s.c*s.l
  sq_h : s.V^2 ≤ 1-s.c*s.h
  j : (s.c*(s.h-s.l))^2/16 ≤ s.e
  d : (s.h-s.l)^2*(8*s.b^2+2*s.b*s.S*s.R) ≤ s.E

def Z (r q : ℝ) := (1-2*r)^2-4*(r-q*r^2)^2
def M (r q y : ℝ) := 16-8*q*r-y*(1-2*r)-16*q*r^2*(2-q*r)

def profile (s : Strip) (r q y : ℝ) : Profile :=
  ⟨s.c*r,0,s.L*s.cap+s.b^2*M r q y,s.c*(-s.L+4*s.b^2*Z r q),0,4*s.b*(1-2*r)*s.S⟩

def pad (s : Strip) (r q y : ℝ) := (s.profile r q y).widen s.E s.e
def grid (s : Strip) (r q y : ℝ) := (s.pad r q y).widen (3/4000) (1/8000)
def net (s : Strip) (r q y : ℝ) :=
  s.L*(s.cap-q) - s.b^2*(1-2*r)*(y-4*q) - (1-q*r)/2 - 1/1000
def Fits (s : Strip) (r q y : ℝ) := Pays s.S s.b (s.net r q y) (s.pad r q y)
def covers (s : Strip) (r : ℝ) :=
  ∀ q ∈ Icc (0:ℝ) (lossQ s.h), ∀ y ∈ Icc (4*q) (18*lossQ (3*s.h/2)-8*q), s.Fits r q y

variable {s : Strip} {r q y : ℝ}

theorem Z_expansion (r q : ℝ) : Z r q = 1-4*r+8*q*r^3-4*q^2*r^4 := by
  unfold Z
  ring

theorem Z_lower (hr : r ∈ Icc (0:ℝ) (5/16)) (hq : q ∈ Icc (0:ℝ) 1) :
    -1 ≤ Z r q := by
  have hh : q*r ≤ 1 := (mul_le_of_le_one_left hr.1 hq.2).trans (by linarith [hr.2])
  have hx := hr.1
  have hy := hq.1
  rw [Z_expansion]
  linarith only [hr.2,mul_nonneg (show 0 ≤ 2-q*r by linarith) (show 0 ≤ q*r^3 by positivity)]

namespace Good

variable (g : s.Good) (hr : r ∈ Icc s.l s.h)
include g

theorem c_pos : 0 < s.c := pow_pos g.rad 2
theorem e_nonneg : 0 ≤ s.e := (by positivity : 0 ≤ (s.c*(s.h-s.l))^2/16).trans g.j
theorem R_pos : 0 < s.R := div_pos g.c_pos (add_pos g.left g.right)
theorem left_mem : s.l ∈ Icc s.l s.h := ⟨le_rfl,g.sep.le⟩
theorem right_mem : s.h ∈ Icc s.l s.h := ⟨g.sep.le,le_rfl⟩

include hr

theorem range : r ∈ Icc (0:ℝ) (5/16) := ⟨g.lo.trans hr.1,hr.2.trans g.hi⟩
theorem small : s.c*r+s.e+1/8000 < 1 := by
  linarith only [mul_le_mul_of_nonneg_left hr.2 g.c_pos.le,g.gap]
theorem valid (q y : ℝ) : (s.profile r q y).Valid :=
  ⟨mul_nonneg g.c_pos.le (g.range hr).1,le_rfl,by
    change s.c*r+0 < 1
    linarith only [g.small hr,g.e_nonneg]⟩
theorem valid_pad (q y : ℝ) : (s.pad r q y).Valid := by
  change 0 ≤ s.c*r ∧ 0 ≤ 0+s.e ∧ s.c*r+(0+s.e) < 1
  exact ⟨mul_nonneg g.c_pos.le (g.range hr).1,by linarith [g.e_nonneg],
    by linarith [g.small hr]⟩
theorem valid_grid (q y : ℝ) : (s.grid r q y).Valid := by
  change 0 ≤ s.c*r ∧ 0 ≤ 0+s.e+1/8000 ∧ s.c*r+(0+s.e+1/8000) < 1
  exact ⟨mul_nonneg g.c_pos.le (g.range hr).1,by linarith [g.e_nonneg],
    by linarith [g.small hr]⟩

theorem checked {rule : Mesh.Rule} {m : Mesh.Form}
    (hc : rule.Certificate m) (hn : rule.n = 32)
    (hf : rule.Fits (s.grid r q y)) (hq : q ∈ Icc (0:ℝ) 1)
    (hv : s.S*m.bound 32 (s.grid r q y) ≤ 8*s.b*(314159/100000)*s.net r q y) :
    s.Fits r q y := by
  rw [← hn] at hv
  refine Pays.of_bound g.rad.le g.price (g.valid_pad hr _ _)
    (hc.area_le (g.valid_pad hr _ _) le_rfl ?_ (B:=3) (by norm_num) ?_ ?_ ?_
      (g.valid_grid hr _ _) hf) hv
  · change 0 ≤ 4*s.b*(1-2*r)*s.S
    have := g.price
    have := g.rad
    have hd : 0 ≤ 1-2*r := by linarith [(g.range hr).2]
    positivity
  · change -3 ≤ s.c*(-s.L+4*s.b^2*Z r q)
    linarith only [g.budget,mul_le_mul_of_nonneg_left (Z_lower (g.range hr) hq)
      (show 0 ≤ s.c*s.b^2 from mul_nonneg g.c_pos.le (sq_nonneg _))]
  · rw [hn]; norm_num
  rw [hn]; norm_num

end Good
end Strip
end Low

end Strip

section Vertices

open Real Set

namespace Low

theorem loss_range {x : ℝ} (hx : x ∈ Icc (0:ℝ) (1/2)) :
    3/4 ≤ lossQ x ∧ lossQ x ≤ 1 := by
  unfold lossQ
  constructor <;> nlinarith [hx.1,hx.2]

theorem loss_mono {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ 1/2) :
    lossQ x ≤ lossQ y := by
  unfold lossQ
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ 1-x-y by linarith)]

namespace Strip

variable {s : Strip} {r q y u v l h a b : ℝ}

theorem net_affine (s : Strip) (r : ℝ) (cq : Chord a b l h q) (cy : Chord a b u v y) :
    a*s.net r l u+b*s.net r h v = s.net r q y := by
  unfold net
  linear_combination (s.L*s.cap-1/2-1/1000)*cq.total +
    (s.L-4*s.b^2*(1-2*r)-r/2)*cq.mix + s.b^2*(1-2*r)*cy.mix

namespace Good

variable (g : s.Good) (hr : r ∈ Icc s.l s.h)
include g

theorem Qrange : 3/4 ≤ lossQ s.h ∧ lossQ s.h ≤ 1 :=
  loss_range ⟨g.lo.trans g.sep.le,by linarith [g.hi]⟩

theorem Qpos : 0 < lossQ s.h := by linarith [g.Qrange.1]

theorem y_order (hq : q ≤ lossQ s.h) : 4*q < 18*lossQ (3*s.h/2)-8*q := by
  have hh := loss_range (x:=3*s.h/2) ⟨by linarith [g.lo,g.sep],by linarith [g.hi]⟩
  linarith [g.Qrange.2]

include hr

set_option maxHeartbeats 1000000 in
theorem convex_num (cq : Chord a b l h q) (cy : Chord a b u v y)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (τ : ℝ) :
    (s.pad r q y).num x τ ≤ a*(s.pad r l u).num x τ+b*(s.pad r h v).num x τ := by
  let A := s.b^2*(-8*r-32*r^2+32*s.c*r^3*x^2)
  let B := -s.b^2*(1-2*r)
  let C := (s.pad r 0 0).num x τ
  let W := 16*s.b^2*r^3*(1-s.c*r*x^2)
  have he (t w : ℝ) : (s.pad r t w).num x τ = C+A*t+B*w+W*t^2 := by
    simp only [C,A,B,W,pad,Profile.widen,Profile.num,profile,Profile.dSq,Profile.H,
      Z_expansion,M]
    ring
  have hs : s.c*r*x^2 ≤ s.c*r := (g.valid hr q y).H_bounds hx |>.2
  have hn := (g.range hr).1
  have hh : 0 ≤ 1-s.c*r*x^2 := by linarith [g.small hr,g.e_nonneg]
  have hw : 0 ≤ W := by unfold W; positivity
  rw [he,he,he]
  linarith only [congrArg (· * C) cq.total,congrArg (· * A) cq.mix,
    congrArg (· * B) cy.mix,mul_le_mul_of_nonneg_left cq.sq_le hw]

theorem line (cq : Chord a b l h q) (cy : Chord a b u v y)
    (hl : s.Fits r l u) (hh : s.Fits r h v) : s.Fits r q y :=
  Pays.fixed_roots hl hh g.rad.le g.price (g.valid_pad hr _ _) (g.valid_pad hr _ _)
    (g.valid_pad hr _ _) cq.left cq.right cq.total (net_affine s r cq cy).le
    rfl rfl rfl rfl (fun _ hx τ _ => g.convex_num hr cq cy hx τ)

theorem of_vertices
    (h₁ : s.Fits r 0 0) (h₂ : s.Fits r 0 (18*lossQ (3*s.h/2)))
    (h₃ : s.Fits r (lossQ s.h) (4*lossQ s.h))
    (h₄ : s.Fits r (lossQ s.h) (18*lossQ (3*s.h/2)-8*lossQ s.h)) :
    s.covers r := by
  intro q hq y hy
  have cq := chord_exists g.Qpos hq
  have cy := chord_exists (g.y_order hq.2) hy
  apply g.line hr ⟨cy.left,cy.right,cy.total,by rw [← add_mul,cy.total,one_mul]⟩ cy
  · exact g.line hr cq ⟨cq.left,cq.right,cq.total,by linear_combination 4*cq.mix⟩ h₁ h₃
  exact g.line hr cq ⟨cq.left,cq.right,cq.total,by
    linear_combination -8*cq.mix - 18*lossQ (3*s.h/2)*cq.total⟩ h₂ h₄

end Good
end Strip
end Low

end Vertices

section StripCalc

open Real Set

namespace Low

open Strip

def strip1 : Strip := ⟨0,17/100,9/20,19/100,47/25,113/5000,27/500,1,63/100⟩

theorem strip1_good : strip1.Good := by
  constructor <;> norm_num [strip1,Strip.R,Strip.cap,Strip.c]

set_option maxHeartbeats 3000000 in
theorem strip1_left : strip1.covers strip1.l := by
  apply strip1_good.of_vertices strip1_good.left_mem
  all_goals
    refine strip1_good.checked strip1_good.left_mem Mesh.lower1Left_cert rfl ?_ ?_ ?_
    · constructor <;> norm_num [Mesh.lower1LeftRule,Mesh.scale,Strip.grid,Strip.pad,Profile.widen,
        Strip.profile,strip1,Strip.c]
    · norm_num [lossQ,strip1]
    norm_num [Mesh.Form.bound,Mesh.factor,Mesh.scale,Mesh.Form.eval,Mesh.lower1LeftForm,
      Strip.grid,Strip.pad,Profile.widen,Strip.profile,Strip.M,Strip.Z,Strip.net,Strip.cap,Strip.c,strip1,lossQ]

set_option maxHeartbeats 3000000 in
theorem strip1_right : strip1.covers strip1.h := by
  apply strip1_good.of_vertices strip1_good.right_mem
  all_goals
    refine strip1_good.checked strip1_good.right_mem Mesh.lower1Right_cert rfl ?_ ?_ ?_
    · constructor <;> norm_num [Mesh.lower1RightRule,Mesh.scale,Strip.grid,Strip.pad,Profile.widen,
        Strip.profile,strip1,Strip.c]
    · norm_num [lossQ,strip1]
    norm_num [Mesh.Form.bound,Mesh.factor,Mesh.scale,Mesh.Form.eval,Mesh.lower1RightForm,
      Strip.grid,Strip.pad,Profile.widen,Strip.profile,Strip.M,Strip.Z,Strip.net,Strip.cap,Strip.c,strip1,lossQ]

def strip2 : Strip := ⟨17/100,53/200,23/50,19/100,177/100,277/50000,41/2000,68/100,41/100⟩

theorem strip2_good : strip2.Good := by
  constructor <;> norm_num [strip2,Strip.R,Strip.cap,Strip.c]

set_option maxHeartbeats 3000000 in
theorem strip2_left : strip2.covers strip2.l := by
  apply strip2_good.of_vertices strip2_good.left_mem
  all_goals
    refine strip2_good.checked strip2_good.left_mem Mesh.lower2Left_cert rfl ?_ ?_ ?_
    · constructor <;> norm_num [Mesh.lower2LeftRule,Mesh.scale,Strip.grid,Strip.pad,Profile.widen,
        Strip.profile,strip2,Strip.c]
    · norm_num [lossQ,strip2]
    norm_num [Mesh.Form.bound,Mesh.factor,Mesh.scale,Mesh.Form.eval,Mesh.lower2LeftForm,
      Strip.grid,Strip.pad,Profile.widen,Strip.profile,Strip.M,Strip.Z,Strip.net,Strip.cap,Strip.c,strip2,lossQ]

set_option maxHeartbeats 3000000 in
theorem strip2_right : strip2.covers strip2.h := by
  apply strip2_good.of_vertices strip2_good.right_mem
  all_goals
    refine strip2_good.checked strip2_good.right_mem Mesh.lower2Right_cert rfl ?_ ?_ ?_
    · constructor <;> norm_num [Mesh.lower2RightRule,Mesh.scale,Strip.grid,Strip.pad,Profile.widen,
        Strip.profile,strip2,Strip.c]
    · norm_num [lossQ,strip2]
    norm_num [Mesh.Form.bound,Mesh.factor,Mesh.scale,Mesh.Form.eval,Mesh.lower2RightForm,
      Strip.grid,Strip.pad,Profile.widen,Strip.profile,Strip.M,Strip.Z,Strip.net,Strip.cap,Strip.c,strip2,lossQ]

def strip3 : Strip := ⟨53/200,5/16,49/100,39/200,43/25,31/25000,7/1000,46/100,27/100⟩

theorem strip3_good : strip3.Good := by
  constructor <;> norm_num [strip3,Strip.R,Strip.cap,Strip.c]

set_option maxHeartbeats 3000000 in
theorem strip3_left : strip3.covers strip3.l := by
  apply strip3_good.of_vertices strip3_good.left_mem
  all_goals
    refine strip3_good.checked strip3_good.left_mem Mesh.lower3Left_cert rfl ?_ ?_ ?_
    · constructor <;> norm_num [Mesh.lower3LeftRule,Mesh.scale,Strip.grid,Strip.pad,Profile.widen,
        Strip.profile,strip3,Strip.c]
    · norm_num [lossQ,strip3]
    norm_num [Mesh.Form.bound,Mesh.factor,Mesh.scale,Mesh.Form.eval,Mesh.lower3LeftForm,
      Strip.grid,Strip.pad,Profile.widen,Strip.profile,Strip.M,Strip.Z,Strip.net,Strip.cap,Strip.c,strip3,lossQ]

set_option maxHeartbeats 3000000 in
theorem strip3_right : strip3.covers strip3.h := by
  apply strip3_good.of_vertices strip3_good.right_mem
  all_goals
    refine strip3_good.checked strip3_good.right_mem Mesh.lower3Right_cert rfl ?_ ?_ ?_
    · constructor <;> norm_num [Mesh.lower3RightRule,Mesh.scale,Strip.grid,Strip.pad,Profile.widen,
        Strip.profile,strip3,Strip.c]
    · norm_num [lossQ,strip3]
    norm_num [Mesh.Form.bound,Mesh.factor,Mesh.scale,Mesh.Form.eval,Mesh.lower3RightForm,
      Strip.grid,Strip.pad,Profile.widen,Strip.profile,Strip.M,Strip.Z,Strip.net,Strip.cap,Strip.c,strip3,lossQ]

end Low

end StripCalc

section StripPoly

open Real Set

namespace Low.Strip

variable {s : Strip} {r q y a b x τ : ℝ}

theorem cubic {l h : ℝ} (c : Chord a b l h r)
    (hl : l ∈ Icc (0:ℝ) (5/16)) (hh : h ∈ Icc (0:ℝ) (5/16))
    (hr : r ∈ Icc (0:ℝ) (5/16)) :
    0 ≤ a*l^3+b*h^3-r^3 ∧ a*l^4+b*h^4-r^4 ≤ 2*(a*l^3+b*h^3-r^3) := by
  let f (t : ℝ) := t^2+2*t*r+3*r^2
  have hx {t : ℝ} (ht : t ∈ Icc (0:ℝ) (5/16)) :
      0 ≤ t+2*r ∧ f t ≤ 2*(t+2*r) := by
    unfold f
    constructor <;> nlinarith [hr.1,hr.2,ht.1,ht.2,sq_nonneg (t-r)]
  have he : a*(l-r)+b*(h-r)=0 := by linear_combination -r*c.total - c.mix
  have h₃ : a*l^3+b*h^3-r^3 = a*(l-r)^2*(l+2*r)+b*(h-r)^2*(h+2*r) := by
    linear_combination r^3*c.total + 3*r^2*he
  have h₄ : a*l^4+b*h^4-r^4 = a*(l-r)^2*f l+b*(h-r)^2*f h := by
    unfold f
    linear_combination r^4*c.total + 4*r^3*he
  rw [h₃,h₄]
  have ha := mul_nonneg c.left (sq_nonneg (l-r))
  have hb := mul_nonneg c.right (sq_nonneg (h-r))
  exact ⟨add_nonneg (mul_nonneg ha (hx hl).1) (mul_nonneg hb (hx hh).1),
    by linarith only [mul_le_mul_of_nonneg_left (hx hl).2 ha,
      mul_le_mul_of_nonneg_left (hx hh).2 hb]⟩

theorem affine (s : Strip) (q y : ℝ) (c : Chord a b s.l s.h r) :
    a*s.net s.l q y+b*s.net s.h q y = s.net r q y := by
  unfold net
  linear_combination (s.L*(s.cap-q)-s.b^2*(y-4*q)-1/2-1/1000)*c.total -
    (2*s.b^2*(y-4*q)+q/2)*c.mix

namespace Good

variable (g : s.Good) (hr : r ∈ Icc s.l s.h) (ch : Chord a b s.l s.h r)
include g hr ch

theorem Z_convex (hq : q ∈ Icc (0:ℝ) 1) : Z r q ≤ a*Z s.l q + b*Z s.h q := by
  obtain ⟨h₁,h₂⟩ := cubic ch (g.range g.left_mem) (g.range g.right_mem) (g.range hr)
  have hn := mul_le_mul_of_nonneg_left h₂ hq.1
  have hv := mul_le_of_le_one_left h₁ hq.2
  have hh : q*(a*s.l^4+b*s.h^4-r^4) ≤ 2*(a*s.l^3+b*s.h^3-r^3) := by
    linarith only [hn,hv]
  rw [Z_expansion,Z_expansion,Z_expansion]
  linarith only [ch.total,ch.mix,mul_le_mul_of_nonneg_left hh hq.1]

theorem M_interp (hq : q ∈ Icc (0:ℝ) 1) (y : ℝ) :
    M r q y ≤ a*M s.l q y + b*M s.h q y + 8*(s.h-s.l)^2 := by
  have h₁ := (cubic ch (g.range g.left_mem) (g.range g.right_mem) (g.range hr)).1
  have h₂ := mul_le_mul_of_nonneg_left ch.variance_le hq.1
  have h₃ := mul_le_of_le_one_left (sq_nonneg (s.h-s.l)) hq.2
  unfold M
  linarith only [h₂,h₃,mul_nonneg (sq_nonneg q) h₁,congrArg (· * (16-y)) ch.total,
    congrArg (· * (2*y-8*q)) ch.mix]

end Good
end Low.Strip

end StripPoly

section StripRoot

open Real Set

namespace Low.Strip

variable {s : Strip} {r q y a b x τ : ℝ}

def D2 (s : Strip) (r x τ : ℝ) := 1-s.c*r*x^2+s.c*r*x^2*τ/2
def D (s : Strip) (r x τ : ℝ) := √(s.D2 r x τ)

theorem D2_interp (ch : Chord a b s.l s.h r) (x τ : ℝ) :
    a*s.D2 s.l x τ + b*s.D2 s.h x τ ≤ s.D2 r x τ := by
  unfold D2
  apply le_of_eq
  linear_combination ch.total + s.c*x^2*(1-τ/2)*ch.mix

namespace Good

variable (g : s.Good) (hr : r ∈ Icc s.l s.h) (ch : Chord a b s.l s.h r)
  (hx : x ∈ Icc (0:ℝ) 1) (ht : τ ∈ Icc (0:ℝ) 1)

include g hx ht

theorem D2_lower (h : r ∈ Icc s.l s.h) : 1-s.c*r ≤ s.D2 r x τ := by
  have hc := g.c_pos
  have h₁ := (g.range h).1
  have h₂ := ht.1
  have h₃ := (g.valid h 0 0).H_bounds hx
  change 0 ≤ s.c*r*x^2 ∧ s.c*r*x^2 ≤ s.c*r at h₃
  unfold D2
  linarith only [h₃.2,mul_nonneg h₃.1 h₂]

theorem D2_pos (h : r ∈ Icc s.l s.h) : 0 < s.D2 r x τ :=
  (g.valid h 0 0).d_pos hx ht.1

theorem D_diff : s.D s.l x τ-s.D s.h x τ ≤ s.R*(s.h-s.l) := by
  have hu : s.U ≤ s.D s.l x τ := le_sqrt_of_sq_le (g.sq_l.trans (g.D2_lower hx ht g.left_mem))
  have hv : s.V ≤ s.D s.h x τ := le_sqrt_of_sq_le (g.sq_h.trans (g.D2_lower hx ht g.right_mem))
  have hh := add_pos g.left g.right
  have hp := hh.trans_le (add_le_add hu hv)
  have hc := mul_pos g.c_pos (sub_pos.mpr g.sep)
  apply le_of_mul_le_mul_left _ hp
  apply le_trans _ (mul_le_mul_of_nonneg_right (add_le_add hu hv)
    (mul_pos g.R_pos (sub_pos.mpr g.sep)).le)
  rw [← mul_assoc,show (s.U+s.V)*s.R = s.c from mul_div_cancel₀ _ hh.ne']
  rw [← sq_sub_sq, D,D,sq_sqrt (g.D2_pos hx ht g.left_mem).le,
    sq_sqrt (g.D2_pos hx ht g.right_mem).le]
  have hx' : 0 ≤ x^2*(1-τ/2) ∧ x^2*(1-τ/2) ≤ 1 := by
    refine ⟨mul_nonneg (sq_nonneg _) (by linarith [ht.2]),?_⟩
    exact (mul_le_of_le_one_right (sq_nonneg _) (by linarith [ht.1])).trans
      (by nlinarith [hx.1,hx.2])
  unfold D2
  linarith only [mul_le_of_le_one_right hc.le hx'.2]

include ch

theorem J_interp (q y : ℝ) :
    a*(s.pad s.l q y).jSq x τ+b*(s.pad s.h q y).jSq x τ ≤ (s.profile r q y).jSq x τ := by
  have ht0 := ht.1
  have h₁ := mul_le_mul_of_nonneg_left ch.variance_le
    (show 0 ≤ s.c^2*x^4*τ by positivity)
  have h₂ := mul_le_of_le_one_right (sq_nonneg (s.c*(s.h-s.l)))
    (show x^4*τ ≤ 1 from (mul_le_of_le_one_right (by positivity) ht.2).trans
      (pow_le_one₀ hx.1 hx.2))
  simp only [Profile.jSq,Profile.H,pad,Profile.widen,profile]
  linarith only [h₁,h₂,g.j,congrArg (· * (1-s.e)) ch.total,congrArg (· * (s.c*x^2)) ch.mix]

include hr

theorem D_interp :
    a*((1-2*s.l)*s.D s.l x τ)+b*((1-2*s.h)*s.D s.h x τ) ≤
      (1-2*r)*s.D r x τ + (s.h-s.l)^2*s.R/2 := by
  have h₁ := sqrt_interp ch.left ch.right ch.total (g.D2_pos hx ht g.left_mem).le
    (g.D2_pos hx ht g.right_mem).le (D2_interp ch x τ)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1-2*r by linarith [(g.range hr).2])
  have h₃ := mul_le_mul_of_nonneg_left (g.D_diff hx ht)
    (mul_nonneg (mul_nonneg ch.left ch.right) (sub_nonneg.mpr g.sep.le))
  have h₄ := mul_le_mul_of_nonneg_right ch.prod (mul_nonneg (sq_nonneg (s.h-s.l)) g.R_pos.le)
  change (1-2*r)*(a*s.D s.l x τ + b*s.D s.h x τ) ≤ (1-2*r)*s.D r x τ at h₂
  have he := congrArg (· * (a*s.D s.l x τ+b*s.D s.h x τ)) ch.mix
  have hf := congrArg (· * (a*s.l*s.D s.l x τ+b*s.h*s.D s.h x τ)) ch.total
  linarith only [h₂,h₃,h₄,he,hf]

end Good
end Low.Strip

end StripRoot

section StripArea

open Real Set

namespace Low.Strip

variable {s : Strip} {r q y a b x τ : ℝ}

namespace Good

variable (g : s.Good) (hr : r ∈ Icc s.l s.h) (ch : Chord a b s.l s.h r)
include g hr ch

set_option maxHeartbeats 1000000 in
theorem num_interp (hq : q ∈ Icc (0:ℝ) 1) (y : ℝ)
    (hx : x ∈ Icc (0:ℝ) 1) (ht : τ ∈ Icc (0:ℝ) 1) :
    (s.profile r q y).num x τ ≤ a*(s.pad s.l q y).num x τ+b*(s.pad s.h q y).num x τ := by
  have hc := g.c_pos
  have hb := g.price
  have hd := g.rad
  have hg := g.R_pos
  have hn := hx.1
  have h₁ := mul_le_mul_of_nonneg_left (g.M_interp hr ch hq y) (sq_nonneg s.b)
  have h₂ := mul_le_mul_of_nonneg_left (g.Z_convex hr ch hq)
    (show 0 ≤ s.c*s.b^2*x^2 by positivity)
  have h₃ := mul_le_mul_of_nonneg_left (g.D_interp hr ch hx ht)
    (show 0 ≤ s.b*s.S*x by positivity)
  have h₄ := mul_le_of_le_one_right (show 0 ≤ (s.h-s.l)^2*s.b*s.S*s.R by positivity) hx.2
  have h₅ := congrArg (· * (s.L*s.cap+s.E-s.c*s.L*x^2)) ch.total
  change s.L*s.cap+s.b^2*M r q y+s.c*(-s.L+4*s.b^2*Z r q)*x^2+0*x^4-
      4*s.b*(1-2*r)*s.S*x*s.D r x τ ≤
    a*(s.L*s.cap+s.b^2*M s.l q y+s.E+s.c*(-s.L+4*s.b^2*Z s.l q)*x^2+0*x^4-
      4*s.b*(1-2*s.l)*s.S*x*s.D s.l x τ) +
    b*(s.L*s.cap+s.b^2*M s.h q y+s.E+s.c*(-s.L+4*s.b^2*Z s.h q)*x^2+0*x^4-
      4*s.b*(1-2*s.h)*s.S*x*s.D s.h x τ)
  linarith only [h₁,h₂,h₃,h₄,h₅,g.d]

theorem area_interp (hq : q ∈ Icc (0:ℝ) 1) (y : ℝ) :
    (s.profile r q y).area ≤ a*(s.pad s.l q y).area+b*(s.pad s.h q y).area := by
  have hl := g.valid_pad g.left_mem q y
  have hh := g.valid_pad g.right_mem q y
  have hp := g.valid hr q y
  refine Profile.area_interp hp hl hh ?_
  intro x hx τ ht
  refine quadRatio_interp (hp.den_pos hx ht.1) (hl.den_pos hx ht.1)
    (hh.den_pos hx ht.1) ch.left ch.right (g.num_interp hr ch hq y hx ht) ?_
  exact geo_interp ch.left ch.right (g.D2_pos hx ht g.left_mem).le
    (g.D2_pos hx ht g.right_mem).le (hl.j_pos hx ht.1).le (hh.j_pos hx ht.1).le
    (D2_interp ch x τ) (g.J_interp ch hx ht q y)

omit ch in
theorem estimate (hl : s.covers s.l) (hh : s.covers s.h) (hq : q ∈ Icc (0:ℝ) (lossQ s.h))
    (hy : y ∈ Icc (4*q) (18*lossQ (3*s.h/2)-8*q)) :
    Pays s.S s.b (s.net r q y) (s.profile r q y) := by
  have c := chord_exists g.sep hr
  exact Pays.interp (hl q hq y hy) (hh q hq y hy) g.rad.le g.price c.left c.right
    (affine s q y c).le (g.area_interp hr c ⟨hq.1,hq.2.trans g.Qrange.2⟩ y)

end Good
end Low.Strip

end StripArea

section StripTest

open Real Set

namespace Low.Strip

variable {s : Strip} {r q y a b x τ : ℝ}

namespace Good

variable (g : s.Good) (hr : r ∈ Icc s.l s.h) (hp : 0 < r)
include g hr hp

theorem rad_small : (s.S*√r)^2 < 1 := by
  rw [mul_pow,sq_sqrt hp.le]
  change s.c*r < 1
  linarith [g.small hr,g.e_nonneg]

omit g hr in
theorem rad_lt : s.cap*r < (s.S*√r)^2 := by
  rw [mul_pow,sq_sqrt hp.le]
  apply mul_lt_mul_of_pos_right _ hp
  unfold cap c
  linarith

def test : DualTest :=
  ⟨s.L/r,s.L*s.cap-s.L/r,0,0,s.b/√r,s.cap*r,div_pos g.price (sqrt_pos.mpr hp),le_rfl,
    mul_pos g.cap_pos hp,(rad_lt (s:=s) hp).trans (g.rad_small hr hp)⟩

theorem A (w : ℝ) : (g.test hr hp).A w = (s.L/r)*(s.cap*r-(1-w)) := by
  simp only [DualTest.A,test]
  field_simp
  ring

theorem A_one : (g.test hr hp).A 1 = s.L*s.cap := by
  rw [g.A hr hp]
  field_simp
  ring

theorem cut : (g.test hr hp).Cut := by
  intro w _ hw
  rw [g.A hr hp]
  exact mul_nonpos_of_nonneg_of_nonpos (div_pos g.slope hp).le (sub_nonpos.mpr hw)

theorem price_sq : (g.test hr hp).b^2 = s.b^2/r := by
  change (s.b/√r)^2 = _
  rw [div_pow,sq_sqrt hp.le]

theorem score (q y : ℝ) :
    (g.test hr hp).score r (r-q*r^2) (4-r*y) = r*(s.net r q y+1/1000) := by
  rw [DualTest.score,DualTest.net]
  rw [g.price_sq hr hp]
  simp only [net,test,zero_mul,mul_zero,add_zero,sub_zero]
  field_simp
  ring

theorem integral (q y : ℝ) :
    (∫ x in (0:ℝ)..s.S*√r, (g.test hr hp).radial (DualTest.bulk r (r-q*r^2) (4-r*y)) x) =
      (s.S*√r)*(s.profile r q y).area := by
  apply Profile.radial_scale
  · rw [mul_pow,sq_sqrt hp.le]
    rfl
  · rfl
  · change 4*s.b*(1-2*r)*s.S = 4*(s.b/√r)*(1-2*r)*(s.S*√r)
    field_simp
  intro t
  rw [DualTest.poly,g.A hr hp,g.price_sq hr hp,mul_pow,mul_pow,sq_sqrt hp.le]
  simp only [DualTest.bulk,profile,M,Z,c]
  field_simp
  ring

theorem scaled_cost (hh : Pays s.S s.b (s.net r q y) (s.profile r q y)) :
    (s.S*√r)*(s.profile r q y).area / (8*(g.test hr hp).b*π) ≤ r*s.net r q y := by
  have hs := g.price
  change (s.S*√r)*(s.profile r q y).area / (8*(s.b/√r)*π) ≤ r*s.net r q y
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (sqrt_pos.mpr hp)
  have he : s.b/√r*√r = s.b := div_mul_cancel₀ _ (sqrt_pos.mpr hp).ne'
  calc
    _ = r*(s.S*(s.profile r q y).area) := by
      linear_combination s.S*(s.profile r q y).area * sq_sqrt hp.le
    _ ≤ r*(8*s.b*π*s.net r q y) := mul_le_mul_of_nonneg_left hh hp.le
    _ = _ := by linear_combination -8*r*π*s.net r q y*he

end Good
end Low.Strip

end StripTest

section Low

open Real Set

namespace Low

variable {s : Strip} {r q y t μ : ℝ} {ω : State}

theorem coordinates (h : Minimizes t μ ω) (ht : 0 < t) (hμ : μ ∈ band t)
    (g : s.Good) (hr : rho ω ∈ Icc s.l s.h) :
    ∃ q ∈ Icc (0:ℝ) (lossQ s.h), ∃ y ∈ Icc (4*q) (18*lossQ (3*s.h/2)-8*q),
      G ω = rho ω-q*rho ω^2 ∧ -μ/t = 4-rho ω*y := by
  let r := rho ω
  have hp : 0 < r := (interior_density ht hμ h).1
  have hx : r ≤ 5/16 := (g.range hr).2
  have hh : r ≤ s.h := hr.2
  let q := (r-G ω)/r^2
  let y := (4-(-μ/t))/r
  have he : G ω = r-q*r^2 := by unfold q; rw [div_mul_cancel₀ _ (by positivity)]; ring
  have hu : -μ/t = 4-r*y := by unfold y; rw [mul_div_cancel₀ _ hp.ne']; ring
  have h₀ : 0 ≤ q :=
    div_nonneg (sub_nonneg.mpr ((G_le_minority h.1).trans (min_le_left ..))) (sq_nonneg _)
  have h₁ : q ≤ lossQ s.h := by
    apply le_trans _ (loss_mono hh (by linarith [g.hi]))
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
    have hl := h.trial_Q ht hμ (s:=r) ⟨hp.le,by linarith⟩
    change r-r^2*lossQ r + (-μ/t)/4*(r-r) ≤ G ω at hl
    linarith only [he,hl]
  have h₂ : 4*q ≤ y := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
    have hl := h.trial_Q ht hμ (s:=0) (by norm_num)
    rw [he,hu] at hl
    change 0-0^2*lossQ 0 + (4-r*y)/4*(r-0) ≤ r-q*r^2 at hl
    linarith only [hl]
  have h₃ : y ≤ 18*lossQ (3*s.h/2)-8*q := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
    have hl := h.trial_Q ht hμ (s:=3*r/2) ⟨by positivity,by linarith⟩
    rw [he,hu] at hl
    change 3*r/2-(3*r/2)^2*lossQ (3*r/2)+(4-r*y)/4*(r-3*r/2) ≤ r-q*r^2 at hl
    have hc := loss_mono (x:=3*r/2) (y:=3*s.h/2) (by linarith) (by linarith [g.hi])
    linarith only [hl,mul_le_mul_of_nonneg_right hc (sq_nonneg r)]
  exact ⟨q,⟨h₀,h₁⟩,y,⟨h₂,h₃⟩,he,hu⟩

theorem on_strip (h : Minimizes t μ ω) (ht : 0 < t) (hμ : μ ∈ band t) (hm : μ ≤ 0)
    (g : s.Good) (hl : s.covers s.l) (hh : s.covers s.h) (hr : rho ω ∈ Icc s.l s.h) :
    rho ω / 5000 < condensate ω := by
  have hp := (interior_density ht hμ h).1
  obtain ⟨q,hq,y,hy,he,hu⟩ := coordinates h ht hμ g hr
  have hb := h.radial_bound ht hμ hm (g.cut hr hp)
    (mul_pos g.rad (sqrt_pos.mpr hp)) (g.rad_small hr hp) (Strip.Good.rad_lt hp)
  rw [he,hu,g.score hr hp,g.A_one hr hp,g.integral hr hp] at hb
  have hc := hb.trans (g.scaled_cost hr hp (g.estimate hr hl hh hq hy))
  have hx : 0 < condensate ω := by
    have hq' : 0 < s.L*s.cap*condensate ω := by linarith only [hp,hc]
    exact pos_of_mul_pos_right hq' (mul_pos g.slope g.cap_pos).le
  linarith only [hc,mul_lt_mul_of_pos_right g.value hx]

end Low

open Low in
theorem Minimizes.low {t μ : ℝ} {ω : State} (h : Minimizes t μ ω)
    (ht : 0 < t) (hμ : μ ∈ band t) (hm : μ ≤ 0) (hr : rho ω ≤ 5/16) :
    rho ω / 5000 < condensate ω := by
  have hp := (interior_density ht hμ h).1
  rcases le_total (rho ω) (17/100) with h₁|h₁
  · exact on_strip h ht hμ hm strip1_good strip1_left strip1_right ⟨hp.le,h₁⟩
  rcases le_total (rho ω) (53/200) with h₂|h₂
  · exact on_strip h ht hμ hm strip2_good strip2_left strip2_right ⟨h₁,h₂⟩
  exact on_strip h ht hμ hm strip3_good strip3_left strip3_right ⟨h₂,hr⟩

end Low

end XY

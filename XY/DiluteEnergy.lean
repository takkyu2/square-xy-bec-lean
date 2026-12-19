module

public import XY.Fourier

/-!
# A pair-product trial vector and the two-dimensional hopping deficit
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY

section Jastrow

open Real Set

namespace Jastrow

/-- A suppression factor for an unordered pair. The zero on the diagonal
extends the particle insertion identity to occupied sites. -/
structure Factor (X : Type) where
  f : X → X → ℝ
  symm : ∀ x y, f x y = f y x
  diag : ∀ x, f x x = 0
  bounds : ∀ x y, f x y ∈ Icc (0:ℝ) 1

variable {X : Type} [Fintype X] {σ : Config X} {x : X}

def particles (σ : Config X) := Finset.univ.filter fun x => σ x

@[simp] theorem mem_particles : x ∈ particles σ ↔ σ x = true := by simp [particles]

theorem inserted (x : X) (σ : Config X) :
    particles (Function.update σ x true) = insert x (particles σ) := by
  ext y
  by_cases h : y=x <;> simp [h]

theorem vacuum : particles (fun _ : X => false) = ∅ := by ext; simp

namespace Factor

variable (p : Factor X)

def insertion (x : X) (σ : Config X) := ∏ y ∈ particles σ, p.f x y

theorem range (x : X) (σ : Config X) : p.insertion x σ ∈ Icc (0:ℝ) 1 :=
  ⟨Finset.prod_nonneg (fun y _ => (p.bounds _ y).1),
    Finset.prod_le_one₀ (fun y _ => (p.bounds _ y).1) (fun y _ => (p.bounds _ y).2)⟩

omit [Fintype X] in
def root (x y : X) := if x = y then (1:ℝ) else √(p.f x y)

omit [Fintype X] in
theorem combine {x y : X} (h : x ≠ y) : p.root x y*p.root y x = p.f x y := by
  simp only [root,h,Ne.symm h,ite_false,p.symm y x,mul_self_sqrt (p.bounds x y).1]

omit [Fintype X] in
def raw (a : ℝ) (S : Finset X) := ∏ x ∈ S, (√a*∏ y ∈ S, p.root x y)

omit [Fintype X] in
theorem raw_insert (a : ℝ) {S : Finset X} (hx : x ∉ S) :
    p.raw a (insert x S) = √a * (∏ y ∈ S, p.f x y) * p.raw a S := by
  have he (y : X) (hy : y ∈ S) : p.f x y = p.root x y*p.root y x :=
    (p.combine (fun h : x = y => hx (h.symm ▸ hy))).symm
  have h₁ : ∏ y ∈ S, p.f x y = (∏ y ∈ S, p.root x y)*(∏ y ∈ S, p.root y x) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl he
  have h₂ : ∏ y ∈ S, (√a*∏ z ∈ insert x S, p.root y z) =
      (∏ y ∈ S, p.root y x)*p.raw a S := by
    rw [raw,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun y _ => ?_
    rw [Finset.prod_insert hx]
    ring
  rw [raw,Finset.prod_insert hx,h₂,Finset.prod_insert hx,
    show p.root x x = 1 by simp [root],h₁]
  ring

def state (a : ℝ) : Wave X := fun σ => p.raw a (particles σ)

theorem state_nonzero (a : ℝ) : 0 < mass (p.state a) := by
  apply mass_pos_at (σ:=fun _ => false)
  simp [state,vacuum,raw]

theorem annihilate (a : ℝ) (x : X) (σ : Config X) :
    (ladder x false *ᵥ p.state a) σ = ((√a*p.insertion x σ:ℝ):ℂ) * p.state a σ := by
  rw [ladder_apply]
  cases he : σ x
  · have hx : x ∉ particles σ := by simp [he]
    simp only [ite_true,Bool.not_false,state,inserted,p.raw_insert a hx,
      insertion,Complex.ofReal_mul]
  · have hz : p.insertion x σ = 0 :=
      Finset.prod_eq_zero (mem_particles.mpr he) (p.diag x)
    simp [hz]

end Factor

def Trial (p : Factor X) (a : ℝ) (ψ : Wave X) :=
  mass ψ = 1 ∧ ∀ x σ,
    (ladder x false *ᵥ ψ) σ = ((√a*p.insertion x σ:ℝ):ℂ) * ψ σ

theorem exists_trial (p : Factor X) (a : ℝ) : ∃ ψ, Trial p a ψ := by
  obtain ⟨z,hz⟩ := normalize_wave _ (p.state_nonzero a)
  refine ⟨_,hz,?_⟩
  intro x σ
  rw [Matrix.mulVec_smul,Pi.smul_apply,Pi.smul_apply,p.annihilate]
  exact mul_left_comm _ _ _

end Jastrow

end Jastrow

section Insertion

open Real Set

namespace Jastrow

variable {X : Type} [Fintype X] {ψ : Wave X} {p : Factor X} {a : ℝ}

def mean (ψ : Wave X) (f : Config X → ℝ) := ∑ σ, ‖ψ σ‖^2*f σ
def occupied (x : X) (f : Config X → ℝ) (σ : Config X) := if σ x then f σ else 0
def weighted (d : X → ℝ) (σ : Config X) := ∑ y ∈ particles σ, d y

theorem mean_mono (ψ : Wave X) {f g : Config X → ℝ} (h : ∀ σ, f σ ≤ g σ) :
    mean ψ f ≤ mean ψ g := Finset.sum_le_sum fun σ _ =>
  mul_le_mul_of_nonneg_left (h σ) (sq_nonneg _)

theorem mean_const (hu : mass ψ = 1) (c : ℝ) : mean ψ (fun _ => c) = c := by
  rw [mean,← Finset.sum_mul,show ∑ σ, ‖ψ σ‖^2 = 1 from hu,one_mul]

theorem mean_add (ψ : Wave X) (f g : Config X → ℝ) :
    mean ψ (fun σ => f σ + g σ) = mean ψ f + mean ψ g := by
  simp only [mean,mul_add,Finset.sum_add_distrib]

theorem mean_mul (ψ : Wave X) (c : ℝ) (f : Config X → ℝ) :
    mean ψ (fun σ => c*f σ) = c*mean ψ f := by
  simp only [mean,Finset.mul_sum,mul_left_comm]

theorem weighted_mean (ψ : Wave X) (d : X → ℝ) (f : Config X → ℝ) :
    mean ψ (fun σ => weighted d σ*f σ) = ∑ x, d x*mean ψ (occupied x f) := by
  simp only [weighted,mean,Finset.mul_sum]
  rw [Finset.sum_comm (s:=Finset.univ (α:=X))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [particles,Finset.sum_filter,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [occupied]
  split <;> ring

theorem change_particle (ψ : Wave X) (x : X) (f : Config X → ℝ) :
    mean ψ (occupied x f) = ∑ σ, ‖(ladder x false *ᵥ ψ) σ‖^2*f (Function.update σ x true) := by
  rw [mean,← Equiv.sum_comp (flipPerm x)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  change ‖ψ (toggle x σ)‖^2*occupied x f (toggle x σ) = _
  cases he : σ x <;> simp [toggle,occupied,he,ladder_apply]

namespace Trial

variable (h : Trial p a ψ) (ha : 0 ≤ a)
include h ha

theorem pointwise (x : X) (σ : Config X) :
    ‖(ladder x false *ᵥ ψ) σ‖^2 = a*p.insertion x σ^2*‖ψ σ‖^2 := by
  rw [h.2,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,sq_sqrt ha]

theorem insert_bound (x : X) {f : Config X → ℝ} (hf : ∀ σ, 0 ≤ f σ) :
    mean ψ (occupied x f) ≤ a*mean ψ (fun σ => f (Function.update σ x true)) := by
  rw [change_particle,mean,Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ => ?_
  rw [h.pointwise ha]
  have hp := p.range x σ
  have hh : p.insertion x σ^2 ≤ 1 := pow_le_one₀ hp.1 hp.2
  have hm := mul_le_of_le_one_right ha hh
  rw [← mul_assoc a (‖ψ σ‖^2)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (sq_nonneg _)) (hf _)

theorem first {d : X → ℝ} (hd : ∀ x, 0 ≤ d x) :
    mean ψ (weighted d) ≤ a*∑ x, d x := by
  have ht := weighted_mean ψ d (fun _ => 1)
  simp only [mul_one] at ht
  rw [ht,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have hh := h.insert_bound ha x (f:=fun _ => 1) (fun _ => zero_le_one)
  rw [mean_const h.1,mul_one] at hh
  rw [mul_comm a]
  exact mul_le_mul_of_nonneg_left hh (hd x)

theorem second {d : X → ℝ} (hd : ∀ x, 0 ≤ d x) :
    mean ψ (fun σ => weighted d σ^2) ≤ a*∑ x, d x^2 + a^2*(∑ x, d x)^2 := by
  simp only [sq (weighted d _),weighted_mean]
  have hi (x : X) : mean ψ (occupied x (weighted d)) ≤ a*(d x+a*∑ y, d y) := by
    apply (h.insert_bound ha x (fun _ => Finset.sum_nonneg (fun y _ => hd y))).trans
    apply mul_le_mul_of_nonneg_left _ ha
    have he (σ : Config X) :
        weighted d (Function.update σ x true) ≤ d x+weighted d σ := by
      rw [weighted,weighted,inserted]
      by_cases hm : x ∈ particles σ
      · rw [Finset.insert_eq_of_mem hm]
        exact le_add_of_nonneg_left (hd _)
      rw [Finset.sum_insert hm]
    apply (mean_mono ψ he).trans
    rw [mean_add,mean_const h.1]
    exact add_le_add_right (h.first ha hd) _
  calc
    _ ≤ ∑ x, d x*(a*(d x+a*∑ y, d y)) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hi x) (hd x)
    _ = _ := by
      simp only [mul_add,Finset.sum_add_distrib]
      rw [← Finset.sum_mul]
      have he (x : X) : d x*(a*d x) = a*d x^2 := by ring
      simp only [he,← Finset.mul_sum]
      ring

end Trial
end Jastrow

end Insertion

section PairCost

open Real Set

namespace Jastrow

variable {X : Type} [Fintype X] {p : Factor X} {ψ : Wave X} {a C R : ℝ}

omit [Fintype X] in
theorem prod_lipschitz {f g : X → ℝ} (hf : ∀ i, f i ∈ Icc (0:ℝ) 1)
    (hg : ∀ i, g i ∈ Icc (0:ℝ) 1) (s : Finset X) :
    |(∏ i ∈ s, f i)-(∏ i ∈ s, g i)| ≤ ∑ i ∈ s, |f i-g i| := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.sum_insert hi]
    have hh : |∏ j ∈ s, f j| ≤ 1 := by
      rw [abs_of_nonneg (Finset.prod_nonneg fun j _ => (hf j).1)]
      exact Finset.prod_le_one₀ (fun j _ => (hf j).1) (fun j _ => (hf j).2)
    rw [show f i*(∏ j ∈ s, f j)-g i*(∏ j ∈ s, g j) =
      (f i-g i)*(∏ j ∈ s, f j)+g i*((∏ j ∈ s, f j)-(∏ j ∈ s, g j)) by ring]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul,abs_mul,abs_of_nonneg (hg i).1]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hh)
      ((mul_le_of_le_one_left (abs_nonneg _) (hg i).2).trans ih)

def Factor.Cost (p : Factor X) (C : ℝ) := ∀ x, ∑ z, (1-p.f x z) ≤ C
def Factor.grad (p : Factor X) (x y : X) := ∑ z, |p.f x z-p.f y z|^2

theorem Factor.insert_lower (p : Factor X) (x : X) (σ : Config X) :
    1 ≤ p.insertion x σ ^ 2 + 2*weighted (fun y => 1-p.f x y) σ := by
  have he := prod_lipschitz (fun _ => (show (1:ℝ) ∈ Icc (0:ℝ) 1 by simp))
    (p.bounds x) (particles σ)
  simp only [Finset.prod_const_one,fun y => abs_of_nonneg (sub_nonneg.mpr (p.bounds x y).2)] at he
  unfold insertion weighted
  linarith only [(abs_le.mp he).2,sq_nonneg (1-∏ y ∈ particles σ, p.f x y)]

theorem Factor.Cost.l1 (hc : p.Cost C) (x y : X) :
    ∑ z, |p.f x z-p.f y z| ≤ 2*C := by
  rw [two_mul]
  refine le_trans ?_ (add_le_add (hc x) (hc y))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z _
  rw [abs_le]
  constructor <;> linarith [(p.bounds x z).2,(p.bounds y z).2]

theorem density_mass (ψ : Wave X) (x : X) :
    pair (pureMoments ψ) x x = mass (ladder x false *ᵥ ψ) := by
  have he := ev_square ψ (ladder x false)
  rw [pair_pure,hop,← Complex.ofReal_re (mass _),← he,ladder_adj,Bool.not_false]

theorem loss_mass (ψ : Wave X) (x y : X) :
    loss (pureMoments ψ) x y = mass ((ladder x false - ladder y false) *ᵥ ψ) := by
  have h := ev_square ψ (ladder x false - ladder y false)
  have he : (ev ψ (ladder y true * ladder x false)).re =
      (ev ψ (ladder x true * ladder y false)).re := by
    simpa only [ladder_adj,Bool.not_false] using real_adjoint_cross ψ (ladder x false) (ladder y false)
  rw [← Complex.ofReal_re (mass _),← h]
  simp only [Matrix.conjTranspose_sub,sub_mul,mul_sub,ev_sub,Complex.sub_re,ladder_adj,
    Bool.not_false,loss,pair_pure,hop,he]
  ring

namespace Trial

variable (h : Trial p a ψ) (ha : 0 ≤ a) (hc : p.Cost C)
include h ha hc

theorem density (x : X) : a*(1-2*a*C) ≤ pair (pureMoments ψ) x x := by
  let d := fun y => 1-p.f x y
  have hd : ∀ y, 0 ≤ d y := fun y => sub_nonneg.mpr (p.bounds _ _).2
  have hl := mean_mono ψ (p.insert_lower x)
  rw [mean_const h.1,mean_add,mean_mul] at hl
  have hm := (h.first ha hd).trans (mul_le_mul_of_nonneg_left (hc x) ha)
  have he : pair (pureMoments ψ) x x = a*mean ψ (fun σ => p.insertion x σ ^ 2) := by
    rw [density_mass,mass,mean,Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [h.pointwise ha]
    ring
  rw [he]
  apply mul_le_mul_of_nonneg_left _ ha
  unfold d at hm
  linarith only [hl,hm]

theorem kinetic (x y : X) (hr : p.grad x y ≤ R) :
    loss (pureMoments ψ) x y ≤ a^2*(R+a*(2*C)^2) := by
  let d := fun z => |p.f x z-p.f y z|
  have hd : ∀ z, 0 ≤ d z := fun _ => abs_nonneg _
  have hm : mean ψ (fun σ => weighted d σ ^ 2) ≤ a*R+a^2*(2*C)^2 :=
    (h.second ha hd).trans (add_le_add (mul_le_mul_of_nonneg_left hr ha)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (Finset.sum_nonneg (fun i _ => hd i)) (hc.l1 x y) 2) (sq_nonneg _)))
  rw [show a^2*(R+a*(2*C)^2) = a*(a*R+a^2*(2*C)^2) by ring]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm ha)
  rw [mean,Finset.mul_sum,loss_mass,mass,Matrix.sub_mulVec]
  refine Finset.sum_le_sum fun σ _ => ?_
  have he : |p.insertion x σ-p.insertion y σ| ≤ weighted d σ :=
    prod_lipschitz (p.bounds x) (p.bounds y) (particles σ)
  rw [Pi.sub_apply,h.2,h.2,← sub_mul,← Complex.ofReal_sub,← mul_sub,norm_mul,mul_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,sq_sqrt ha]
  have hl := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hl
  linarith only [mul_le_mul_of_nonneg_left hl (mul_nonneg ha (sq_nonneg ‖ψ σ‖))]

end Trial
end Jastrow

end PairCost

section PairTrial

open Real Set

namespace Jastrow

variable {L : ℕ} {t μ a C R : ℝ} {ω : State}

theorem averaged_lower {ψ : Wave (Site L)} {A : ℝ}
    (h : ∀ x, A ≤ pair (pureMoments ψ) x x) : A ≤ rho (averaged L ψ) := by
  change A ≤ pair (averaged L ψ) 0 0
  rw [pair_averaged,le_div_iff₀ (volume_pos L)]
  simp only [project_zero,add_zero]
  have he := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => h x)
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,volume,mul_comm A] using he

theorem averaged_loss {ψ : Wave (Site L)} {A : ℝ} (k : Bool)
    (h : ∀ x, loss (pureMoments ψ) x (x+project L (step k)) ≤ A) :
    2*rho (averaged L ψ)-2*(corr (averaged L ψ) 0 (step k)).re ≤ A := by
  let m := pureMoments ψ
  let e := project L (step k)
  have hh : ∑ x : Site L, pair m (x+e) (x+e) = ∑ x, pair m x x :=
    Equiv.sum_comp (Equiv.addRight e) (fun x => pair m x x)
  have he := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => h x)
  change 2*pair (averaged L ψ) 0 0-2*pair (averaged L ψ) 0 (step k) ≤ A
  rw [pair_averaged,pair_averaged,project_zero]
  simp only [add_zero]
  have hv := volume_pos L
  field_simp
  simp only [loss,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at he
  unfold m e at hh
  unfold volume
  linarith only [he,hh]

def CanTry (C R : ℝ) := ∀ L : ℕ, ∃ p : Factor (Site L), p.Cost C ∧
  ∀ x k, p.grad x (x+project L (step k)) ≤ R

theorem CanTry.pressure_bound (hc : CanTry C R) (ht : 0 < t) (hμ : μ ∈ band t)
    (ha : 0 ≤ a) :
    (4*t+μ)*(a*(1-2*a*C)) - 2*t*(a^2*(R+a*(2*C)^2)) ≤ pressure t μ := by
  apply ge_of_tendsto (box_pressure_limit t μ)
  refine Eventually.of_forall fun L => ?_
  obtain ⟨p,hp,hg⟩ := hc L
  obtain ⟨ψ,hψ⟩ := exists_trial p a
  obtain ⟨v,hv⟩ := exists_ground t μ L
  have hd := averaged_lower (hψ.density ha hp)
  have he (k : Bool) := averaged_loss (ψ:=ψ) k (fun x => hψ.kinetic ha hp _ _ (hg x k))
  rw [hv.pressure]
  apply le_trans _ (div_le_div_of_nonneg_right (neg_le_neg (hv.2 ψ hψ.1)) (volume_pos L).le)
  rw [neg_div,← averaged_energy,densityEnergy,Fintype.sum_bool]
  linarith only [mul_le_mul_of_nonneg_left hd (by linarith [hμ.1] : 0 ≤ 4*t+μ),
    mul_le_mul_of_nonneg_left (he true) ht.le,mul_le_mul_of_nonneg_left (he false) ht.le]

theorem CanTry.excess (hc : CanTry C R) (h : Minimizes t μ ω) (ht : 0 < t) (hμ : μ ∈ band t)
    (hs : 8*rho ω*C ≤ 1) :
    rho ω - G ω ≤ 2*(rho ω)^2*(R+2*rho ω*(2*C)^2) := by
  let r := rho ω
  have hr : 0 < r := (interior_density ht hμ h).1
  have hd : r ≤ 2*r*(1-2*(2*r)*C) := by
    change 8*r*C ≤ 1 at hs
    linarith only [mul_le_mul_of_nonneg_left hs hr.le]
  have he := hc.pressure_bound ht hμ (a:=2*r) (by positivity)
  rw [h.energy_eq ht hμ] at he
  apply le_of_mul_le_mul_left _ ht
  unfold r at hd he
  linarith only [he,mul_le_mul_of_nonneg_left hd (by linarith [hμ.1] : 0 ≤ 4*t+μ)]

end Jastrow

end PairTrial

section TorusRadius

open Real Set

namespace Jastrow

variable {L : ℕ}

def line (x : Coord L) := min x.val (L+3-x.val)
def radius (x : Site L) := max (line x.1) (line x.2)

theorem line_neg (x : Coord L) : line (-x) = line x := by
  by_cases hx : x=0
  · simp [hx]
  have := x.val_lt
  have hn : NeZero x := ⟨hx⟩
  rw [line,line,ZMod.val_neg_of_ne_zero]
  omega

theorem line_step (x : Coord L) : line x ≤ line (x+1)+1 ∧ line (x+1) ≤ line x+1 := by
  have hx := x.val_lt
  unfold line
  rw [ZMod.val_add,ZMod.val_one'' (by omega)]
  rcases lt_or_eq_of_le (show x.val+1 ≤ L+3 by omega) with h|h
  · rw [Nat.mod_eq_of_lt h]; omega
  rw [h,Nat.mod_self]
  omega

theorem radius_neg (x : Site L) : radius (-x) = radius x := by simp [radius,line_neg]

theorem radius_zero (L : ℕ) : radius (0 : Site L) = 0 := by simp [radius,line]

theorem radius_step (x : Site L) (k : Bool) :
    radius x ≤ radius (x+project L (step k))+1 ∧
      radius (x+project L (step k)) ≤ radius x+1 := by
  have h₁ := line_step x.1
  have h₂ := line_step x.2
  cases k <;> simp [radius,step,project] <;> omega

def ball (x : Site L) (N : ℕ) := Finset.univ.filter (fun z => radius (x-z) < N)

def tag (x : Coord L) := decide (2*x.val ≤ L+3)

theorem code_inj {x y : Coord L} (ht : tag x = tag y) (hd : line x = line y) : x = y := by
  apply ZMod.val_injective
  unfold tag at ht
  unfold line at hd
  have ha := x.val_lt
  have hb := y.val_lt
  by_cases h : 2*x.val ≤ L+3 <;> simp [h] at ht <;> omega

theorem ball_card (x : Site L) (N : ℕ) : ((ball x N).card:ℝ) ≤ (2*(N:ℝ))^2 := by
  have he (z : ball x N) : radius (x-z.val) < N := (Finset.mem_filter.mp z.property).2
  let f (z : ball x N) : (Bool × Fin N) × (Bool × Fin N) :=
    ((tag (x-z.val).1,⟨line (x-z.val).1,(le_max_left ..).trans_lt (he z)⟩),
      (tag (x-z.val).2,⟨line (x-z.val).2,(le_max_right ..).trans_lt (he z)⟩))
  have hi : Function.Injective f := by
    intro z w hw
    have hh : x-z.val = x-w.val :=
      Prod.ext (code_inj (congrArg (fun q => q.1.1) hw) (congrArg (fun q => q.1.2.val) hw))
        (code_inj (congrArg (fun q => q.2.1) hw) (congrArg (fun q => q.2.2.val) hw))
    exact Subtype.ext (by simpa using hh)
  have h := Fintype.card_le_of_injective f hi
  simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at h
  rw [sq]
  exact_mod_cast h

end Jastrow

end TorusRadius

section Ramps

open Real Set

namespace Jastrow

def ramp (R x : ℕ) := min (max ((x:ℝ)-R) 0) R / R
def stairs (m x : ℕ) := ∑ i ∈ Finset.range m, ramp (2^i) x

variable {x y R : ℕ}

theorem ramp_lo (h : x ≤ R) : ramp R x = 0 := by
  have hh : (x:ℝ) ≤ R := by exact_mod_cast h
  rw [ramp,max_eq_right (sub_nonpos.mpr hh),min_eq_left (by positivity),zero_div]

theorem ramp_hi (hr : 0 < R) (h : 2*R ≤ x) : ramp R x = 1 := by
  have hh : (2:ℝ)*R ≤ x := by exact_mod_cast h
  rw [ramp,min_eq_right (le_max_of_le_left (by linarith)),div_self (by positivity)]

theorem ramp_bounds (hr : 0 < R) (x : ℕ) : ramp R x ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg (le_min (le_max_right ..) (by positivity)) (by positivity),
    (div_le_one (by positivity)).mpr (min_le_right ..)⟩

theorem ramp_lip (h₁ : x ≤ y+1) (h₂ : y ≤ x+1) (R : ℕ) :
    |ramp R x-ramp R y| ≤ 1/(R:ℝ) := by
  rw [ramp,ramp,← sub_div,abs_div,abs_of_nonneg (show 0 ≤ (R:ℝ) by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_trans (abs_min_sub_min_le_max _ _ _ _)
  apply max_le _ (by simp)
  apply le_trans (abs_max_sub_max_le_abs _ _ _)
  have hx : (x:ℝ) ≤ y+1 := by exact_mod_cast h₁
  have hy : (y:ℝ) ≤ x+1 := by exact_mod_cast h₂
  rw [abs_le]
  constructor <;> linarith

theorem stairs_hi {m : ℕ} (h : 2^m ≤ x) : stairs m x = (m:ℝ) := by
  have he (i : ℕ) (hi : i ∈ Finset.range m) : ramp (2^i) x = 1 := by
    apply ramp_hi (by positivity)
    rw [← pow_succ']
    exact (Nat.pow_le_pow_right (by decide) (Finset.mem_range.mp hi)).trans h
  simp only [stairs,Finset.sum_congr rfl he,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    mul_one]

theorem stairs_bounds (m x : ℕ) : stairs m x ∈ Icc (0:ℝ) (m:ℝ) := by
  constructor
  · exact Finset.sum_nonneg fun i _ => (ramp_bounds (R:=2^i) (by positivity) x).1
  apply le_trans (Finset.sum_le_sum (g:=fun _ => (1:ℝ))
    (fun i _ => (ramp_bounds (R:=2^i) (by positivity) x).2))
  simp

/-- At most one ramp changes across a nearest-neighbor bond. -/
theorem stairs_square (h₁ : x ≤ y+1) (h₂ : y ≤ x+1) (m : ℕ) :
    (stairs m x-stairs m y)^2 =
      ∑ i ∈ Finset.range m, (ramp (2^i) x-ramp (2^i) y)^2 := by
  induction m with
  | zero => simp [stairs]
  | succ m ih =>
    rw [Finset.sum_range_succ,← ih,stairs,stairs,Finset.sum_range_succ,Finset.sum_range_succ]
    change (stairs m x+ramp (2^m) x-(stairs m y+ramp (2^m) y))^2 = _
    by_cases hx : 2^m ≤ x
    · by_cases hy : 2^m ≤ y
      · rw [stairs_hi hx,stairs_hi hy]; ring
      rw [ramp_lo (x:=x) (R:=2^m) (by omega),ramp_lo (x:=y) (R:=2^m) (by omega)]
      ring
    rw [ramp_lo (x:=x) (R:=2^m) (by omega),ramp_lo (x:=y) (R:=2^m) (by omega)]
    ring

end Jastrow

end Ramps

section Capacity

open Real Set

namespace Jastrow

variable {L m : ℕ}

theorem neighbors (x z : Site L) (k : Bool) :
    radius (x-z) ≤ radius (x+project L (step k)-z)+1 ∧
      radius (x+project L (step k)-z) ≤ radius (x-z)+1 := by
  rw [show x+project L (step k)-z = x-z+project L (step k) by abel]
  exact radius_step _ _

theorem ramp_sum (x : Site L) (k : Bool) {R : ℕ} (hr : 0 < R) :
    ∑ z, (ramp R (radius (x-z))-ramp R (radius (x+project L (step k)-z)))^2 ≤ 36 := by
  let f (z : Site L) := (ramp R (radius (x-z))-ramp R (radius (x+project L (step k)-z)))^2
  have hc : ∑ z, f z = ∑ z ∈ ball x (3*R), f z := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro z _ hz
    have h₀ : 3*R ≤ radius (x-z) :=
      le_of_not_gt (fun h => hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    have h₁ := (neighbors x z k).1
    unfold f
    rw [ramp_hi hr (by omega),ramp_hi hr (by omega),sub_self]
    norm_num
  rw [hc]
  calc
    _ ≤ ∑ _z ∈ ball x (3*R), (1/(R:ℝ))^2 := by
      refine Finset.sum_le_sum fun z _ => ?_
      have hn := neighbors x z k
      exact (sq_abs _).symm.trans_le
        (pow_le_pow_left₀ (abs_nonneg _) (ramp_lip hn.1 hn.2 R) 2)
    _ ≤ (2*((3*R:ℕ):ℝ))^2*(1/(R:ℝ))^2 := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (ball_card _ _) (sq_nonneg _)
    _ = _ := by push_cast; field_simp; norm_num

def dyadic (L : ℕ) (hm : 0 < m) : Factor (Site L) where
  f x y := stairs m (radius (x-y))/m
  symm x y := by rw [← neg_sub x y,radius_neg]
  diag x := by simp only [sub_self,radius_zero,stairs,ramp_lo (Nat.zero_le _),
    Finset.sum_const_zero,zero_div]
  bounds x y := ⟨div_nonneg (stairs_bounds _ _).1 (by positivity),
    (div_le_one (by positivity)).mpr (stairs_bounds _ _).2⟩

theorem dyadic_cost (L : ℕ) (hm : 0 < m) :
    (dyadic L hm).Cost ((2*((2^m:ℕ):ℝ))^2) := by
  intro x
  let p := dyadic L hm
  have he : ∑ y, (1-p.f x y) = ∑ y ∈ ball x (2^m), (1-p.f x y) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro z _ hz
    have h : 2^m ≤ radius (x-z) :=
      le_of_not_gt (fun h => hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    change 1-stairs m (radius (x-z))/m = 0
    rw [stairs_hi h,div_self (by positivity),sub_self]
  rw [he]
  calc
    _ ≤ ∑ _ ∈ ball x (2^m), (1:ℝ) :=
      Finset.sum_le_sum fun y _ => sub_le_self _ (p.bounds x y).1
    _ ≤ _ := by simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using ball_card x (2^m)

theorem dyadic_grad (hm : 0 < m) (x : Site L) (k : Bool) :
    (dyadic L hm).grad x (x+project L (step k)) ≤ 36/(m:ℝ) := by
  have he (z : Site L) :=
    stairs_square (neighbors x z k).1 (neighbors x z k).2 m
  simp only [Factor.grad,dyadic,sq_abs,← sub_div,div_pow,← Finset.sum_div,he]
  rw [Finset.sum_comm]
  have hh := Finset.sum_le_sum (s:=Finset.range m)
    (fun i _ => ramp_sum x k (R:=2^i) (by positivity))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hh
  exact le_trans (div_le_div_of_nonneg_right hh (sq_nonneg _)) (by field_simp; exact le_rfl)

theorem capacity (hm : 0 < m) : CanTry ((2*((2^m:ℕ):ℝ))^2) (36/(m:ℝ)) :=
  fun L => ⟨dyadic L hm,dyadic_cost L hm,dyadic_grad hm⟩

end Jastrow

end Capacity

section Excess

open Real Set

namespace Jastrow

theorem small_cost {ε : ℝ} (he : 0 < ε) : ∃ C R : ℝ, 0 < C ∧ CanTry C R ∧ 2*R < ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt (72/ε)
  have hm' : 0 < (m:ℝ) := lt_trans (by positivity) hm
  have hmn : 0 < m := by exact_mod_cast hm'
  refine ⟨_,_,by positivity,capacity hmn,?_⟩
  rw [← mul_div_assoc,div_lt_iff₀ hm']
  linarith only [(div_lt_iff₀ he).mp hm]

end Jastrow

theorem small_excess {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {t μ : ℝ} {ω : State}, Minimizes t μ ω → 0 < t → μ ∈ band t →
      rho ω ≤ δ → rho ω - G ω ≤ ε*rho ω^2 := by
  obtain ⟨C,R,hC,hp,hR⟩ := Jastrow.small_cost (half_pos he)
  refine ⟨min (1/(8*C)) (ε/(8*(2*C)^2)),by positivity,?_⟩
  intro t μ ω h ht hμ hr
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hr
  rw [le_div_iff₀ (by positivity)] at h₁ h₂
  apply (hp.excess h ht hμ (by linarith only [h₁])).trans
  have hh : 2*(R+2*rho ω*(2*C)^2) ≤ ε := by linarith only [h₂,hR]
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (rho ω))]

end Excess

end XY

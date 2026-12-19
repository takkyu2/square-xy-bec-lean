module

public import Mathlib.Data.Finset.NoncommProd
public import XY.Characters

/-!
# Commuting two-site gates acting on a product state
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY

section Pauli

variable {X : Type} [Fintype X] {A B C : Op X} {x y : X}

def Anti (A B : Op X) : Prop := A*B = -(B*A)

theorem Anti.symm (h : Anti A B) : Anti B A := by rw [Anti,show A*B = _ from h,neg_neg]
theorem Anti.mul_right (h : Anti A B) (k : Commute A C) : Anti A (B*C) := by
  rw [Anti,← mul_assoc,show A*B = _ from h,neg_mul,mul_assoc,k.eq,mul_assoc]
theorem Anti.right_mul (h : Anti A C) (k : Commute A B) : Anti A (B*C) := by
  rw [Anti,← mul_assoc,k.eq,mul_assoc,show A*C = _ from h,mul_neg,mul_assoc]
theorem Anti.both (h : Anti A B) (k : Anti A C) : Commute A (B*C) := by
  rw [Commute,SemiconjBy,← mul_assoc,show A*B = _ from h,neg_mul,mul_assoc,
    show A*C = _ from k,mul_neg,neg_neg,mul_assoc]

theorem Anti.zero {v : Wave X} (h : Anti A B) (ha : Aᴴ = A) (hv : A *ᵥ v = v) :
    ev v B = 0 := by
  have he : br (A *ᵥ v) (B *ᵥ v) = -ev v B := by
    rw [br_adj,ha,Matrix.mulVec_mulVec,show A*B = _ from h,Matrix.neg_mulVec,
      ← Matrix.mulVec_mulVec,hv]
    simp [br,ev]
  rw [hv,br_ev] at he
  linear_combination he/2

def pauliX (x : X) := ladder x false + ladder x true
def skewY (x : X) := ladder x false - ladder x true

theorem x_adj (x : X) : (pauliX x)ᴴ = pauliX x := by
  simp [pauliX,Matrix.conjTranspose_add,ladder_adj,add_comm]

theorem y_adj (x : X) : (skewY x)ᴴ = -skewY x := by
  simp [skewY,Matrix.conjTranspose_sub,ladder_adj]

theorem x_square (x : X) : pauliX x * pauliX x = 1 := by
  simp only [pauliX,add_mul,mul_add,ladder_nilpotent,zero_add,add_zero]
  rw [add_comm]
  exact anti_commute x

theorem y_square (x : X) : skewY x * skewY x = -1 := by
  rw [skewY,sub_mul,mul_sub,mul_sub,ladder_nilpotent,ladder_nilpotent,
    ← show ladder x false * ladder x true + ladder x true * ladder x false = 1 from anti_commute _]
  abel

theorem yx (x : X) : skewY x * pauliX x = pauliZ x := by
  rw [skewY,pauliX,sub_mul,mul_add,mul_add,ladder_nilpotent,ladder_nilpotent,
    eq_sub_of_add_eq (anti_commute x),pauliZ,two_smul,hop]
  abel

theorem xy (x : X) : pauliX x * skewY x = -pauliZ x := by
  have he := congrArg Matrix.conjTranspose (yx x)
  rw [Matrix.conjTranspose_mul,x_adj,y_adj,z_adj,mul_neg] at he
  rw [← he,neg_neg]

theorem anti_yx (x : X) : Anti (skewY x) (pauliX x) := by rw [Anti,xy,yx,neg_neg]

theorem anti_zx (x : X) : Anti (pauliZ x) (pauliX x) := by
  rw [← yx]
  exact ((anti_yx x).symm.mul_right (Commute.refl _)).symm

theorem anti_zy (x : X) : Anti (pauliZ x) (skewY x) := by
  rw [← yx]
  exact ((anti_yx x).right_mul (Commute.refl _)).symm

theorem separate_x (h : x ≠ y) (b : Bool) : Commute (pauliX x) (ladder y b) :=
  Commute.add_left (ladder_commute h _ _) (ladder_commute h _ _)
theorem separate_y (h : x ≠ y) (b : Bool) : Commute (skewY x) (ladder y b) :=
  Commute.sub_left (ladder_commute h _ _) (ladder_commute h _ _)

theorem x_x (x y : X) : Commute (pauliX x) (pauliX y) := by
  by_cases h : x = y
  · rw [h]
  exact (separate_x h false).add_right (separate_x h true)

theorem y_y (x y : X) : Commute (skewY x) (skewY y) := by
  by_cases h : x = y
  · rw [h]
  exact (separate_y h false).sub_right (separate_y h true)

theorem x_y (h : x ≠ y) : Commute (pauliX x) (skewY y) :=
  (separate_x h false).sub_right (separate_x h true)

theorem z_y (h : x ≠ y) : Commute (pauliZ x) (skewY y) := by
  rw [← yx]
  exact (y_y _ _).mul_left (x_y h)

theorem z_x (h : x ≠ y) : Commute (pauliZ x) (pauliX y) := by
  rw [← yx]
  exact (x_y h.symm).symm.mul_left (x_x _ _)

def emptyWave (X : Type) : Wave X := fun σ => if σ = (fun _ => false) then 1 else 0

theorem empty_mass (X : Type) [Fintype X] : mass (emptyWave X) = 1 := by
  simp [mass,emptyWave,apply_ite (fun z : ℂ => ‖z‖),ite_pow]

theorem empty_z (x : X) : pauliZ x *ᵥ emptyWave X = emptyWave X := by
  have hn : hop x x *ᵥ emptyWave X = 0 := by
    funext σ
    rw [number_action]
    by_cases h : σ = (fun _ => false)
    · subst σ; simp
    simp [emptyWave,h]
  rw [pauliZ,Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,hn,smul_zero,sub_zero]

theorem empty_ev_z (x : X) : ev (emptyWave X) (pauliZ x) = 1 := by
  rw [← br_ev,empty_z,br_self,empty_mass,Complex.ofReal_one]

theorem empty_ev_zz (x y : X) : ev (emptyWave X) (pauliZ x * pauliZ y) = 1 := by
  rw [← br_ev,← Matrix.mulVec_mulVec,empty_z,empty_z,br_self,empty_mass,Complex.ofReal_one]

end Pauli

section Circuit

structure Rotor where
  a : ℝ
  b : ℝ
  unit : a^2 + b^2 = 1

def Rotor.cos (r : Rotor) := r.a^2-r.b^2
def Rotor.sin (r : Rotor) := 2*r.a*r.b

theorem Rotor.circle (r : Rotor) : r.cos^2 + r.sin^2 = 1 := by
  rw [cos,sin]
  linear_combination (r.a^2+r.b^2+1)*r.unit

theorem rotor_exists {c s : ℝ} (hc : 0 ≤ c) (he : c^2+s^2=1) :
    ∃ r : Rotor, r.cos = c ∧ r.sin = s := by
  let a := Real.sqrt ((1+c)/2)
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hae : a^2 = (1+c)/2 := Real.sq_sqrt (by positivity)
  let b := s / (2*a)
  have hb : b^2 = (1-c)/2 := by
    rw [show b = s/(2*a) from rfl,div_pow,mul_pow,div_eq_iff (by positivity)]
    rw [hae]
    linarith
  exact ⟨⟨a,b,by linarith⟩,show a^2-b^2 = c by linarith,mul_div_cancel₀ _ (by positivity)⟩

structure Circuit (ι X : Type) [Fintype X] where
  P : ι → Op X
  skew : ∀ i, (P i)ᴴ = -P i
  sq : ∀ i, P i * P i = -1
  commute : ∀ i j, Commute (P i) (P j)

namespace Circuit

variable {X ι : Type} [Fintype X] (g : Circuit ι X) (r : Rotor)

def gate (i : ι) : Op X := (r.a:ℂ) • (1:Op X) + (r.b:ℂ) • g.P i

theorem gate_adj (i : ι) : (g.gate r i)ᴴ = (r.a:ℂ) • (1:Op X) - (r.b:ℂ) • g.P i := by
  simp [gate,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,g.skew,sub_eq_add_neg]

theorem gate_unit (i : ι) : IsGate (g.gate r i) := by
  rw [IsGate,gate_adj,gate]
  simp only [sub_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,mul_one,one_mul,
    g.sq,smul_neg,smul_smul]
  rw [mul_comm (r.b:ℂ) (r.a:ℂ),sub_neg_eq_add,← add_assoc,sub_add_cancel,← add_smul]
  have he : (r.a:ℂ)^2+(r.b:ℂ)^2 = 1 := by exact_mod_cast r.unit
  rw [← pow_two,← pow_two,he,one_smul]

theorem gate_anti (i : ι) {A : Op X} (h : Anti (g.P i) A) :
    act (g.gate r i) A = (r.cos:ℂ) • A - (r.sin:ℂ) • (g.P i * A) := by
  have he : g.P i * A * g.P i = A := by
    rw [mul_assoc,show A * g.P i = _ from h.symm,mul_neg,← mul_assoc,g.sq,neg_one_mul,neg_neg]
  rw [act,gate_adj,gate]
  simp only [sub_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,mul_one,one_mul,smul_smul,he]
  rw [show A * g.P i = _ from h.symm,smul_neg]
  simp only [Rotor.cos,Rotor.sin,Complex.ofReal_sub,Complex.ofReal_mul,
    pow_two,sub_smul,show 2*r.a*r.b=r.a*r.b+r.a*r.b by ring,Complex.ofReal_add,add_smul,mul_comm (r.b:ℂ) (r.a:ℂ)]
  abel

theorem gate_commute {A : Op X} (i : ι) (h : Commute A (g.P i)) : Commute A (g.gate r i) :=
  ((Commute.one_right _).smul_right _).add_right (h.smul_right _)

def run (S : Finset ι) : Op X :=
  S.noncommProd (g.gate r) (fun i _ j _ _ => g.gate_commute r _
    (g.gate_commute r _ (g.commute j i)).symm)

theorem run_unit (S : Finset ι) : IsGate (g.run r S) :=
  Finset.noncommProd_induction _ _ _ IsGate (fun _ _ a b => a.mul b)
    (by simp [IsGate]) (fun i _ => g.gate_unit r i)

theorem run_commute {A : Op X} (S : Finset ι) (h : ∀ i ∈ S, Commute A (g.P i)) :
    Commute A (g.run r S) :=
  Finset.noncommProd_commute _ _ _ _ fun i hi => g.gate_commute r _ (h i hi)

theorem run_insert [DecidableEq ι] {S : Finset ι} {i : ι} (hi : i ∉ S) :
    g.run r (insert i S) = g.gate r i * g.run r S :=
  Finset.noncommProd_insert_of_notMem _ _ _ _ hi

theorem run_restrict {S T : Finset ι} (h : T ⊆ S) {A : Op X}
    (hc : ∀ i ∈ S, i ∉ T → Commute A (g.P i)) :
    act (g.run r S) A = act (g.run r T) A := by
  have he : g.run r S = g.run r (S \ T) * g.run r T := by
    conv_lhs => rw [← Finset.sdiff_union_of_subset h]
    exact Finset.noncommProd_union_of_disjoint Finset.sdiff_disjoint _ _
  rw [he,act_comp,(g.run_unit r _).fixed (g.run_commute r _
    (fun i hi => hc i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2))]

end Circuit

end Circuit

section Peel

namespace Circuit

variable {X ι : Type} [Fintype X] (g : Circuit ι X) (r : Rotor)

def state (S : Finset ι) := g.run r S *ᵥ emptyWave X
def weight (S : Finset ι) (A : Op X) := ev (g.state r S) A

theorem state_unit (S : Finset ι) : mass (g.state r S) = 1 := by
  rw [state,act_norm (g.run_unit r S),empty_mass]

theorem weight_restrict {S T : Finset ι} (h : T ⊆ S) {A : Op X}
    (hc : ∀ i ∈ S, i ∉ T → Commute A (g.P i)) :
    g.weight r S A = g.weight r T A := by
  simp only [weight,state,ev_post]
  exact congrArg (ev (emptyWave X)) (g.run_restrict r h hc)

theorem weight_insert [DecidableEq ι] {S : Finset ι} {i : ι} (hi : i ∉ S)
    {A : Op X} (h : Anti (g.P i) A) :
    g.weight r (insert i S) A = (r.cos:ℂ)*g.weight r S A -
      (r.sin:ℂ)*g.weight r S (g.P i * A) := by
  unfold weight state
  rw [g.run_insert r hi,← Matrix.mulVec_mulVec,ev_post,← act,g.gate_anti r i h,ev_sub,
    ev_smul,ev_smul]

def Witness (S : Finset ι) (A : Op X) : Prop :=
  ∀ i ∈ S, ∃ z : X, Anti (pauliZ z) (g.P i) ∧ Commute (pauliZ z) A ∧
    ∀ j ∈ S, j ≠ i → Commute (pauliZ z) (g.P j)

theorem weight_pure {S : Finset ι} {A : Op X} (ha : ∀ i ∈ S, Anti (g.P i) A)
    (hw : g.Witness S A) :
    g.weight r S A = (r.cos:ℂ)^S.card * ev (emptyWave X) A := by
  induction S using Finset.induction_on with
  | empty => rw [weight,state,show g.run r ∅ = 1 from Finset.noncommProd_empty (g.gate r) _,
      Matrix.one_mulVec,Finset.card_empty,pow_zero,one_mul]
  | @insert i S hi ih =>
    obtain ⟨z,hz,he,ho⟩ := hw i (Finset.mem_insert_self ..)
    have hc := g.run_commute r S (A := pauliZ z) fun j hj =>
      ho j (Finset.mem_insert_of_mem hj) (ne_of_mem_of_not_mem hj hi)
    have hv : pauliZ z *ᵥ g.state r S = g.state r S := by
      rw [state,Matrix.mulVec_mulVec,hc.eq,← Matrix.mulVec_mulVec,empty_z]
    have zero : g.weight r S (g.P i * A) = 0 := (hz.mul_right he).zero (z_adj z) hv
    have hw' : g.Witness S A := by
      intro j hj
      obtain ⟨w,a,b,c⟩ := hw j (Finset.mem_insert_of_mem hj)
      exact ⟨w,a,b,fun k hk => c k (Finset.mem_insert_of_mem hk)⟩
    rw [g.weight_insert r hi (ha i (Finset.mem_insert_self ..)),zero,mul_zero,sub_zero,
      ih (fun j hj => ha j (Finset.mem_insert_of_mem hj)) hw',Finset.card_insert_of_notMem hi,
      pow_succ',mul_assoc]

end Circuit

end Peel

section Bipart

theorem z_z {X : Type} [Fintype X] (x y : X) : Commute (pauliZ x) (pauliZ y) := by
  by_cases h : x = y
  · rw [h]
  rw [← yx y]
  exact (z_y h).mul_right (z_x h)

structure Bipart (ι X : Type) where
  src : ι → X
  dst : ι → X
  apart : ∀ i j, src i ≠ dst j
  unique : ∀ {i j}, src i = src j → dst i = dst j → i = j

namespace Bipart

variable {ι X : Type} (g : Bipart ι X) [Fintype X]

def circuit : Circuit ι X where
  P i := skewY (g.src i) * pauliX (g.dst i)
  skew i := by
    rw [Matrix.conjTranspose_mul,x_adj,y_adj,mul_neg,(x_y (g.apart i i).symm).eq]
  sq i := by
    rw [← mul_assoc,mul_assoc (skewY _),(x_y (g.apart i i).symm).eq,
      ← mul_assoc,y_square,mul_assoc,x_square,mul_one]
  commute i j := ((y_y _ _).mul_left (x_y (g.apart j i).symm)).mul_right
    (((x_y (g.apart i j).symm).symm).mul_left (x_x _ _))

theorem z_src (i j : ι) (h : g.src i = g.src j) : Anti (pauliZ (g.src i)) (g.circuit.P j) := by
  rw [h]
  exact (anti_zy _).mul_right (z_x (g.apart j j))

theorem z_dst (i j : ι) (h : g.dst i = g.dst j) : Anti (pauliZ (g.dst i)) (g.circuit.P j) := by
  rw [h]
  exact (anti_zx _).right_mul (z_y (g.apart j j).symm)

theorem z_src_off (i j : ι) (h : g.src i ≠ g.src j) :
    Commute (pauliZ (g.src i)) (g.circuit.P j) :=
  (z_y h).mul_right (z_x (g.apart i j))

theorem z_dst_off (i j : ι) (h : g.dst i ≠ g.dst j) :
    Commute (pauliZ (g.dst i)) (g.circuit.P j) :=
  (z_y (g.apart j i).symm).mul_right (z_x h)

variable [Fintype ι] [DecidableEq ι]

def left (i : ι) := Finset.univ.filter fun j => g.src i = g.src j
def right (i : ι) := Finset.univ.filter fun j => g.dst i = g.dst j
def outer (i : ι) := (g.left i).erase i ∪ (g.right i).erase i

omit [Fintype X] [DecidableEq ι] in
theorem mem_left {i j : ι} : j ∈ g.left i ↔ g.src i = g.src j := by simp [left]
omit [Fintype X] [DecidableEq ι] in
theorem mem_right {i j : ι} : j ∈ g.right i ↔ g.dst i = g.dst j := by simp [right]
omit [Fintype X] in
theorem mem_outer {i j : ι} : j ∈ g.outer i ↔
    j ≠ i ∧ (g.src i = g.src j ∨ g.dst i = g.dst j) := by
  simp only [outer,Finset.mem_union,Finset.mem_erase,mem_left,mem_right,and_or_left]

theorem outer_witness (i : ι) {A : Op X}
    (he : ∀ z, z ≠ g.src i → z ≠ g.dst i → Commute (pauliZ z) A) :
    g.circuit.Witness (g.outer i) A := by
  intro j hj
  obtain ⟨hn,hj'|hj'⟩ := g.mem_outer.mp hj
  · have hd : g.dst j ≠ g.dst i := fun hd => hn (g.unique hj'.symm hd)
    refine ⟨g.dst j,g.z_dst j j rfl,he _ (g.apart i j).symm hd,?_⟩
    intro k hk hkj
    apply g.z_dst_off
    intro hh
    rcases (g.mem_outer.mp hk).2 with hs|ht
    · exact hkj (g.unique (hs.symm.trans hj') hh.symm)
    exact hd (hh.trans ht.symm)
  · have hs : g.src j ≠ g.src i := fun hs => hn (g.unique hs hj'.symm)
    refine ⟨g.src j,g.z_src j j rfl,he _ hs (g.apart j i),?_⟩
    intro k hk hkj
    apply g.z_src_off
    intro hh
    rcases (g.mem_outer.mp hk).2 with ht|hd
    · exact hs (hh.trans ht.symm)
    exact hkj (g.unique hh.symm (hd.symm.trans hj'))

omit [DecidableEq ι] in
theorem left_witness (i : ι) : g.circuit.Witness (g.left i) (pauliZ (g.src i)) := by
  intro j hj
  refine ⟨g.dst j,g.z_dst j j rfl,z_z _ _,?_⟩
  intro k hk hkj
  exact g.z_dst_off j k fun hd => hkj
    (g.unique ((g.mem_left.mp hk).symm.trans (g.mem_left.mp hj)) hd.symm)

omit [DecidableEq ι] in
theorem right_witness (i : ι) : g.circuit.Witness (g.right i) (pauliZ (g.dst i)) := by
  intro j hj
  refine ⟨g.src j,g.z_src j j rfl,z_z _ _,?_⟩
  intro k hk hkj
  exact g.z_src_off j k fun hs => hkj
    (g.unique hs.symm ((g.mem_right.mp hk).symm.trans (g.mem_right.mp hj)))

structure Regular : Prop where
  l : ∀ i, (g.left i).card = 4
  r : ∀ i, (g.right i).card = 4

omit [Fintype X] in
theorem Regular.outer_size {g : Bipart ι X} (h : g.Regular) (i : ι) : (g.outer i).card = 6 := by
  have hd : Disjoint ((g.left i).erase i) ((g.right i).erase i) := by
    refine Finset.disjoint_left.mpr fun j hj hk => (Finset.mem_erase.mp hj).1 ?_
    exact g.unique (g.mem_left.mp (Finset.mem_erase.mp hj).2).symm
      (g.mem_right.mp (Finset.mem_erase.mp hk).2).symm
  rw [outer,Finset.card_union_of_disjoint hd,Finset.card_erase_of_mem (g.mem_left.mpr rfl),
    Finset.card_erase_of_mem (g.mem_right.mpr rfl),h.l,h.r]

end Bipart

theorem Circuit.Witness.mono {ι X : Type} [Fintype X] {g : Circuit ι X}
    {S T : Finset ι} {A : Op X} (hw : g.Witness S A) (h : T ⊆ S) : g.Witness T A := by
  intro j hj
  obtain ⟨z,a,b,c⟩ := hw j (h hj)
  exact ⟨z,a,b,fun k hk => c k (h hk)⟩

end Bipart

section LocalGate

variable {ι X : Type} [Fintype ι] [Fintype X]

theorem Circuit.weight_jump [DecidableEq ι] (g : Circuit ι X) (r : Rotor)
    {S : Finset ι} {i : ι} (hi : i ∈ S) (hs : S.card = 4)
    {A B : Op X} (hp : g.P i * A = B)
    (hc : ∀ j, j ∉ S → Commute A (g.P j))
    (ha : ∀ j ∈ S, Anti (g.P j) A) (hb : ∀ j ∈ S, Anti (g.P j) B)
    (hwa : g.Witness (S.erase i) A) (hwb : g.Witness S B)
    (ea : ev (emptyWave X) A = 0) (eb : ev (emptyWave X) B = 1) :
    ev (g.state r Finset.univ) A = -(r.sin:ℂ) * (r.cos:ℂ)^3 := by
  have he := Finset.erase_subset i S
  change g.weight r Finset.univ A = _
  rw [g.weight_restrict r (Finset.subset_univ S) (fun j _ => hc j),
    ← Finset.insert_erase hi,g.weight_insert r (Finset.notMem_erase i S) (ha i hi),hp,
    g.weight_pure r (fun j hj => ha j (he hj)) hwa,
    g.weight_pure r (fun j hj => hb j (he hj)) (hwb.mono he),ea,eb,
    Finset.card_erase_of_mem hi,hs,mul_zero,mul_zero,zero_sub,mul_one,neg_mul]

namespace Bipart

variable {g : Bipart ι X} (h : g.Regular) (r : Rotor) (i : ι)
include h

theorem Regular.src_mean :
    ev (g.circuit.state r Finset.univ) (pauliZ (g.src i)) = (r.cos:ℂ)^4 := by
  change g.circuit.weight r _ _ = _
  rw [g.circuit.weight_restrict r (Finset.subset_univ (g.left i))
    (fun j _ hj => g.z_src_off i j (mt g.mem_left.mpr hj)),
    g.circuit.weight_pure r (fun j hj => (g.z_src i j (g.mem_left.mp hj)).symm)
      (g.left_witness i),empty_ev_z,h.l,mul_one]

theorem Regular.dst_mean :
    ev (g.circuit.state r Finset.univ) (pauliZ (g.dst i)) = (r.cos:ℂ)^4 := by
  change g.circuit.weight r _ _ = _
  rw [g.circuit.weight_restrict r (Finset.subset_univ (g.right i))
    (fun j _ hj => g.z_dst_off i j (mt g.mem_right.mpr hj)),
    g.circuit.weight_pure r (fun j hj => (g.z_dst i j (g.mem_right.mp hj)).symm)
      (g.right_witness i),empty_ev_z,h.r,mul_one]

theorem Regular.zz_mean :
    ev (g.circuit.state r Finset.univ) (pauliZ (g.src i) * pauliZ (g.dst i)) = (r.cos:ℂ)^6 := by
  let A := pauliZ (g.src i) * pauliZ (g.dst i)
  have hc (j : ι) (_ : j ∈ Finset.univ) (hj : j ∉ g.outer i) : Commute A (g.circuit.P j) := by
    by_cases hj' : j = i
    · subst j
      exact ((g.z_src i i rfl).symm.both (g.z_dst i i rfl).symm).symm
    exact (g.z_src_off i j (fun e => hj (g.mem_outer.mpr ⟨hj',.inl e⟩))).mul_left
      (g.z_dst_off i j (fun e => hj (g.mem_outer.mpr ⟨hj',.inr e⟩)))
  have ha (j : ι) (hj : j ∈ g.outer i) : Anti (g.circuit.P j) A := by
    obtain ⟨hn,he|he⟩ := g.mem_outer.mp hj
    · exact (g.z_src i j he).symm.mul_right
        (g.z_dst_off i j fun e => hn (g.unique he e).symm).symm
    exact (g.z_dst i j he).symm.right_mul
      (g.z_src_off i j fun e => hn (g.unique e he).symm).symm
  change g.circuit.weight r Finset.univ A = _
  rw [g.circuit.weight_restrict r (Finset.subset_univ (g.outer i)) hc,
    g.circuit.weight_pure r ha (g.outer_witness i (fun _ _ _ => (z_z _ _).mul_right (z_z _ _))),
    h.outer_size,show ev (emptyWave X) A = 1 from empty_ev_zz _ _,mul_one]

theorem Regular.xx_mean :
    ev (g.circuit.state r Finset.univ) (pauliX (g.src i) * pauliX (g.dst i)) =
      -(r.sin:ℂ) * (r.cos:ℂ)^3 := by
  refine g.circuit.weight_jump r ((g.mem_left (i:=i) (j:=i)).mpr rfl) (h.l i)
    (B := pauliZ (g.src i)) ?_ ?_ ?_ ?_ ?_ (g.left_witness i) ?_ (empty_ev_z _)
  · change skewY _ * pauliX _ * _ = _
    rw [← mul_assoc,mul_assoc (skewY _),(x_x _ _).eq,← mul_assoc,yx,mul_assoc,x_square,mul_one]
  · intro j hj
    exact (((x_y (mt g.mem_left.mpr hj)).mul_right (x_x _ _))).mul_left
      ((x_y (g.apart j i).symm).mul_right (x_x _ _))
  · intro j hj
    rw [g.mem_left.mp hj]
    exact ((anti_yx _).symm.mul_right (x_x _ _)).symm.mul_right
      ((x_y (g.apart j i).symm).mul_right (x_x _ _)).symm
  · exact fun j hj => (g.z_src i j (g.mem_left.mp hj)).symm
  · apply Circuit.Witness.mono (g.outer_witness i (fun _ hs hd => (z_x hs).mul_right (z_x hd)))
    exact Finset.subset_union_left
  exact ((anti_zx _).mul_right (z_x (g.apart i i))).zero (z_adj _) (empty_z _)

theorem Regular.yy_mean :
    ev (g.circuit.state r Finset.univ) (skewY (g.src i) * skewY (g.dst i)) =
      -(r.sin:ℂ) * (r.cos:ℂ)^3 := by
  refine g.circuit.weight_jump r ((g.mem_right (i:=i) (j:=i)).mpr rfl) (h.r i)
    (B := pauliZ (g.dst i)) ?_ ?_ ?_ ?_ ?_ (g.right_witness i) ?_ (empty_ev_z _)
  · change skewY _ * pauliX _ * _ = _
    rw [← mul_assoc,mul_assoc (skewY _),(x_y (g.apart i i).symm).eq,← mul_assoc,y_square,
      mul_assoc,xy,neg_one_mul,neg_neg]
  · intro j hj
    exact ((y_y _ _).mul_right (x_y (g.apart i j).symm).symm).mul_left
      ((y_y _ _).mul_right (x_y (Ne.symm (mt g.mem_right.mpr hj))).symm)
  · intro j hj
    rw [g.mem_right.mp hj]
    exact ((anti_yx _).right_mul (y_y _ _)).symm.right_mul
      ((y_y _ _).mul_right (x_y (g.apart i j).symm).symm).symm
  · exact fun j hj => (g.z_dst i j (g.mem_right.mp hj)).symm
  · apply Circuit.Witness.mono (g.outer_witness i (fun _ hs hd => (z_y hs).mul_right (z_y hd)))
    exact Finset.subset_union_right
  exact ((anti_zy _).mul_right (z_y (g.apart i i))).zero (z_adj _) (empty_z _)

end Bipart

end LocalGate

section TrialTilt

variable {X : Type} [Fintype X]

structure Tilt (U : Op X) (c s : ℝ) : Prop where
  unit : IsGate U
  xx : ∀ x, act U (pauliX x) = (c:ℂ) • pauliX x + (s:ℂ) • pauliZ x
  yy : ∀ x, act U (skewY x) = skewY x
  zz : ∀ x, act U (pauliZ x) = (c:ℂ) • pauliZ x - (s:ℂ) • pauliX x

theorem Tilt.exists_unit (X : Type) [Fintype X] {c s : ℝ} (hc : 0 ≤ c) (he : c^2+s^2=1) :
    ∃ U : Op X, Tilt U c s := by
  obtain ⟨r,rfl,rfl⟩ := rotor_exists hc he
  obtain ⟨U,hU,hx,hn⟩ := turns X r.unit
  have he' : (r.a:ℂ)^2 + (r.b:ℂ)^2 = 1 := by exact_mod_cast r.unit
  have h2 : (r.sin:ℂ) = (r.a:ℂ)*r.b + (r.a:ℂ)*r.b := by
    simp only [Rotor.sin,Complex.ofReal_mul,Complex.ofReal_ofNat]
    ring
  refine ⟨U,hU,?_,?_,?_⟩
  · intro x
    rw [pauliX,act_add,hx,hx,h2]
    simp only [changed,Bool.not_false,Bool.not_true,Rotor.cos,Complex.ofReal_sub,
      Complex.ofReal_pow,sub_smul,add_smul,smul_add,pauliZ,two_smul,smul_sub]
    abel
  · intro x
    rw [skewY,act_sub,hx,hx]
    conv_rhs => rw [← one_smul ℂ (ladder x false - _),← he']
    simp only [changed,Bool.not_false,Bool.not_true,add_smul,smul_sub]
    abel
  intro x
  rw [pauliZ,act_sub,hU.one,act_smul,hn,turn_number,h2]
  simp only [Rotor.cos,Complex.ofReal_sub,Complex.ofReal_pow,two_smul,sub_smul,smul_sub,
    add_smul,smul_add,pauliX]
  have h1 : (1:Op X) = (r.a:ℂ)^2 • (1:Op X) + (r.b:ℂ)^2 • (1:Op X) := by
    rw [← add_smul,he',one_smul]
  conv_lhs => lhs; rw [h1]
  abel

theorem pair_reverse (ψ : Wave X) (x y : X) :
    pair (pureMoments ψ) x y = pair (pureMoments ψ) y x := by
  rw [pair_pure,pair_pure,← hop_adj x y,ev_adjoint,Complex.conj_re]

theorem pair_xy (ψ : Wave X) {x y : X} (h : x ≠ y) :
    4 * pair (pureMoments ψ) x y =
      (ev ψ (pauliX x * pauliX y - skewY x * skewY y)).re := by
  have he : pauliX x * pauliX y - skewY x * skewY y =
      hop x y + hop y x + (hop x y + hop y x) := by
    simp only [pauliX,skewY,hop,add_mul,mul_add,sub_mul,mul_sub,ladder_commute h false true]
    abel
  rw [he,← hop_adj x y,ev_add,ev_add,ev_adjoint,pair_pure]
  simp only [Complex.add_re,Complex.conj_re]
  ring

variable {U V : Op X} {c s : ℝ}

theorem Tilt.average_z (hu : Tilt U c s) (hv : Tilt V c (-s)) (ψ : Wave X) (x : X) :
    ev (U *ᵥ ψ) (pauliZ x) + ev (V *ᵥ ψ) (pauliZ x) =
    2 * (c:ℂ) * ev ψ (pauliZ x) := by
  rw [ev_post,ev_post,← act,← act,hu.zz,hv.zz,ev_sub,ev_sub,ev_smul,ev_smul,
    ev_smul,Complex.ofReal_neg]
  ring

theorem Tilt.average_xy (hu : Tilt U c s) (hv : Tilt V c (-s)) (ψ : Wave X) (x y : X) :
    ev (U *ᵥ ψ) (pauliX x * pauliX y - skewY x * skewY y) +
    ev (V *ᵥ ψ) (pauliX x * pauliX y - skewY x * skewY y) =
    2 * ((c:ℂ)^2 * ev ψ (pauliX x * pauliX y) + (s:ℂ)^2 * ev ψ (pauliZ x * pauliZ y) -
      ev ψ (skewY x * skewY y)) := by
  rw [ev_post,ev_post,← act,← act,act_sub,act_sub]
  simp only [hu.unit.act_mul,hv.unit.act_mul,hu.xx,hv.xx,hu.yy,hv.yy,add_mul,mul_add,
    Matrix.smul_mul,Matrix.mul_smul,ev_add,ev_sub,ev_smul,Complex.ofReal_neg]
  ring

end TrialTilt

section TrialMean

variable {ι X : Type} [Fintype ι] [Fintype X] {U V : Op X} {c s : ℝ}

def pairSum (ψ φ : Wave X) (x y : X) :=
  pair (pureMoments ψ) x y + pair (pureMoments φ) x y

theorem pairSum_symm (ψ φ : Wave X) (x y : X) : pairSum ψ φ x y = pairSum ψ φ y x := by
  rw [pairSum,pairSum,pair_reverse ψ x y,pair_reverse φ x y]

theorem Tilt.average_n (hu : Tilt U c s) (hv : Tilt V c (-s))
    {ψ : Wave X} (hψ : mass ψ = 1) (x : X) {q : ℝ} (hq : ev ψ (pauliZ x) = q) :
    pairSum (U *ᵥ ψ) (V *ᵥ ψ) x x = 1-c*q := by
  have h := hu.average_z hv ψ x
  rw [hq,pauliZ,ev_sub,ev_sub,ev_smul,ev_smul,ev_one,ev_one,act_norm hu.unit,
    act_norm hv.unit,hψ] at h
  have he := congrArg Complex.re h
  simp [Complex.mul_re,Complex.mul_im] at he
  rw [pairSum,pair_pure,pair_pure]
  linarith

def kineticTrial (r : Rotor) (c : ℝ) := (1-c^2)*(r.cos^6+r.sin*r.cos^3)/4

theorem Bipart.Regular.average_hop {g : Bipart ι X} (h : g.Regular) (r : Rotor)
    (hu : Tilt U c s) (hv : Tilt V c (-s)) (hs : c^2+s^2=1) (i : ι) :
    pairSum (U *ᵥ g.circuit.state r Finset.univ) (V *ᵥ g.circuit.state r Finset.univ)
      (g.src i) (g.dst i) = 2 * kineticTrial r c := by
  have he := hu.average_xy hv (g.circuit.state r Finset.univ) (g.src i) (g.dst i)
  rw [h.xx_mean,h.yy_mean,h.zz_mean] at he
  have hh := congrArg Complex.re he
  rw [Complex.add_re,← pair_xy _ (g.apart i i),← pair_xy _ (g.apart i i)] at hh
  simp only [← Complex.ofReal_pow,← Complex.ofReal_neg,← Complex.ofReal_mul,← Complex.ofReal_add,
    ← Complex.ofReal_sub,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.re_ofNat,
    Complex.im_ofNat] at hh
  rw [pairSum,kineticTrial]
  linear_combination hh/4 + (r.cos^6/2)*hs

end TrialMean

end XY

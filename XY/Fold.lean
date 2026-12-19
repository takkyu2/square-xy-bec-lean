module

public import XY.Symmetry

/-!
# An extreme joining and a new basis for the two copies
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY

section Twins

variable {X Y : Type} {m n : Table X}

def layer (X : Type) (b : Bool) : X ↪ X × Bool := ⟨fun i => (i,b),fun _ _ h => congrArg Prod.fst h⟩
def rung (x : X) : Bool ↪ X × Bool := ⟨fun b => (x,b),fun _ _ h => congrArg Prod.snd h⟩
def both (f : X ↪ Y) : (X × Bool) ↪ (Y × Bool) := f.prodMap (Function.Embedding.refl Bool)

@[simp] theorem layer_apply (b : Bool) (i : X) : layer X b i = (i,b) := rfl
@[simp] theorem rung_apply (x : X) (b : Bool) : rung x b = (x,b) := rfl
@[simp] theorem both_apply (f : X ↪ Y) (z) : both f z = (f z.1,z.2) := rfl

def twins : Config (X × Bool) ≃ Config X × Config X where
  toFun σ := (σ ∘ layer X false,σ ∘ layer X true)
  invFun p z := if z.2 then p.2 z.1 else p.1 z.1
  left_inv := by intro σ; funext z; rcases z with ⟨i,_|_⟩ <;> rfl
  right_inv := by rintro ⟨a,b⟩; rfl

def selectW (b : Bool) (w : Word (X × Bool)) : Word X :=
  w.filterMap fun z => if z.1.2 = b then some (z.1.1,z.2) else none

def productState (m n : Table X) : Table (X × Bool) :=
  fun w => m (selectW false w) * n (selectW true w)

def tensorWave (ψ φ : Wave X) : Wave (X × Bool) := fun σ => ψ (twins σ).1 * φ (twins σ).2

theorem selectW_relabel (b : Bool) (f : X ↪ Y) (w : Word (X × Bool)) :
    selectW b (relabel (both f) w) = relabel f (selectW b w) := by
  induction w with
  | nil => rfl
  | cons z w ih =>
    rcases z with ⟨⟨x,c⟩,d⟩
    unfold selectW at *
    by_cases he : c = b <;> simp [he,ih]

theorem product_pull (f : X ↪ Y) (m n : Table Y) :
    pull (both f) (productState m n) = productState (pull f m) (pull f n) := by
  funext w
  simp [pull,productState,selectW_relabel]

theorem selectW_layer (b c : Bool) (w : Word X) :
    selectW b (relabel (layer X c) w) = if c=b then w else [] := by
  induction w with
  | nil => simp [selectW,relabel]
  | cons z w ih =>
    obtain ⟨x,d⟩ := z
    unfold selectW at *
    by_cases he : c=b <;> simp [he] at ih ⊢ <;> assumption

theorem product_layer (hm : Valid m) (hn : Valid n) (b : Bool) :
    pull (layer X b) (productState m n) = if b then n else m := by
  funext w
  cases b <;> simp [pull,productState,selectW_layer,hm.unit,hn.unit]

theorem both_cover {Z : Type} [Fintype Z] (g : Z ↪ X × Bool) :
    ∃ (F : Finset X) (i : Z ↪ F × Bool), i.trans (both (inPatch F)) = g := by
  let F := Finset.univ.image (fun z => (g z).1)
  let f (z : Z) : F × Bool := (⟨(g z).1,Finset.mem_image_of_mem (fun z => (g z).1)
    (Finset.mem_univ z)⟩,(g z).2)
  have he (z) : both (inPatch F) (f z) = g z := rfl
  exact ⟨F,⟨f,fun _ _ h => g.injective (congrArg (both (inPatch F)) h)⟩,rfl⟩

theorem valid_both {r : Table (X × Bool)}
    (h : ∀ F : Finset X, pull (both (inPatch F)) r ∈ ensembles _) : Valid r := by
  intro Z _ f
  obtain ⟨F,i,hi⟩ := both_cover f
  change pull f r ∈ ensembles Z
  rw [← hi,← pull_comp]
  exact Rep.normal ((show Rep _ from ensemble_family (h F)).restrict i) (by rw [pull_apply,relabel_nil]; exact ensemble_empty (h F))

variable [Fintype X]

theorem tensor_action (ψ φ : Wave X) (w : Word (X × Bool)) (σ : Config (X × Bool)) :
    (wordOp w *ᵥ tensorWave ψ φ) σ =
    (wordOp (selectW false w) *ᵥ ψ) (twins σ).1 *
    (wordOp (selectW true w) *ᵥ φ) (twins σ).2 := by
  induction w generalizing σ with
  | nil => simp [selectW,tensorWave]
  | cons z w ih =>
    rcases z with ⟨⟨x,b⟩,d⟩
    rw [wordOp_cons,← Matrix.mulVec_mulVec,ladder_action_dec,ih]
    have he (c : Bool) (u : Bool) :
        Function.update σ (x,b) u ∘ layer X c = if b = c then
          Function.update (σ ∘ layer X c) x u else σ ∘ layer X c := by
      funext i
      cases b <;> cases c <;> simp [Function.update_apply]
    simp only [twins,Equiv.coe_fn_mk]
    rw [he false (!d),he true (!d)]
    by_cases hx : σ (x,b) = d <;> cases b <;> simp [selectW,← Matrix.mulVec_mulVec,ladder_apply,hx]

theorem tensor_moments (ψ φ : Wave X) :
    pureMoments (tensorWave ψ φ) = productState (pureMoments ψ) (pureMoments φ) := by
  funext w
  rw [pureMoments,ev,← Equiv.sum_comp twins.symm, Fintype.sum_prod_type]
  simp only [tensor_action,tensorWave,Equiv.apply_symm_apply,productState,pureMoments,ev,
    map_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem product_ensemble (hm : m ∈ ensembles X) (hn : n ∈ ensembles X) :
    productState m n ∈ ensembles (X × Bool) := by
  obtain ⟨ψ,rfl⟩ := ensemble_family hm
  obtain ⟨φ,rfl⟩ := ensemble_family hn
  have he : productState (family ψ) (family φ) =
      family (fun p : Config X × Config X => tensorWave (ψ p.1) (φ p.2)) := by
    funext w
    simp only [family,Fintype.sum_prod_type,Finset.sum_apply,tensor_moments,productState,
      Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
  refine Rep.normal ?_ (by
    change family ψ [] * family φ [] = 1
    rw [ensemble_empty hm,ensemble_empty hn,one_mul])
  rw [he]
  exact rep_family _

omit [Fintype X] in
theorem Valid.product (hm : Valid m) (hn : Valid n) : Valid (productState m n) := by
  refine valid_both fun F => ?_
  rw [product_pull]
  exact product_ensemble (hm _ _) (hn _ _)

end Twins

section Joint

variable {t μ : ℝ} {ω η : State} {r : Table Layers}

def marginal (r : Table Layers) (b : Bool) : State := pull (layer Cell b) r

theorem Stationary.marginal (h : Stationary layers r) (b : Bool) : TI (XY.marginal r b) := by
  refine ⟨h.1.restrict (layer Cell b),?_⟩
  intro x w
  have he := h.2 x (relabel (layer Cell b) w)
  rw [Shifts.word,relabel_comp] at he
  rw [XY.marginal,pull_apply,relabel_comp]
  exact he

def Joint (t μ : ℝ) (r : Table Layers) :=
  Stationary layers r ∧ ∀ b, Minimizes t μ (marginal r b)

theorem product_stationary (h : TI ω) (k : TI η) : Stationary layers (productState ω η) := by
  refine ⟨h.1.valid.product k.1.valid,?_⟩
  intro x w
  let f : Cell ↪ Cell := ⟨(x+·),fun _ _ he => add_left_cancel he⟩
  change productState ω η (relabel (both f) w) = _
  simp only [productState,selectW_relabel]
  exact congrArg₂ (· * ·) (h.2 x _) (k.2 x _)

theorem product_joint (h : Minimizes t μ ω) (k : Minimizes t μ η) :
    Joint t μ (productState ω η) := by
  refine ⟨product_stationary h.1 k.1,?_⟩
  intro b
  rw [marginal,product_layer h.1.1.valid k.1.1.valid]
  cases b
  · exact h
  · exact k

theorem compact_joint (t μ : ℝ) : IsCompact {r | Joint t μ r} := by
  simp only [Joint,Set.ofPred_and,Set.ofPred_forall]
  refine (stationary_compact layers).inter_right (isClosed_iInter fun b => ?_)
  exact (min_compact t μ).isClosed.preimage (continuous_relabel (layer Cell b))

theorem Joint.split {p q : Table Layers} (h : Joint t μ r) (hp : Stationary layers p)
    (hq : Stationary layers q) (he : Mid r p q) : Joint t μ p ∧ Joint t μ q := by
  have hm (b : Bool) := (h.2 b).split (hp.marginal b) (hq.marginal b)
    (show Mid (marginal r b) (marginal p b) (marginal q b) from fun _ => he _)
  exact ⟨⟨hp,fun b => (hm b).1⟩,⟨hq,fun b => (hm b).2⟩⟩

def difference (w : Word Cell) (r : Table Layers) := marginal r false w - marginal r true w

theorem ergodic_witness (h : Minimizes t μ ω) (k : Minimizes t μ η)
    {w : Word Cell} (hne : ω w ≠ η w) :
    ∃ r, Joint t μ r ∧ ErgodicTable layers r ∧ difference w r ≠ 0 := by
  let r := productState ω η
  let z := conj (ω w - η w)
  let f (p : Table Layers) := (z * difference w p).re
  have hc : Continuous f := by unfold f difference marginal pull; fun_prop
  have ha (p q u) (hm : Mid u p q) : f u = (f p + f q)/2 := by
    unfold f difference marginal pull
    rw [hm,hm]
    simp
    ring
  obtain ⟨p,hp,he,hm⟩ := peak (compact_joint t μ) (product_joint h k) hc ha
  have hv : 0 < f r := by
    have hw : difference w r = ω w - η w := by
      simp only [difference,r,marginal,product_layer h.1.1.valid k.1.1.valid,ite_true,
        Bool.false_eq_true,ite_false]
    rw [show f r = (z * difference w r).re from rfl,hw,show z = conj (ω w - η w) from rfl,Complex.conj_mul',
      ← Complex.ofReal_pow,Complex.ofReal_re]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
  refine ⟨p,hp,⟨hp.1,?_⟩,?_⟩
  · intro u v hu hv' hmid
    obtain ⟨hu',hv''⟩ := Joint.split hp hu hv' hmid
    exact hm _ hu' _ hv'' hmid
  · intro hz
    have hb : 0 < f p := hv.trans_le he
    simp [f,hz] at hb

end Joint

section Align

variable {r : Table Layers} {z : ℂ} {t μ : ℝ}

def relative (z : ℂ) (p : Layers) := if p.2 then z else 1

def linkW (x : Cell) : Word Layers := [((x,false),true),((x,true),false)]
def Aligned (r : Table Layers) := r (linkW 0) = r (adjW (linkW 0))

def linkSample (r : Table Layers) (x : Cell) :=
  (r (linkW 0 ++ adjW (linkW x)) + r (adjW (linkW 0) ++ linkW x)) -
  (r (linkW 0 ++ linkW x) + r (adjW (linkW 0) ++ adjW (linkW x)))

theorem relative_unit (hz : ‖z‖ = 1) (p) : ‖relative z p‖ = 1 := by
  rw [relative]
  split <;> simp [hz]

theorem relative_shift (z : ℂ) (x p) :
    relative z (layers.τ x p) = relative z p := rfl

theorem marginal_rotate (r : Table Layers) (z : ℂ) (b : Bool) :
    marginal (rotate (relative z) r) b = phase (if b then z else 1) (marginal r b) := by
  rw [marginal,rotate_pull]
  rfl

theorem Joint.relative_phase (h : Joint t μ r) (hz : ‖z‖ = 1) :
    Joint t μ (rotate (relative z) r) := by
  refine ⟨h.1.rotate (relative_unit hz) (relative_shift z),?_⟩
  intro b
  rw [marginal_rotate]
  apply (h.2 b).phase
  split <;> simp [hz]

theorem difference_rotate (r : Table Layers) (hz : ‖z‖ = 1) (w) (hw : charge w = 0) :
    difference w (rotate (relative z) r) = difference w r := by
  rw [difference,difference,marginal_rotate,marginal_rotate]
  simp only [Bool.false_eq_true,ite_false,ite_true,phase_neutral hz _ _ hw,
    phase_neutral (norm_one (α := ℂ)) _ _ hw]

theorem link_phase (r : Table Layers) (z : ℂ) (x : Cell) :
    rotate (relative z) r (linkW x) = z * r (linkW x) := by
  rw [rotate]
  congr 1
  simp [wordPhase,linkW,relative]

theorem align_scalar (x : ℂ) : ∃ z : ℂ, ‖z‖ = 1 ∧ z*x = conj (z*x) := by
  by_cases he : x = 0
  · exact ⟨1,norm_one,by simp [he]⟩
  refine ⟨conj x / (‖x‖ : ℂ),?_,?_⟩
  · rw [norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr he)]
  rw [div_mul_eq_mul_div,Complex.conj_mul']
  simp

theorem aligned_witness {ω η : State} (h : Minimizes t μ ω) (k : Minimizes t μ η)
    {w : Word Cell} (hw : charge w = 0) (hne : ω w ≠ η w) :
    ∃ r, Joint t μ r ∧ ErgodicTable layers r ∧ Aligned r ∧ difference w r ≠ 0 := by
  obtain ⟨p,hp,he,hn⟩ := ergodic_witness h k hne
  obtain ⟨z,hz,ha⟩ := align_scalar (p (linkW 0))
  have hj := hp.relative_phase hz
  refine ⟨_,hj,he.rotate (relative_unit hz) (relative_shift z),?_,?_⟩
  · rw [Aligned,hj.1.1.conj,link_phase]
    exact ha
  rwa [difference_rotate p hz _ hw]

theorem Aligned.sample (ha : Aligned r) (he : ErgodicTable layers r) :
    Tendsto (fun L => XY.sample L (linkSample r)) atTop (𝓝 0) := by
  have h₁ := (he.cluster (linkW 0) (adjW (linkW 0))).add
    (he.cluster (adjW (linkW 0)) (linkW 0))
  have h₂ := (he.cluster (linkW 0) (linkW 0)).add
    (he.cluster (adjW (linkW 0)) (adjW (linkW 0)))
  have h := h₁.sub h₂
  have hs (x : Cell) : layers.word x (linkW 0) = linkW x := by
    simp [layers,Shifts.word,linkW]
  have ht (x : Cell) : layers.word x (adjW (linkW 0)) = adjW (linkW x) := by
    rw [Shifts.word,relabel_adjW,← Shifts.word,hs]
  unfold Aligned at ha
  simp only [ht,hs] at h
  have hz : r (linkW 0) * r (adjW (linkW 0)) + r (adjW (linkW 0)) * r (linkW 0) -
      (r (linkW 0)*r (linkW 0) + r (adjW (linkW 0))*r (adjW (linkW 0))) = 0 := by rw [ha,sub_self]
  rw [hz] at h
  change Tendsto (fun L => XY.sample L (fun x => linkSample r x)) atTop (𝓝 0)
  simp only [linkSample, sample_sub, sample_add]
  exact h

end Align

section Tile

/-- Empty, symmetric, antisymmetric, doubly occupied. Before conjugation the
two middle labels index the single-particle configurations 10 and 01. -/
inductive Tile where
  | e | c | s | d
  deriving DecidableEq

open Tile

def base : Tile ≃ Config Bool where
  toFun
    | e => fun _ => false
    | c => fun b => !b
    | s => fun b => b
    | d => fun _ => true
  invFun σ := if σ false then (if σ true then d else c) else (if σ true then s else e)
  left_inv a := by cases a <;> rfl
  right_inv σ := by
    funext b
    cases b <;> cases hx : σ false <;> cases hy : σ true <;> simp [hx,hy]

instance tileFintype : Fintype Tile := Fintype.ofEquiv _ base.symm

theorem tile_sum {M : Type} [AddCommMonoid M] (f : Tile → M) :
    ∑ a, f a = f e + f c + f s + f d := by
  have hu : (Finset.univ : Finset Tile) = {d,s,c,e} := by
    ext a; cases a <;> simp
  rw [hu]
  simp [add_comm,add_left_comm]

theorem sum_base {M : Type} [AddCommMonoid M] (f : Config Bool → M) :
    ∑ σ, f σ = f (base e) + f (base c) + f (base s) + f (base d) := by
  rw [← base.sum_comp f,tile_sum]

def tileN : Tile → ℤ
  | e => 0
  | d => 2
  | _ => 1

def signS (a : Tile) : ℂ := if a = s then -1 else 1

def ket (a b : Tile) : Op Bool := wordOp (matrixWord (base a) (base b))

theorem ket_entry (a b i j : Tile) :
    ket a b (base i) (base j) = if i=a ∧ j=b then 1 else 0 := by
  simp only [ket,unit_entry,base.injective.eq_iff]

theorem tile_ext {A B : Op Bool} (h : ∀ i j, A (base i) (base j) = B (base i) (base j)) :
    A = B := by
  ext σ τ
  obtain ⟨i,rfl⟩ := base.surjective σ
  obtain ⟨j,rfl⟩ := base.surjective τ
  exact h _ _

theorem ket_adj (a b : Tile) : (ket a b)ᴴ = ket b a := by
  apply tile_ext
  intro i j
  simp [Matrix.conjTranspose_apply,ket_entry,and_comm]

theorem ket_mul (a b i j : Tile) :
    ket a b * ket i j = if b=i then ket a j else 0 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext σ
  rw [← Matrix.mulVec_mulVec]
  by_cases he : b = i <;> simp [ket,unit_action,he]

abbrev Row (X : Type) := X → Tile

def bits (X : Type) : Row X ≃ Config (X × Bool) where
  toFun σ i := base (σ i.1) i.2
  invFun α x := base.symm (fun b => α (x,b))
  left_inv σ := funext fun x => base.symm_apply_apply (σ x)
  right_inv α := by
    funext i
    exact congrFun (base.apply_symm_apply (fun b => α (i.1,b))) i.2

variable {X Y : Type}

@[simp] theorem bits_rung (σ : Row X) (i : X) : bits X σ ∘ rung i = base (σ i) := rfl

@[simp] theorem bits_both (σ : Row Y) (f : X ↪ Y) :
    bits Y σ ∘ both f = bits X (σ ∘ f) := rfl

variable [Fintype X]

def totalN (σ : Row X) : ℤ := ∑ i, tileN (σ i)

def parity (σ : Row X) : ℂ := ∏ i, signS (σ i)

theorem bits_count (σ : Row X) : countBits (bits X σ) = totalN σ := by
  rw [countBits,totalN,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ∑ b, deltaBit (base (σ i) b) = _
  rw [Fintype.sum_bool]
  cases σ i <;> rfl

theorem parity_sq (σ : Row X) : parity σ * parity σ = 1 := by
  rw [parity,← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  simp [signS]
  split <;> simp

theorem parity_real (σ : Row X) : conj (parity σ) = parity σ := by simp [parity,signS,apply_ite (starRingEnd ℂ)]

end Tile

section Mixer

open Tile

def rt : ℂ := (Real.sqrt 2 : ℂ)/2

@[simp] theorem rt_conj : conj rt = rt := by simp [rt,map_ofNat]

theorem rt_sq : rt^2 = 1/2 := by
  rw [rt,div_pow,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
  norm_num

def uEntry : Tile → Tile → ℂ
  | e,e | d,d => 1
  | c,c | s,c => rt
  | c,s => Complex.I * rt
  | s,s => -(Complex.I * rt)
  | _,_ => 0

def mixer : Op Bool := Matrix.of fun i j => uEntry (base.symm i) (base.symm j)

theorem mixer_entry (a b : Tile) : mixer (base a) (base b) = uEntry a b := by
  simp [mixer]

theorem mixer_isGate : IsGate mixer := by
  apply tile_ext
  intro a b
  rw [Matrix.mul_apply, sum_base, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply,mixer_entry,Complex.star_def,base.injective.eq_iff]
  cases a <;> cases b <;> simp [uEntry] <;> ring_nf <;> norm_num [rt_sq,Complex.I_sq]

def pipe (a : Tile) : Op Bool := ket e a + ket a d

def modeSign (b : Bool) : ℂ := if b then -Complex.I else Complex.I

theorem ladder_rung (b : Bool) :
    ladder b false = if b then ket e s + ket c d else ket e c + ket s d := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext σ
  obtain ⟨a,rfl⟩ := base.surjective σ
  have hu (a : Tile) (x : Bool) : Function.update (base a) x true =
      base (if x then (if base a false then d else s) else (if base a true then d else c)) := by
    funext y
    cases a <;> cases x <;> cases y <;> rfl
  rw [ladder_action_dec,Bool.not_false,hu]
  cases a <;> cases b <;> simp [ket,unit_action,Matrix.add_mulVec] <;> simp [base]

theorem mixer_intertwine (b : Bool) :
    ladder b false * mixer = mixer * (rt • (pipe c + modeSign b • pipe s)) := by
  apply tile_ext
  intro i j
  rw [ladder_rung,Matrix.mul_apply,Matrix.mul_apply, sum_base,sum_base]
  cases b <;> cases i <;> cases j <;>
    simp [mixer_entry,pipe,modeSign,ket_entry] <;> simp [uEntry] <;> ring_nf <;>
    norm_num [rt_sq,Complex.I_sq]

theorem mixer_ladder (b : Bool) :
    act mixer (ladder b false) = rt • (pipe c + modeSign b • pipe s) := by
  rw [act,mul_assoc,mixer_intertwine,← mul_assoc,show mixerᴴ * mixer = 1 from mixer_isGate,
    one_mul]

def mixI := (Complex.I : ℂ) • (hop false true - hop true false)
def exchangeI := ket c s + ket s c

theorem mixer_flux : act mixer mixI = exchangeI := by
  have hh : mixI = Complex.I • (ket c s - ket s c) := by
    rw [mixI,hop,hop,← show (ladder false false)ᴴ = ladder false true from ladder_adj _ _,
      ← show (ladder true false)ᴴ = ladder true true from ladder_adj _ _]
    simp [ladder_rung, Matrix.conjTranspose_add, ket_adj,add_mul,mul_add,ket_mul]
  have hm : mixI * mixer = mixer * exchangeI := by
    apply tile_ext
    intro i j
    rw [hh,Matrix.mul_apply,Matrix.mul_apply,sum_base,sum_base]
    cases i <;> cases j <;> simp [exchangeI,mixer_entry,ket_entry,uEntry] <;> ring_nf <;>
      norm_num [Complex.I_sq]
  rw [act,mul_assoc,hm,← mul_assoc,show mixerᴴ * mixer = 1 from mixer_isGate,one_mul]

end Mixer

section Fold

open Tile

variable {X Y : Type} [Fintype X] [Fintype Y]

def onSite (x : X) (A : Op Bool) : Op (X × Bool) := extendOp (rung x) A

theorem onSite_commute {x y : X} (h : x ≠ y) (A B : Op Bool) :
    Commute (onSite x A) (onSite y B) :=
  disjoint_commute _ _ A B fun _ _ he => h (congrArg Prod.fst he)

theorem onSite_ladder (x : X) (b c : Bool) :
    onSite x (ladder b c) = ladder (x,b) c := by
  simpa [onSite] using extend_word (rung x) [(b,c)]

theorem onSite_extend (f : X ↪ Y) (x : X) (A : Op Bool) :
    extendOp (both f) (onSite x A) = onSite (f x) A := by
  rw [onSite,extend_comp]
  rfl

theorem all_mixers (X : Type) [Fintype X] :
    ∃ U : Op (X × Bool), IsGate U ∧
    ∀ x A, act U (onSite x A) = onSite x (act mixer A) := by
  obtain ⟨U,hu,hv⟩ := pack_gates (fun x : X => onSite x mixer)
    (fun _ => isGate_extend _ mixer_isGate) Finset.univ
  refine ⟨U,hu,?_⟩
  intro x A
  rw [hv x _ ?_,ite_eq_left (Finset.mem_univ _)]
  · exact act_extend _ _ _
  intro y hy
  refine ⟨onSite_commute (Ne.symm hy) _ _,?_⟩
  rw [show act (onSite x mixer) (onSite x A) = onSite x (act mixer A) from act_extend _ _ _]
  exact onSite_commute (Ne.symm hy) _ _

def mixers (X : Type) [Fintype X] : Op (X × Bool) := (all_mixers X).choose

theorem mixers_unit (X : Type) [Fintype X] : IsGate (mixers X) := (all_mixers X).choose_spec.1

def foldOp (A : Op (X × Bool)) := act (mixers X) A
def unfoldOp (A : Op (X × Bool)) := act (mixers X)ᴴ A

@[simp] theorem unfold_fold (A : Op (X × Bool)) : unfoldOp (foldOp A) = A := by
  rw [unfoldOp,foldOp,← act_comp,(mixers_unit X).rev]
  simp [act]

@[simp] theorem fold_unfold (A : Op (X × Bool)) : foldOp (unfoldOp A) = A := by
  rw [foldOp,unfoldOp,← act_comp,show (mixers X)ᴴ * mixers X = 1 from mixers_unit X]
  simp [act]

theorem fold_site (x : X) (A : Op Bool) : foldOp (onSite x A) = onSite x (act mixer A) :=
  (all_mixers X).choose_spec.2 x A

theorem fold_mul (A B : Op (X × Bool)) : foldOp (A*B) = foldOp A * foldOp B :=
  (mixers_unit X).act_mul _ _

theorem fold_ladder (x : X) (b c : Bool) :
    foldOp (ladder (x,b) c) = onSite x (act mixer (ladder b c)) := by
  rw [← onSite_ladder,fold_site]

theorem fold_word (f : X ↪ Y) (w : Word (X × Bool)) :
    foldOp (wordOp (relabel (both f) w)) = extendOp (both f) (foldOp (wordOp w)) := by
  induction w with
  | nil => simp only [relabel_nil,wordOp_nil,foldOp,(mixers_unit _).one,extend_one]
  | cons z w ih =>
    rcases z with ⟨⟨x,b⟩,c⟩
    rw [relabel_cons,both_apply,wordOp_cons,wordOp_cons,fold_mul,fold_mul,ih,extend_mul,
      fold_ladder,fold_ladder,onSite_extend]

theorem fold_extend (f : X ↪ Y) (A : Op (X × Bool)) :
    foldOp (extendOp (both f) A) = extendOp (both f) (foldOp A) := by
  rw [matrix_expansion A]
  simp only [extend_sum,extend_smul,extend_word,foldOp,act_sum,act_smul]
  have hw := fold_word f
  unfold foldOp at hw
  simp only [hw]

theorem unfold_extend (f : X ↪ Y) (A : Op (X × Bool)) :
    unfoldOp (extendOp (both f) A) = extendOp (both f) (unfoldOp A) := by
  apply Function.LeftInverse.injective (f := foldOp) (g := unfoldOp) unfold_fold
  rw [fold_unfold,fold_extend,fold_unfold]

def pipeAt (x : X) (a : Tile) := onSite x (pipe a)

theorem fold_destroy (x : X) (b : Bool) :
    foldOp (ladder (x,b) false) = rt • (pipeAt x c + modeSign b • pipeAt x s) := by
  rw [fold_ladder,mixer_ladder,onSite,extend_smul,extend_add,extend_smul]
  rfl

theorem fold_flux (x : X) :
    foldOp (onSite x mixI) = onSite x exchangeI := by rw [fold_site,mixer_flux]

end Fold

section FoldKinetic

open Tile

variable {X : Type} [Fintype X]

theorem pipe_inner (A B C D : Op X) :
    (∑ b : Bool, (rt • (A + modeSign b • B))ᴴ * (rt • (C + modeSign b • D))) =
    Aᴴ*C + Bᴴ*D := by
  rw [Fintype.sum_bool]
  simp only [modeSign,ite_true,Bool.false_eq_true,ite_false,Matrix.conjTranspose_smul,
    Matrix.conjTranspose_add, Complex.star_def,rt_conj,Complex.conj_I,map_neg,neg_neg,
    Matrix.smul_mul,Matrix.mul_smul,add_mul,mul_add]
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring_nf
  norm_num [rt_sq,Complex.I_sq]
  ring

def duplex (x y : X) := ∑ b : Bool, hop (x,b) (y,b)

def conduct (x y : X) := (pipeAt x c)ᴴ * pipeAt y c + (pipeAt x s)ᴴ * pipeAt y s

theorem fold_duplex (x y : X) : foldOp (duplex x y) = conduct x y := by
  have he (b) : foldOp (hop (x,b) (y,b)) =
      (rt • (pipeAt x c + modeSign b • pipeAt x s))ᴴ *
      (rt • (pipeAt y c + modeSign b • pipeAt y s)) := by
    rw [hop,fold_mul,← show (ladder (x,b) false)ᴴ = ladder (x,b) true from ladder_adj _ _,
      show foldOp (ladder (x,b) false)ᴴ = (foldOp (ladder (x,b) false))ᴴ from act_adj _ _,
      fold_destroy,fold_destroy]
  rw [duplex,show foldOp (∑ b, hop (x,b) (y,b)) = ∑ b, foldOp (hop (x,b) (y,b)) from
    act_sum _ _ _]
  simp only [he]
  exact pipe_inner _ _ _ _

def tileNum : Op Bool := ket c c + ket s s + (ket d d + ket d d)

theorem tile_num : (pipe c)ᴴ * pipe c + (pipe s)ᴴ * pipe s = tileNum := by
  simp [pipe,Matrix.conjTranspose_add,ket_adj,add_mul,mul_add,ket_mul,tileNum]
  abel

theorem conduct_diag (x : X) : conduct x x = onSite x tileNum := by
  rw [← tile_num]
  simp only [conduct,pipeAt,onSite,extend_add,extend_mul,extend_adj]

theorem conduct_adj (x y : X) : (conduct x y)ᴴ = conduct y x := by
  simp [conduct,Matrix.conjTranspose_mul]

def edgePipe (x y : X) (a : Tile) (b d : Bool) : Op (X × Bool) :=
  onSite x (if b then ket Tile.d a else ket a e) *
  onSite y (if d then ket a Tile.d else ket e a)

theorem pipe_expand (x y : X) (a : Tile) :
    (pipeAt x a)ᴴ * pipeAt y a = ∑ b, ∑ d, edgePipe x y a b d := by
  simp only [edgePipe,Fintype.sum_bool,pipeAt,pipe,onSite,extend_add,← extend_adj,
    Matrix.conjTranspose_add,ket_adj,ite_true,Bool.false_eq_true,ite_false,add_mul,mul_add]
  abel

end FoldKinetic

section FoldState

variable {X Y : Type} [Fintype X] [Fintype Y] {m : Table (X × Bool)}

def basisChange {Z : Type} [Fintype Z] (m : Table Z) (U : Op Z) : Table Z :=
  fun w => moment m (act U (wordOp w))

theorem changed_ensemble {Z : Type} [Fintype Z] {m : Table Z} {U : Op Z}
    (h : m ∈ ensembles Z) (hu : IsGate U) : basisChange m U ∈ ensembles Z := by
  have hr : Rep m := ensemble_family h
  refine (hr.post U).normal ?_
  change moment m (act U (wordOp [])) = 1
  rw [wordOp_nil,hu.one,← wordOp_nil,hr.word,ensemble_empty h]

theorem basisChange_moment {Z : Type} [Fintype Z] (m : Table Z) (U A : Op Z) :
    moment (basisChange m U) A = moment m (act U A) := by
  conv_rhs => rw [matrix_expansion A]
  simp only [act_sum,act_smul,moment_sum,moment_smul]
  rfl

def folded (m : Table (X × Bool)) := basisChange m (mixers X)ᴴ

def physical (m : Table (X × Bool)) := basisChange m (mixers X)

theorem folded_ensemble (h : m ∈ ensembles (X × Bool)) : folded m ∈ ensembles (X × Bool) :=
  changed_ensemble h (mixers_unit _).adj

theorem physical_ensemble (h : m ∈ ensembles (X × Bool)) : physical m ∈ ensembles (X × Bool) :=
  changed_ensemble h (mixers_unit _)

theorem folded_moment (m : Table (X × Bool)) (A : Op (X × Bool)) :
    moment (folded m) A = moment m (unfoldOp A) := basisChange_moment _ _ _

theorem physical_moment (m : Table (X × Bool)) (A : Op (X × Bool)) :
    moment (physical m) A = moment m (foldOp A) := basisChange_moment _ _ _

theorem physical_folded (h : Rep m) : physical (folded m) = m := by
  funext w
  change moment (folded m) (foldOp (wordOp w)) = _
  rw [folded_moment,unfold_fold,h.word]

theorem folded_physical (h : Rep m) : folded (physical m) = m := by
  funext w
  change moment (physical m) (unfoldOp (wordOp w)) = _
  rw [physical_moment,fold_unfold,h.word]

theorem folded_pull (h : Rep m) (f : Y ↪ X) : pull (both f) (folded m) = folded (pull (both f) m) := by
  funext w
  change moment m (unfoldOp (wordOp (relabel (both f) w))) = _
  rw [← extend_word,unfold_extend,h.embedded]
  rfl

def face (r : Table Layers) (f : X ↪ Cell) : Table (X × Bool) := folded (pull (both f) r)

theorem face_ensemble {r : Table Layers} (h : Valid r) (f : X ↪ Cell) :
    face r f ∈ ensembles (X × Bool) := folded_ensemble (h _ (both f))

omit [Fintype X] [Fintype Y] in
theorem both_trans {Z : Type} (f : X ↪ Y) (g : Y ↪ Z) :
    (both f).trans (both g) = both (f.trans g) := rfl

theorem face_pull {r : Table Layers} (h : Valid r) (f : X ↪ Cell) (g : Y ↪ X) :
    pull (both g) (face r f) = face r (g.trans f) := by
  rw [face,folded_pull (h.rep _),pull_comp,both_trans]
  rfl

def moveFrame (f : X ↪ Cell) (z : Cell) : X ↪ Cell := f.trans (Equiv.addLeft z).toEmbedding

theorem face_shift {r : Table Layers} (h : Stationary layers r) (f : X ↪ Cell) (z : Cell) :
    face r (moveFrame f z) = face r f := by
  unfold face
  apply congrArg folded
  funext w
  have he := h.2 z (relabel (both f) w)
  rw [Shifts.word,relabel_comp] at he
  exact he

end FoldState

end XY

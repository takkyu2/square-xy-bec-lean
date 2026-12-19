module

public import XY.Exchange

/-!
# Averaged exchanges and propagation of vanishing probabilities
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY

section Blend

variable {X Y : Type} {ε : ℝ}

def exchange (f : Bool ↪ X) (u : Move) : Equiv.Perm (Row X) :=
  interchange f (headPair u) (tailPair u)

def blend (ε : ℝ) (p : Row X → ℝ) (f : Bool ↪ X) (u : Move) : Row X → ℝ :=
  fun σ => (1-ε) * p σ + ε * p (exchange f u σ)

def Apart (f g : Bool ↪ X) := ∀ i j, f i ≠ g j

theorem Apart.symm {f g : Bool ↪ X} (h : Apart f g) : Apart g f :=
  fun i j => (h j i).symm

theorem exchange_twice (f : Bool ↪ X) (u : Move) : Function.Involutive (exchange f u) :=
  interchange_involutive _ _ _

theorem Apart.swap {f g : Bool ↪ X} (h : Apart f g) (u v : Move) (σ) :
    exchange f u (exchange g v σ) = exchange g v (exchange f u σ) :=
  localPerm_comm h _ _ _

theorem Apart.restrict {f g : Bool ↪ X} (h : Apart f g) (u : Move) (σ) :
    exchange f u σ ∘ g = σ ∘ g := localPerm_away h _ _

theorem Apart.blend {f g : Bool ↪ X} (h : Apart f g) (ε : ℝ) (p : Row X → ℝ) (u v : Move) :
    XY.blend ε (XY.blend ε p f u) g v = XY.blend ε (XY.blend ε p g v) f u := by
  funext σ
  simp only [XY.blend,h.swap u v]
  ring

theorem patch_trans (f : Bool ↪ X) (g : X ↪ Y) (σ : Row Y) (a : Row Bool) :
    patch (f.trans g) σ a ∘ g = patch f (σ ∘ g) a := by
  funext i
  by_cases hi : i ∈ Set.range f
  · obtain ⟨j,rfl⟩ := hi
    change patch (f.trans g) σ a ((f.trans g) j) = _
    rw [patch_in,patch_in]
  have he : g i ∉ Set.range (f.trans g) := by
    rintro ⟨j,hj⟩
    exact hi ⟨j,g.injective hj⟩
  rw [Function.comp_apply,patch_out _ _ he,patch_out _ _ hi]
  rfl

theorem exchange_trans (f : Bool ↪ X) (g : X ↪ Y) (σ : Row Y) (u : Move) :
    exchange (f.trans g) u σ ∘ g = exchange f u (σ ∘ g) :=
  patch_trans f g σ _

variable [Fintype X]

theorem sum_patch (f : Y ↪ X) [Fintype Y] {A : Type} [AddCommGroup A] (v : Tile → A)
    (σ : Row X) (a : Row Y) :
    (∑ i, v (patch f σ a i)) - (∑ i, v (σ i)) = (∑ j, v (a j)) - (∑ j, v (σ (f j))) := by
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  let s := Finset.univ.image f
  rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => by
    have he : i ∉ Set.range f := by simpa [s] using hi
    rw [patch_out _ _ he,sub_self])]
  unfold s
  rw [Finset.sum_image f.injective.injOn]
  simp only [patch_in]

theorem exchange_count (f : Bool ↪ X) (u : Move) (σ) :
    totalN (exchange f u σ) = totalN σ := by
  unfold exchange
  by_cases ha : σ ∘ f = headPair u
  · rw [interchange_of_eq _ _ _ ha]
    have he : totalN (tailPair u) = totalN (σ ∘ f) := by rw [ha,move_charge]
    exact sub_eq_zero.mp ((sum_patch f tileN σ _).trans (sub_eq_zero.mpr he))
  by_cases hb : σ ∘ f = tailPair u
  · rw [interchange_symm,interchange_of_eq _ _ _ hb]
    have he : totalN (headPair u) = totalN (σ ∘ f) := by rw [hb,move_charge]
    exact sub_eq_zero.mp ((sum_patch f tileN σ _).trans (sub_eq_zero.mpr he))
  rw [interchange_fixed _ _ _ ha hb]

variable {p : Row X → ℝ} {f g : Bool ↪ X}

theorem ProbLaw.blend (hp : ProbLaw p) (hε : ε ∈ Set.Icc (0:ℝ) 1) (f : Bool ↪ X) (u : Move) :
    ProbLaw (XY.blend ε p f u) := by
  constructor
  · intro σ
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hε.2) (hp.nonneg _)) (mul_nonneg hε.1 (hp.nonneg _))
  · simp only [XY.blend,Finset.sum_add_distrib,← Finset.mul_sum,Equiv.sum_comp (exchange f u),
      hp.mass]
    ring

theorem blend_valN (ε : ℝ) (p : Row X → ℝ) (f : Bool ↪ X) (u : Move) :
    valN (blend ε p f u) = valN p := by
  have he : (∑ σ, (totalN σ : ℝ) * p (exchange f u σ)) = valN p := by
    unfold valN
    exact Fintype.sum_equiv (exchange f u) _ _ fun σ => by rw [exchange_count]
  have hh (σ) : (totalN σ : ℝ) * blend ε p f u σ =
      (1-ε) * (totalN σ * p σ) + ε * (totalN σ * p (exchange f u σ)) := by unfold blend; ring
  unfold valN at *
  simp only [hh,Finset.sum_add_distrib,← Finset.mul_sum,he]
  ring

end Blend

section Concavity

open Real

variable {X : Type} [Fintype X] {p : Row X → ℝ} {f g : Bool ↪ X} {ε : ℝ}

theorem sqrt_mix {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : ε ∈ Set.Icc (0:ℝ) 1) :
    (1-ε)*(√a*√b) + ε*(√c*√d) ≤ √((1-ε)*a+ε*c) * √((1-ε)*b+ε*d) := by
  have h₁ := sub_nonneg.mpr h.2
  have h₂ := h.1
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  have hs := mul_nonneg (mul_nonneg h₁ h₂) (sq_nonneg (√a*√d-√b*√c))
  rw [sub_sq,mul_pow,mul_pow,sq_sqrt ha,sq_sqrt hb,sq_sqrt hc,sq_sqrt hd] at hs
  rw [add_sq,mul_pow,mul_pow,mul_pow,mul_pow,sq_sqrt ha,sq_sqrt hb,sq_sqrt hc,sq_sqrt hd]
  linarith only [hs]

theorem blend_affinity (hp : ProbLaw p) (h : ε ∈ Set.Icc (0:ℝ) 1) (f g : Bool ↪ X)
    (u : Move) (a b : Row Bool) :
    (1-ε)*affinity p g a b + ε*affinity (p ∘ exchange f u) g a b ≤
    affinity (blend ε p f u) g a b := by
  unfold affinity
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro σ _
  split
  · exact sqrt_mix (hp.nonneg _) (hp.nonneg _) (hp.nonneg _) (hp.nonneg _) h
  · simp

theorem Apart.affinity (hd : Apart f g) (p : Row X → ℝ) (u : Move) (a b : Row Bool) :
    XY.affinity (p ∘ exchange f u) g a b = XY.affinity p g a b := by
  unfold XY.affinity
  refine Fintype.sum_equiv (exchange f u) _ _ fun σ => ?_
  have hs : exchange f u (interchange g a b σ) = interchange g a b (exchange f u σ) :=
    localPerm_comm hd _ _ _
  simp only [Function.comp_apply,hs,hd.restrict u]

theorem Apart.mono (hd : Apart f g) (hp : ProbLaw p) (h : ε ∈ Set.Icc (0:ℝ) 1)
    (u v : Move) :
    jump (rootState p) g v ≤ jump (rootState (XY.blend ε p f u)) g v := by
  rw [jump_root,jump_root]
  have he := blend_affinity hp h f g u (headPair v) (tailPair v)
  rw [hd.affinity] at he
  linarith

theorem jump_root_le_one (hp : ProbLaw p) (g : Bool ↪ X) (v : Move) :
    jump (rootState p) g v ≤ 1 :=
  (Complex.re_le_norm _).trans (ensemble_bound
    (pull_ensemble (root_ensemble hp.nonneg hp.mass) (both g)) _)

theorem blend_loss (hp : ProbLaw p) (h : ε ∈ Set.Icc (0:ℝ) 1)
    (f g : Bool ↪ X) (u v : Move) :
    jump (rootState p) g v - ε ≤ jump (rootState (blend ε p f u)) g v := by
  have he := blend_affinity hp h f g u (headPair v) (tailPair v)
  have hl := mul_le_mul_of_nonneg_left (jump_root_le_one hp g v) h.1
  rw [jump_root] at hl
  rw [jump_root,jump_root]
  linarith only [hl,he,mul_nonneg h.1
    (affinity_nonneg (p ∘ exchange f u) g (headPair v) (tailPair v))]

end Concavity

section Packing

variable {X : Type} {L : ℕ} {a : Bool} {s : Finset (Site L)}

def contact (f g : Bool ↪ X) : ℝ := ∑ i, ∑ j, if f i = g j then 1 else 0

theorem contact_nonneg (f g : Bool ↪ X) : 0 ≤ contact f g :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split <;> norm_num

theorem contact_ge {f g : Bool ↪ X} (h : ¬Apart f g) : 1 ≤ contact f g := by
  unfold Apart at h
  push Not at h
  obtain ⟨i,j,he⟩ := h
  unfold contact
  refine le_trans ?_ (Finset.single_le_sum
    (fun _ _ => Finset.sum_nonneg fun _ _ => by split <;> norm_num) (Finset.mem_univ i))
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by split <;> norm_num) (Finset.mem_univ j))
  simp [he]

theorem edge_right (L : ℕ) (z : Site L) (a : Bool) (j : Bool) :
    edge L z a j = z + (if j then project L (step a) else 0) := by
  cases j
  · exact (add_zero _).symm
  · rfl

theorem contact_sum (f : Bool ↪ Site L) (a : Bool) :
    ∑ z, contact f (edge L z a) = 4 := by
  have he (i j : Bool) : (∑ z, @ite ℝ (f i = edge L z a j) (Classical.propDecidable _) 1 0) = 1 := by
    simp only [edge_right,← sub_eq_iff_eq_add]
    simp
  unfold contact
  simp only [Fintype.sum_bool,Finset.sum_add_distrib,he]
  norm_num

def Spaced (a : Bool) (s : Finset (Site L)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Apart (edge L x a) (edge L y a)

theorem packing (L : ℕ) (a : Bool) :
    ∃ s : Finset (Site L), Spaced a s ∧ volume L ≤ 4 * s.card := by
  let c := Finset.univ.filter (Spaced (L := L) a)
  have hc (s : Finset (Site L)) : s ∈ c ↔ Spaced a s := by simp [c]
  have hu : c.Nonempty := ⟨∅,(hc _).mpr (by simp [Spaced])⟩
  obtain ⟨s,hs,hm⟩ := Finset.exists_max_image c Finset.card hu
  have hd := (hc _).mp hs
  refine ⟨s,hd,?_⟩
  have cover (z : Site L) : ∃ x ∈ s, ¬ Apart (edge L x a) (edge L z a) := by
    by_contra! hh
    have hz : z ∉ s := fun he => hh z he false false rfl
    have he : Spaced a (insert z s) := by
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hx' <;>
        rcases Finset.mem_insert.mp hy with rfl | hy
      · exact (hxy rfl).elim
      · exact (hh y hy).symm
      · exact hh x hx'
      · exact hd x hx' y hy hxy
    have hk := hm _ ((hc _).mpr he)
    rw [Finset.card_insert_of_notMem hz] at hk
    omega
  have he (z : Site L) : 1 ≤ ∑ x ∈ s, contact (edge L x a) (edge L z a) := by
    obtain ⟨x,hx,hz⟩ := cover z
    exact (contact_ge hz).trans (Finset.single_le_sum (f := fun y => contact (edge L y a) (edge L z a))
      (fun _ _ => contact_nonneg _ _) hx)
  have hx := Finset.sum_le_sum (s := Finset.univ) (fun z _ => he z)
  rw [Finset.sum_comm (s := Finset.univ) (t := s)] at hx
  simpa [volume,contact_sum,mul_comm] using hx

variable [Fintype X] {p : Row X → ℝ} {ε : ℝ}

theorem contact_loss (hp : ProbLaw p) (h : ε ∈ Set.Icc (0:ℝ) 1)
    (f g : Bool ↪ X) (u v : Move) :
    jump (rootState p) g v - ε * contact f g ≤ jump (rootState (blend ε p f u)) g v := by
  by_cases hd : Apart f g
  · exact (sub_le_self _ (mul_nonneg h.1 (contact_nonneg _ _))).trans (hd.mono hp h u v)
  · exact (sub_le_sub_left (le_mul_of_one_le_right h.1 (contact_ge hd)) _).trans
      (blend_loss hp h f g u v)

end Packing

section Batch

variable {L : ℕ} {p : Law L} {a : Bool} {s : Finset (Site L)} {ε : ℝ}

def profit (ε : ℝ) {X : Type} [Fintype X] (p : Row X → ℝ) (f : Bool ↪ X) (u : Move) :=
  jump (rootState (blend ε p f u)) f u - jump (rootState p) f u

theorem batch (hp : ProbLaw p) (hε : ε ∈ Set.Icc (0:ℝ) 1) (hs : Spaced a s) (u : Move) :
    ∃ q : Law L, ProbLaw q ∧ valN q = valN p ∧
    (∀ (f : Bool ↪ Site L) v, jump (rootState p) f v -
      ε * (∑ x ∈ s, contact (edge L x a) f) ≤ jump (rootState q) f v) ∧
    (∀ x ∈ s, jump (rootState (blend ε p (edge L x a) u)) (edge L x a) u ≤
      jump (rootState q) (edge L x a) u) ∧
    (∀ f, (∀ x ∈ s, Apart (edge L x a) f) →
      jump (rootState (blend ε p f u)) f u ≤ jump (rootState (blend ε q f u)) f u) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨p,hp,rfl,by simp,by simp,by simp⟩
  | @insert z s hz ih =>
    have hd (x) (hx : x ∈ s) : Apart (edge L z a) (edge L x a) :=
      hs _ (Finset.mem_insert_self z s) _ (Finset.mem_insert_of_mem hx) (by rintro rfl; contradiction)
    have hs' : Spaced a s := fun x hx y hy => hs x (Finset.mem_insert_of_mem hx) y
      (Finset.mem_insert_of_mem hy)
    obtain ⟨q,hq,hn,hl,hg,hk⟩ := ih hs'
    refine ⟨blend ε q (edge L z a) u,hq.blend hε _ _,(blend_valN ..).trans hn,?_,?_,?_⟩
    · intro f v
      rw [Finset.sum_insert hz,mul_add,add_comm (ε * contact _ _),← sub_sub]
      exact (sub_le_sub (hl f v) le_rfl).trans (contact_loss hq hε _ _ _ _)
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hk _ fun i hi => (hd i hi).symm
      · exact (hg x hx).trans ((hd x hx).mono hq hε u u)
    · intro f hf
      have hz' := hf z (Finset.mem_insert_self _ _)
      rw [hz'.blend]
      exact (hk f fun i hi => hf i (Finset.mem_insert_of_mem hi)).trans
        (hz'.mono (hq.blend hε _ _) hε u u)

variable {m : BoxTable L}

theorem Toric.blend_translate (hi : Toric m) (hm : Rep m) (ε : ℝ)
    (z x : Site L) (a : Bool) (u : Move) :
    translateBox z (rootState (blend ε (XY.law m) (edge L (z+x) a) u)) =
    rootState (blend ε (XY.law m) (edge L x a) u) := by
  apply root_perm_eq
  intro σ
  have he := exchange_trans (edge L x a) (Equiv.addLeft z).toEmbedding σ u
  rw [edge_translate,Equiv.coe_toEmbedding] at he
  simp only [blend,← he,hi.law hm z]

theorem Toric.profit_eq (hi : Toric m) (hm : Rep m) (ε : ℝ)
    (x y : Site L) (a : Bool) (u : Move) :
    profit ε (XY.law m) (edge L x a) u = profit ε (XY.law m) (edge L y a) u := by
  let z := x-y
  have hz : z+y = x := sub_add_cancel _ _
  have he := jump_translate (rootState (blend ε (XY.law m) (edge L (z+y) a) u)) z y a u
  rw [hi.blend_translate hm,hz] at he
  unfold profit
  rw [he,(hi.root hm).jump x,(hi.root hm).jump y]

end Batch

section Tax

variable {L : ℕ} {t μ ε : ℝ} {r : Table Layers} {m : BoxTable L}

def taxes (ε : ℝ) (a : Bool) (s : Finset (Site L)) (z : Site L) (b : Bool) (_ : Move) :=
  ε * ∑ x ∈ s, contact (edge L x a) (edge L z b)

def gains (c : ℝ) (a : Bool) (s : Finset (Site L)) (u : Move) (z : Site L) (b : Bool) (v : Move) :=
  if z ∈ s ∧ b = a ∧ v = u then c else 0

theorem taxes_sum (ε : ℝ) (a : Bool) (s : Finset (Site L)) :
    ∑ z, ∑ b, ∑ v, taxes ε a s z b v = 64 * s.card * ε := by
  have he (b : Bool) : (∑ z, ∑ x ∈ s, contact (edge L x a) (edge L z b)) = s.card * (4:ℝ) := by
    rw [Finset.sum_comm]
    simp [contact_sum]
  simp only [taxes,Finset.sum_const,Finset.card_univ,Fintype.sum_bool,nsmul_eq_mul,
    Finset.sum_add_distrib,← Finset.mul_sum,he]
  norm_num [Move]
  ring

theorem gains_sum (c : ℝ) (a : Bool) (s : Finset (Site L)) (u : Move) :
    ∑ z, ∑ b, ∑ v, gains c a s u z b v = s.card * c := by
  have he (z : Site L) : ∑ b, ∑ v, gains c a s u z b v = if z ∈ s then c else 0 := by
    by_cases hz : z ∈ s
    · simp [gains,hz,ite_and]
    · simp [gains,hz]
  simp only [he]
  rw [← Finset.sum_filter]
  simp

theorem total_gain (hε : ε ∈ Set.Icc (0:ℝ) 1) (hi : Toric m)
    (hm : m ∈ ensembles (Site L × Bool)) {s : Finset (Site L)}
    {a : Bool} (hs : Spaced a s) (u : Move) (y : Site L) :
    ∃ q : Law L, ProbLaw q ∧ valN q = valN (law m) ∧
      s.card * profit ε (law m) (edge L y a) u - 64 * s.card * ε ≤
        score (rootState q) - score (rootState (law m)) := by
  obtain ⟨q,hq,hn,hb,hg,_⟩ := batch (prob_law hm) hε hs u
  refine ⟨q,hq,hn,?_⟩
  set c := profit ε (law m) (edge L y a) u
  have he (z b v) : gains c a s u z b v - taxes ε a s z b v ≤
      jump (rootState q) (edge L z b) v - jump (rootState (law m)) (edge L z b) v := by
    unfold gains
    split
    · rename_i h
      obtain ⟨hz,rfl,rfl⟩ := h
      have hn : 0 ≤ taxes ε b s z b v :=
        mul_nonneg hε.1 (Finset.sum_nonneg fun _ _ => contact_nonneg _ _)
      unfold c
      rw [hi.profit_eq (ensemble_family hm) ε y z,profit]
      exact (sub_le_self _ hn).trans (sub_le_sub (hg z hz) le_rfl)
    · unfold taxes
      linarith only [hb (edge L z b) v]
  rw [← gains_sum c a s u,← taxes_sum ε a s,score,score]
  simp only [← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun b _ =>
    Finset.sum_le_sum fun v _ => he z b v

theorem profit_bound (ht : 0 < t) (h : Joint t μ r) (hε : ε ∈ Set.Icc (0:ℝ) 1)
    (y : Site L) (a : Bool) (u : Move) :
    profit ε (law (torus r L)) (edge L y a) u ≤ 64 * ε + 4 * slack t μ L := by
  obtain ⟨s,hs,hv⟩ := packing L a
  have hm := torus_mem h.1.1 L
  obtain ⟨q,hq,hn,hl⟩ := total_gain hε (torus_toric r L) hm hs u y
  have hpos : 0 < (s.card : ℝ) := by linarith [volume_pos L]
  have hsl : 0 ≤ slack t μ L := (sub_nonneg.mpr
    (jump_dominate (ensemble_family hm) (edge L y a) u)).trans (jump_gap ht h y a u)
  rw [← mul_le_mul_iff_right₀ hpos]
  linarith only [hl.trans (score_gain ht h hq hn),mul_le_mul_of_nonneg_right hv hsl]

end Tax

section Weight

open Real

variable {X Y : Type} [Fintype X] {p : Row X → ℝ} {m : Table (X × Bool)}

def affinityAt (p : Row X → ℝ) (σ τ : Row X) := √(p σ) * √(p τ)

def travel (p : Row X → ℝ) (T : Equiv.Perm (Row X)) (σ : Row X) :=
  affinityAt p σ (T σ)

def pick (f : Y ↪ X) (a : Row Y) (v : Row X → ℝ) :=
  ∑ σ, if σ ∘ f = a then v σ else 0

theorem pick_sub (f : Y ↪ X) (a : Row Y) (v w : Row X → ℝ) :
    pick f a (fun σ => v σ - w σ) = pick f a v - pick f a w := by
  rw [pick,pick,pick,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun σ _ => by split <;> simp

theorem pick_interchange (f : Y ↪ X) (a b : Row Y) (v : Row X → ℝ) :
    pick f b v = pick f a (fun σ => v (interchange f a b σ)) := by
  unfold pick
  symm
  refine Fintype.sum_equiv (interchange f a b) _ _ fun σ => ?_
  have he : interchange f a b σ ∘ f = b ↔ σ ∘ f = a := by
    rw [interchange,localPerm_comp]
    rw [← Equiv.eq_symm_apply]
    simp
  simp only [he]

theorem pick_twice (f : Y ↪ X) {a b : Row Y} (hab : a ≠ b) (v : Row X → ℝ)
    (hs : ∀ σ, v (interchange f a b σ) = v σ)
    (hz : ∀ σ, σ ∘ f ≠ a → σ ∘ f ≠ b → v σ = 0) :
    ∑ σ, v σ = 2 * pick f a v := by
  rw [two_mul]
  have he : pick f b v = pick f a v := by rw [pick_interchange f a b v]; simp only [hs]
  conv => rhs; rhs; rw [← he]
  rw [pick,pick,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases ha : σ ∘ f = a
  · simp [ha,hab]
  by_cases hb : σ ∘ f = b
  · simp [hb,hab.symm]
  simp [ha,hb,hz σ ha hb]

theorem pick_panel (h : Rep m) (f : Y ↪ X) [Fintype Y] (a b : Row Y) :
    pick f a (fun σ => (panel m σ (interchange f a b σ)).re) =
      (panel (pull (both f) m) a b).re := by
  rw [panel_pull_swap h,Complex.re_sum,pick]
  exact Finset.sum_congr rfl fun _ _ => by split <;> simp

theorem pick_travel [Fintype Y] (p : Row X → ℝ) (f : Y ↪ X) (a b : Row Y) :
    pick f a (travel p (interchange f a b)) = affinity p f a b := by
  unfold pick affinity
  apply Finset.sum_congr rfl
  intro σ _
  by_cases ha : σ ∘ f = a
  · simp only [ha,ite_true]; rfl
  · simp only [ha,ite_false]

omit [Fintype X] in
theorem travel_nonneg (p : Row X → ℝ) (T : Equiv.Perm (Row X)) (σ) :
    0 ≤ travel p T σ := mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)

omit [Fintype X] in
theorem travel_symm (p : Row X → ℝ) {T : Equiv.Perm (Row X)} (h : Function.Involutive T) (σ) :
    travel p T (T σ) = travel p T σ := by simp [travel,affinityAt,h σ,mul_comm]

theorem affinityAt_le (hp : ProbLaw p) (σ τ) :
    affinityAt p σ τ ≤ (p σ + p τ)/2 := by
  unfold affinityAt
  nlinarith only [sq_nonneg (√(p σ)-√(p τ)),sq_sqrt (hp.nonneg σ),sq_sqrt (hp.nonneg τ)]

theorem travel_sum_le (hp : ProbLaw p) (T : Equiv.Perm (Row X)) : ∑ σ, travel p T σ ≤ 1 := by
  refine (Finset.sum_le_sum (s := Finset.univ) (fun σ _ => affinityAt_le hp σ (T σ))).trans ?_
  rw [← Finset.sum_div,Finset.sum_add_distrib,Equiv.sum_comp T,hp.mass]
  norm_num

theorem travel_change (p : Row X → ℝ) (ε : ℝ) (f : Bool ↪ X) (u : Move) :
    ∑ σ, (travel (blend ε p f u) (exchange f u) σ - travel p (exchange f u) σ) =
      2 * profit ε p f u := by
  rw [pick_twice f (move_diff u) _ (fun σ => by
    simp only [exchange,travel_symm _ (interchange_involutive f (headPair u) (tailPair u))]) (fun σ ha hb => by
      have he : exchange f u σ = σ := interchange_fixed _ _ _ ha hb
      have hp : blend ε p f u σ = p σ := by unfold blend; rw [he]; ring
      simp only [travel,he,affinityAt,hp,sub_self]),pick_sub]
  simp only [exchange,pick_travel,profit,jump_root]

theorem travel_defect (hm : Rep m) (f : Bool ↪ X) (u : Move) :
    ∑ σ, (travel (law m) (exchange f u) σ - (panel m σ (exchange f u σ)).re) =
      2 * (jump (rootState (law m)) f u - jump m f u) := by
  rw [pick_twice f (move_diff u) _ (fun σ => by
    change travel _ (exchange f u) (exchange f u σ) - (panel m (exchange f u σ)
      (exchange f u (exchange f u σ))).re = _
    rw [travel_symm _ (exchange_twice f u),exchange_twice f u σ,← panel_conj hm]
    rfl) (fun σ ha hb => by
      have he : exchange f u σ = σ := interchange_fixed _ _ _ ha hb
      simp only [travel,he,affinityAt,mul_self_sqrt (law_nonneg hm _)]
      exact sub_self _),pick_sub]
  rw [jump_root]
  simp only [exchange,pick_travel,pick_panel hm,jump]

end Weight

section Comparison

open Real

variable {X : Type} [Fintype X] {p : Row X → ℝ} {ε δ : ℝ} {L : ℕ} {t μ : ℝ} {r : Table Layers}

def mean (p k : Row X → ℝ) := ∑ σ, p σ * k σ

def Test (k : Row X → ℝ) := ∀ σ, k σ ∈ Set.Icc (0:ℝ) 2

theorem mean_nonneg {k : Row X → ℝ} (hp : ∀ σ, 0 ≤ p σ) (hk : Test k) : 0 ≤ mean p k :=
  Finset.sum_nonneg fun σ _ => mul_nonneg (hp σ) (hk σ).1

theorem surplus (hp : ProbLaw p) (hε : ε ∈ Set.Icc (0:ℝ) 1) (f : Bool ↪ X) (u : Move) (σ) :
    (1-ε) * travel p (exchange f u) σ ≤ travel (blend ε p f u) (exchange f u) σ := by
  refine le_trans (le_add_of_nonneg_right (mul_nonneg hε.1
    (travel_nonneg (p ∘ exchange f u) (exchange f u) σ))) ?_
  exact sqrt_mix (hp.nonneg _) (hp.nonneg _) (hp.nonneg _) (hp.nonneg _) hε

theorem cross_lower (hp : ProbLaw p) (hδ : δ ∈ Set.Icc (0:ℝ) (1/2))
    (f : Bool ↪ X) (u : Move) (σ) :
    δ / 2 * p σ ≤ travel (blend (δ^2) p f u) (exchange f u) σ := by
  have h := hp.nonneg σ
  have hg := hp.nonneg (exchange f u σ)
  have he : δ^2 ∈ Set.Icc (0:ℝ) 1 := ⟨sq_nonneg _,by nlinarith [hδ.1,hδ.2]⟩
  have hq := hp.blend he f u
  unfold travel affinityAt
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,sq_sqrt (hq.nonneg _),sq_sqrt (hq.nonneg _)]
  have h₁ : (1/4:ℝ)*p σ ≤ blend (δ^2) p f u σ := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ h) (le_add_of_nonneg_right
      (mul_nonneg (sq_nonneg δ) hg))
    nlinarith [hδ.1,hδ.2]
  have h₂ : δ^2 * p σ ≤ blend (δ^2) p f u (exchange f u σ) := by
    rw [blend,exchange_twice f u σ]
    exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr he.2) hg)
  convert mul_le_mul h₁ h₂ (by positivity) (hq.nonneg _) using 1
  ring

theorem compare_mean (hp : ProbLaw p) (hδ : δ ∈ Set.Icc (0:ℝ) (1/2))
    (f : Bool ↪ X) (u : Move) {k} (hk : Test k) :
    δ / 2 * mean p k ≤ mean (travel p (exchange f u)) k +
      2 * (2 * profit (δ^2) p f u + δ^2) := by
  have he : δ^2 ∈ Set.Icc (0:ℝ) 1 := ⟨sq_nonneg _,by nlinarith [hδ.1,hδ.2]⟩
  let w := travel p (exchange f u)
  let v := travel (blend (δ^2) p f u) (exchange f u)
  have hs (σ) : δ / 2 * (p σ*k σ) ≤ w σ*k σ + 2*((v σ-w σ) + δ^2*w σ) := by
    have hb : (1-δ^2)* w σ ≤ v σ := surplus hp he f u σ
    have hl : δ / 2 * p σ ≤ v σ := cross_lower hp hδ f u σ
    have ht : 0 ≤ w σ := travel_nonneg _ _ _
    linarith only [mul_le_mul_of_nonneg_right hl (hk σ).1,
      mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr (hk σ).2),
      mul_nonneg (mul_nonneg (sq_nonneg δ) ht) (hk σ).1]
  have hh := Finset.sum_le_sum (s := Finset.univ) fun σ _ => hs σ
  simp only [← Finset.mul_sum,Finset.sum_add_distrib] at hh
  refine hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)))
  · exact le_of_eq (travel_change p (δ^2) f u)
  · exact mul_le_of_le_one_right (sq_nonneg _) (travel_sum_le hp _)

theorem torus_comparison (ht : 0 < t) (h : Joint t μ r) (hδ : δ ∈ Set.Icc (0:ℝ) (1/2))
    (y : Site L) (a : Bool) (u : Move) {k} (hk : Test k) :
    δ / 2 * mean (law (torus r L)) k ≤
      mean (travel (law (torus r L)) (exchange (edge L y a) u)) k +
        258 * δ^2 + 16 * slack t μ L := by
  have he : δ^2 ∈ Set.Icc (0:ℝ) 1 := ⟨sq_nonneg _,by nlinarith [hδ.1,hδ.2]⟩
  linarith only [compare_mean (prob_law (torus_mem h.1.1 L)) hδ (edge L y a) u hk,
    profit_bound ht h he y a u]

end Comparison

section Angle

open Real

variable {X : Type} [Fintype X] {m : Table (X × Bool)}

def cosine (m : Table (X × Bool)) (σ τ : Row X) :=
  (panel m σ τ).re / affinityAt (law m) σ τ

def deviation (m : Table (X × Bool)) (σ τ : Row X) := 1 - cosine m σ τ

theorem cosine_bound (h : Rep m) (σ τ) : |cosine m σ τ| ≤ 1 := by
  have he : |(panel m σ τ).re| ≤ affinityAt (law m) σ τ :=
    (Complex.abs_re_le_norm _).trans (panel_bound h _ _)
  rw [cosine,abs_div]
  exact div_le_one_of_le₀ (he.trans (le_abs_self _)) (abs_nonneg _)

theorem deviation_test (h : Rep m) (T : Equiv.Perm (Row X)) :
    Test (fun σ => deviation m σ (T σ)) := by
  intro σ
  have hb := abs_le.mp (cosine_bound h σ (T σ))
  exact ⟨sub_nonneg.mpr hb.2,by unfold deviation; linarith [hb.1]⟩

theorem deviation_product (h : Rep m) (σ τ) :
    affinityAt (law m) σ τ * deviation m σ τ =
      affinityAt (law m) σ τ - (panel m σ τ).re := by
  rw [deviation,cosine,mul_sub,mul_one]
  by_cases he : affinityAt (law m) σ τ = 0
  · have hz := norm_le_zero_iff.mp ((panel_bound h σ τ).trans_eq he)
    simp [hz]
  rw [mul_div_cancel₀ _ he]

def projDot (a b : ℂ) (s t : ℝ) := a.re / s * (b.re / t) + a.im / s * (b.im / t)

theorem projDot_eq (a b : ℂ) (s t : ℝ) : projDot a b s t = (conj a * b).re / (s*t) := by
  simp only [projDot,Complex.mul_re,Complex.conj_re,Complex.conj_im,div_eq_mul_inv,mul_inv_rev]
  ring

theorem projDot_bound (a b c : ℂ) (s t u : ℝ) :
    4 * projDot a b s t + 4 * projDot b c t u - 2 * projDot a c s u ≤
      projDot a a s s + 4 * projDot b b t t + projDot c c u u := by
  unfold projDot
  nlinarith only [sq_nonneg (a.re/s - 2*(b.re/t) + c.re/u),
    sq_nonneg (a.im/s - 2*(b.im/t) + c.im/u)]

theorem cosine_formula {ι : Type} [Fintype ι] (ψ : ι → Wave (X × Bool)) (σ τ) :
    cosine (family ψ) σ τ = ∑ i, projDot (ψ i (bits X σ)) (ψ i (bits X τ))
      (√(law (family ψ) σ)) (√(law (family ψ) τ)) := by
  rw [cosine,panel_family,Complex.re_sum,Finset.sum_div]
  simp only [projDot_eq,affinityAt]

theorem deviation_triangle (h : Rep m) (σ τ υ : Row X) :
    deviation m σ υ ≤ 2 * (deviation m σ τ + deviation m τ υ) := by
  have he : 4*cosine m σ τ + 4*cosine m τ υ - 2*cosine m σ υ ≤
      cosine m σ σ + 4*cosine m τ τ + cosine m υ υ := by
    obtain ⟨ψ,rfl⟩ := h
    simp only [cosine_formula,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun _ _ => projDot_bound _ _ _ _ _ _
  unfold deviation
  linarith only [he,(abs_le.mp (cosine_bound h σ σ)).2,
    (abs_le.mp (cosine_bound h τ τ)).2,(abs_le.mp (cosine_bound h υ υ)).2]

theorem deviation_weighted (h : Rep m) (f : Bool ↪ X) (u : Move) :
    mean (travel (law m) (exchange f u)) (fun σ => deviation m σ (exchange f u σ)) =
    2 * (jump (rootState (law m)) f u - jump m f u) := by
  rw [← travel_defect h]
  exact Finset.sum_congr rfl fun _ _ => deviation_product h _ _

end Angle

section Walk

open Real

abbrev PermSeq := ∀ L : ℕ, Equiv.Perm (Row (Site L))
abbrev LawSeq := ∀ L : ℕ, Law L

def boxLaw (r : Table Layers) : LawSeq := fun L => law (torus r L)

def Vanish (p k : LawSeq) :=
  Tendsto (fun L => mean (p L) (k L)) atTop (𝓝 0)

def Walk (r : Table Layers) (T : PermSeq) : Prop :=
  (∀ k : LawSeq, (∀ L, Test (k L)) → Vanish (boxLaw r) k →
    Vanish (boxLaw r) (fun L => k L ∘ T L)) ∧
  Vanish (boxLaw r) (fun L σ => deviation (torus r L) σ (T L σ))

def swaps (y : ∀ L, Site L) (a : Bool) (u : Move) : PermSeq :=
  fun L => exchange (edge L (y L) a) u

variable {X : Type} [Fintype X] {p k : Row X → ℝ} {r : Table Layers} {t μ : ℝ}
  {P K : LawSeq} {T U : PermSeq}

theorem box_prob (h : Valid r) (L) : ProbLaw (boxLaw r L) := prob_law (torus_mem h L)

theorem mean_cs (hp : ProbLaw p) (hk : Test k) (Q : Equiv.Perm (Row X)) :
    mean (travel p Q) k ≤ √(mean p k) * √2 := by
  let f (σ) := p σ * k σ
  let g (σ) := p (Q σ) * k σ
  have hf (σ) : 0 ≤ f σ := mul_nonneg (hp.nonneg _) (hk _).1
  have hg (σ) : 0 ≤ g σ := mul_nonneg (hp.nonneg _) (hk _).1
  have hs : ∑ σ, g σ ≤ 2 := by
    refine (Finset.sum_le_sum (s := Finset.univ) fun σ _ =>
      mul_le_mul_of_nonneg_left (hk σ).2 (hp.nonneg (Q σ))).trans ?_
    rw [← Finset.sum_mul,Equiv.sum_comp Q,hp.mass,one_mul]
  refine le_trans ?_ ((sum_sqrt_mul_sqrt_le Finset.univ hf hg).trans
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hs) (sqrt_nonneg _)))
  refine le_of_eq (Finset.sum_congr rfl fun σ _ => ?_)
  unfold f g travel affinityAt
  rw [sqrt_mul (hp.nonneg _),sqrt_mul (hp.nonneg _),mul_mul_mul_comm,mul_self_sqrt (hk σ).1]

theorem Vanish.travel (hv : Vanish P K) (hp : ∀ L, ProbLaw (P L)) (hk : ∀ L, Test (K L))
    (T : PermSeq) : Vanish (fun L => XY.travel (P L) (T L)) K := by
  refine squeeze_zero (fun L => mean_nonneg (travel_nonneg _ _) (hk L))
    (fun L => mean_cs (hp L) (hk L) (T L)) ?_
  simpa using (show Tendsto _ _ _ from (Tendsto.sqrt hv).mul_const (√2))

theorem compare_vanish {x y : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : Tendsto y atTop (𝓝 0))
    (h : ∀ i δ, δ ∈ Set.Icc (0:ℝ) (1/2) → δ / 2 * x i ≤ y i + 258 * δ^2) :
    Tendsto x atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let δ := min (1/2) (ε/1032)
  have hd : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ : δ ∈ Set.Icc (0:ℝ) (1/2) := ⟨hd.le,min_le_left _ _⟩
  have hu : δ ≤ ε/1032 := min_le_right _ _
  filter_upwards [hy.eventually (gt_mem_nhds (show 0 < δ*ε/4 by positivity))] with i hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (hx i),← mul_lt_mul_iff_right₀ hd]
  linarith only [h i δ hδ,show y i < δ*ε/4 from hi,mul_le_mul_of_nonneg_left hu hd.le]

theorem transfer_vanish (ht : 0 < t) (h : Joint t μ r) (y : ∀ L, Site L) (a : Bool) (u : Move)
    (hk : ∀ L, Test (K L))
    (hv : Vanish (fun L => travel (boxLaw r L) (swaps y a u L)) K) : Vanish (boxLaw r) K := by
  let v (L : ℕ) := mean (travel (boxLaw r L) (swaps y a u L)) (K L)
  have he : Tendsto (fun L => v L + 16 * slack t μ L) atTop (𝓝 0) := by
    simpa using (show Tendsto v atTop (𝓝 0) from hv).add ((slack_zero t μ).const_mul 16)
  refine compare_vanish (fun L => mean_nonneg (box_prob h.1.1 L).nonneg (hk L)) he ?_
  intro L δ hδ
  rw [add_right_comm]
  exact torus_comparison ht h hδ (y L) a u (hk L)

theorem travel_pull (p k : Row X → ℝ) (Q : Equiv.Perm (Row X)) (hq : Function.Involutive Q) :
    mean (travel p Q) k = mean (travel p Q) (k ∘ Q) := by
  unfold mean
  symm
  refine Fintype.sum_equiv Q _ _ fun σ => ?_
  rw [travel_symm _ hq]
  rfl

theorem walk_swaps (ht : 0 < t) (h : Joint t μ r) (y : ∀ L, Site L) (a : Bool) (u : Move) :
    Walk r (swaps y a u) := by
  have hm (L) : Rep (torus r L) := ensemble_family (torus_mem h.1.1 L)
  constructor
  · intro k hk hv
    apply transfer_vanish (K := fun L => k L ∘ swaps y a u L) ht h y a u (fun L σ => hk L _)
    have he := hv.travel (box_prob h.1.1) hk (swaps y a u)
    unfold Vanish at he ⊢
    apply he.congr' (Eventually.of_forall ?_)
    intro L
    exact travel_pull _ _ _ (exchange_twice _ _)
  · have hd (L) := deviation_test (hm L) (swaps y a u L)
    apply transfer_vanish ht h y a u hd
    refine squeeze_zero (fun L => mean_nonneg (travel_nonneg _ _) (hd L))
      (g := fun L => 2 * slack t μ L) ?_ ?_
    · intro L
      change mean (travel (law (torus r L)) (exchange (edge L (y L) a) u))
        (fun σ => deviation (torus r L) σ (exchange (edge L (y L) a) u σ)) ≤ 2 * slack t μ L
      rw [deviation_weighted (hm L)]
      exact mul_le_mul_of_nonneg_left (jump_gap ht h _ _ _) (by norm_num)
    · simpa using (slack_zero t μ).const_mul 2

theorem walk_id (h : Valid r) : Walk r (fun _ => Equiv.refl _) := by
  refine ⟨fun _ _ hv => hv,?_⟩
  have he (L) : mean (boxLaw r L) (fun σ => deviation (torus r L) σ σ) = 0 := by
    apply Finset.sum_eq_zero
    intro σ _
    have hm : Rep (torus r L) := ensemble_family (torus_mem h L)
    have hh := deviation_product hm σ σ
    rw [affinityAt,mul_self_sqrt (law_nonneg hm σ)] at hh
    exact hh.trans (sub_self _)
  exact (tendsto_const_nhds (x := (0:ℝ))).congr' (Eventually.of_forall fun L => (he L).symm)

theorem Walk.trans (h : Valid r) (ht : Walk r T) (hu : Walk r U) :
    Walk r (fun L => (T L).trans (U L)) := by
  refine ⟨fun k hk hv => ht.1 (fun L => k L ∘ U L) (fun L σ => hk L (U L σ)) (hu.1 k hk hv),?_⟩
  have hm (L) : Rep (torus r L) := ensemble_family (torus_mem h L)
  have hv := ht.1 (fun L σ => deviation (torus r L) σ (U L σ)) (fun L => deviation_test (hm L) (U L)) hu.2
  have ht' := ht.2
  unfold Vanish at ht' hv ⊢
  have hz := Tendsto.const_mul (2:ℝ) (Tendsto.add ht' hv)
  rw [add_zero,mul_zero] at hz
  refine squeeze_zero (fun L => mean_nonneg (box_prob h L).nonneg (deviation_test (hm L) ((T L).trans (U L)))) ?_ hz
  intro L
  unfold mean
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ => ?_
  rw [← mul_add,mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (deviation_triangle (hm L) _ _ _) ((box_prob h L).nonneg σ)

end Walk

end XY

module

public import XY.TrialState
public import XY.Moments

/-!
# Energy and polynomial lower bounds for the trial pressure
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY

section Chess

abbrev Edge (L : ℕ) := Site L × Bool

variable {L : ℕ} (ho : 2 ∣ L+3)

def shade (x : Site L) : ZMod 2 := ZMod.castHom ho (ZMod 2) (x.1 + x.2)

def tip (i : Edge L) : Site L := i.1 + project L (step i.2)

theorem shade_tip (i : Edge L) : shade ho (tip i) = shade ho i.1 + 1 := by
  obtain ⟨x,a⟩ := i
  cases a <;> simp only [shade,tip,step,project,Bool.false_eq_true,ite_true,ite_false,
    Prod.fst_add,Prod.snd_add,Int.cast_zero,Int.cast_one,add_zero,map_add,map_one] <;> abel

def lead (i : Edge L) := if shade ho i.1 = 0 then i.1 else tip i
def tailEnd (i : Edge L) := if shade ho i.1 = 0 then tip i else i.1

theorem lead_even (i : Edge L) : shade ho (lead ho i) = 0 := by
  unfold lead
  split
  · assumption
  rename_i h
  rw [shade_tip]
  exact (show ∀ z : ZMod 2, z ≠ 0 → z+1=0 by decide) _ h

theorem tail_odd (i : Edge L) : shade ho (tailEnd ho i) ≠ 0 := by
  unfold tailEnd
  split
  · rename_i h
    rw [shade_tip,h,zero_add]
    exact one_ne_zero
  assumption

theorem edge_unique {i j : Edge L} (hx : i.1 = j.1) (hy : tip i = tip j) : i = j := by
  rw [tip,tip,hx] at hy
  exact Prod.ext hx ((axis_inj L _ _).mp (add_left_cancel hy))

theorem edge_reverse {i j : Edge L} (hx : i.1 = tip j) (hy : tip i = j.1) : False := by
  rw [tip,hx,tip,add_assoc] at hy
  exact axis_plus_ne L j.2 i.2 (add_left_cancel (hy.trans (add_zero _).symm))

def chess : Bipart (Edge L) (Site L) where
  src := lead ho
  dst := tailEnd ho
  apart i j h := tail_odd ho j ((congrArg (shade ho) h.symm).trans (lead_even ho i))
  unique := by
    intro i j hx hy
    unfold lead at hx
    unfold tailEnd at hy
    by_cases hi : shade ho i.1 = 0 <;> by_cases hj : shade ho j.1 = 0 <;>
      simp only [hi,hj,ite_true,ite_false] at hx hy
    · exact edge_unique hx hy
    · exact (edge_reverse hx hy).elim
    · exact (edge_reverse hy hx).elim
    · exact edge_unique hy hx

theorem chess_ends (i : Edge L) :
    ((chess ho).src i = i.1 ∧ (chess ho).dst i = tip i) ∨
    ((chess ho).src i = tip i ∧ (chess ho).dst i = i.1) := by
  change (lead ho i = _ ∧ tailEnd ho i = _) ∨ _
  by_cases h : shade ho i.1 = 0 <;> simp [chess,lead,tailEnd,h]

theorem chess_degree (x : Site L) :
    (∑ i, ((if x = (chess ho).src i then 1 else 0) +
      (if x = (chess ho).dst i then 1 else 0) : ℕ)) = 4 := by
  have he (i : Edge L) :
      ((if x = (chess ho).src i then 1 else 0) +
      (if x = (chess ho).dst i then 1 else 0) : ℕ) =
      (if x = i.1 then 1 else 0) + (if x = tip i then 1 else 0) := by
    rcases chess_ends ho i with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b]
    exact add_comm _ _
  simp only [he]
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  have hx (a : Bool) : (∑ y : Site L, ((if x = y then 1 else 0) +
      (if x = tip (y,a) then 1 else 0) : ℕ)) = 2 := by
    rw [Finset.sum_add_distrib]
    simp only [tip,← sub_eq_iff_eq_add,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp only [hx,Finset.sum_const,Finset.card_univ,Fintype.card_bool]
  rfl

theorem chess_regular : (chess ho).Regular := by
  constructor
  · intro i
    have he := chess_degree ho ((chess ho).src i)
    simp only [(chess ho).apart,ite_false,add_zero,Finset.sum_boole] at he
    rw [Bipart.left]
    simp only [Nat.cast_id] at he
    refine Eq.trans ?_ he
    congr 1
    ext j
    simp only [Finset.mem_filter]
  intro i
  have he := chess_degree ho ((chess ho).dst i)
  simp only [fun j => Ne.symm ((chess ho).apart j i),ite_false,zero_add,Finset.sum_boole] at he
  rw [Bipart.right]
  simp only [Nat.cast_id] at he
  refine Eq.trans ?_ he
  congr 1
  ext j
  simp only [Finset.mem_filter]

end Chess

section CircuitTrial

variable {L : ℕ} {c s : ℝ}

theorem chess_trial (ho : 2 ∣ L+3) (r : Rotor) (hc : 0 ≤ c) (hs : c^2+s^2=1) :
    ∃ ψ φ : Wave (Site L), mass ψ = 1 ∧ mass φ = 1 ∧
      (∀ x, pairSum ψ φ x x = 1-c*r.cos^4) ∧
      ∀ x a, pairSum ψ φ x (x + project L (step a)) = 2 * kineticTrial r c := by
  obtain ⟨U,hu⟩ := Tilt.exists_unit (Site L) hc hs
  obtain ⟨V,hv⟩ := Tilt.exists_unit (Site L) (s := -s) hc (by rw [neg_sq,hs])
  let g := chess ho
  let ψ := g.circuit.state r Finset.univ
  have huψ : mass ψ = 1 := g.circuit.state_unit r _
  refine ⟨U *ᵥ ψ,V *ᵥ ψ,(act_norm hu.unit ψ).trans huψ,(act_norm hv.unit ψ).trans huψ,?_,?_⟩
  · intro x
    apply hu.average_n hv huψ
    rw [Complex.ofReal_pow]
    rcases chess_ends ho (x,true) with hh|hh
    · exact (congrArg (fun z => ev ψ (pauliZ z)) hh.1.symm).trans ((chess_regular ho).src_mean r _)
    exact (congrArg (fun z => ev ψ (pauliZ z)) hh.2.symm).trans ((chess_regular ho).dst_mean r _)
  intro x a
  have he := (chess_regular ho).average_hop r hu hv hs (x,a)
  rcases chess_ends ho (x,a) with ⟨hx,hy⟩|⟨hy,hx⟩ <;> rw [hx,hy] at he
  · exact he
  rw [pairSum_symm]
  exact he

theorem energy_pairSum (t μ : ℝ) (ψ φ : Wave (Site L)) :
    energy t μ L ψ + energy t μ L φ =
      ∑ x, (-2*t*(∑ a, pairSum ψ φ x (x+project L (step a))) - μ * pairSum ψ φ x x) := by
  rw [← total_pure,← total_pure,total,total,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  simp only [pairSum,Finset.sum_add_distrib]
  ring

theorem circuit_pressure (t μ : ℝ) (r : Rotor) (hc : 0 ≤ c) (hs : c^2+s^2=1) :
    4*t*kineticTrial r c + μ*((1-c*r.cos^4)/2) ≤ pressure t μ := by
  have large : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n+1 by omega) tendsto_id
  apply ge_of_tendsto ((box_pressure_limit t μ).comp large)
  refine Eventually.of_forall fun n => ?_
  let L := 2*n+1
  obtain ⟨ψ,φ,hψ,hφ,hn,hk⟩ := chess_trial (L:=L) (by unfold L; omega) r hc hs
  obtain ⟨η,hη⟩ := exists_ground t μ L
  simp only [Function.comp_apply]
  rw [hη.pressure,le_div_iff₀ (volume_pos L)]
  have he := add_le_add (hη.2 _ hψ) (hη.2 _ hφ)
  rw [energy_pairSum t μ ψ φ] at he
  simp only [hn,hk,Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,
    Nat.cast_ofNat] at he
  unfold volume
  change _ * (Fintype.card (Site L):ℝ) ≤ -energy t μ L η
  linarith only [he]

end CircuitTrial

section Trial

def gateV (s : ℝ) := s*(1-s)/(2*(1-s*(1-s)))
def gateD (s : ℝ) := (1-2*s)/(1-(gateV s)^2)^2
def trialT (s : ℝ) :=
  (1-(gateD s)^2)*((1-(gateV s)^2)^3 + gateV s*(1-3*(gateV s)^2/2))/4

variable {s t μ : ℝ} {ω : State}

theorem gateV_range (hs : s ∈ Set.Icc (0:ℝ) (1/2)) : 0 ≤ gateV s ∧ gateV s ≤ s := by
  have hd : 0 < 2*(1-s*(1-s)) := by nlinarith [sq_nonneg (s-1/2)]
  have hl := hs.1
  have hu : 0 ≤ 1-s := by linarith [hs.2]
  rw [gateV]
  refine ⟨by positivity,(div_le_iff₀ hd).mpr ?_⟩
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (s-1/2)]) hl

theorem gateD_range (hs : s ∈ Set.Icc (0:ℝ) (1/2)) :
    0 < 1-(gateV s)^2 ∧ 0 ≤ gateD s ∧ gateD s ≤ 1 := by
  obtain ⟨hl,hu⟩ := gateV_range hs
  have ha : (gateV s)^2 ≤ s := by nlinarith [hs.2]
  have hb : 0 < 1-(gateV s)^2 := by linarith [hs.2]
  exact ⟨hb,div_nonneg (by linarith [hs.2]) (sq_nonneg _),
    (div_le_one (sq_pos_of_pos hb)).mpr (by nlinarith [sq_nonneg (gateV s ^ 2)])⟩

theorem gate_parameters (hs : s ∈ Set.Icc (0:ℝ) (1/2)) :
    ∃ r : Rotor, (1-gateD s*r.cos^4)/2 = s ∧ trialT s ≤ kineticTrial r (gateD s) := by
  obtain ⟨hd,ha,hb⟩ := gateD_range hs
  obtain ⟨r,hc,hv⟩ := rotor_exists (s := gateV s) (Real.sqrt_nonneg (1-(gateV s)^2))
    (by rw [Real.sq_sqrt hd.le]; ring)
  have he : 1-(gateV s)^2 = r.cos^2 := by rw [hc,Real.sq_sqrt hd.le]
  have h3 : 1-3*(gateV s)^2/2 ≤ r.cos^3 := by
    have hr : 0 ≤ r.cos := hc.symm ▸ Real.sqrt_nonneg _
    have h := mul_nonneg (sq_nonneg (1-r.cos)) (show 0 ≤ 1+2*r.cos by positivity)
    linarith
  refine ⟨r,?_,?_⟩
  · rw [gateD,show r.cos^4 = (1-(gateV s)^2)^2 by rw [he]; ring,
      div_mul_cancel₀ _ (sq_pos_of_pos hd).ne']
    ring
  rw [trialT,kineticTrial,hv,show (1-(gateV s)^2)^3 = r.cos^6 by rw [he]; ring]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_left h3 (gateV_range hs).1) _)
      (by nlinarith)) (by norm_num)

theorem pressure_circuit_trial (ht : 0 < t) (μ : ℝ) (hs : s ∈ Set.Icc (0:ℝ) (1/2)) :
    4*t*trialT s + μ*s ≤ pressure t μ := by
  obtain ⟨r,he,hk⟩ := gate_parameters hs
  obtain ⟨_,hd,hb⟩ := gateD_range hs
  have hv := circuit_pressure t μ r (s := Real.sqrt (1-(gateD s)^2)) hd
    (by rw [Real.sq_sqrt (by nlinarith)]; ring)
  rw [he] at hv
  linarith only [hv,mul_le_mul_of_nonneg_left hk ht.le]

theorem Minimizes.trial (h : Minimizes t μ ω) (ht : 0 < t) (hμ : μ ∈ band t)
    (hs : s ∈ Set.Icc (0:ℝ) (1/2)) :
    trialT s + (-μ/t)/4 * (rho ω-s) ≤ G ω := by
  have hp := pressure_circuit_trial ht μ hs
  rw [h.energy_eq ht hμ] at hp
  apply le_of_mul_le_mul_left _ ht
  have he : t*(-μ/t) = -μ := mul_div_cancel₀ _ ht.ne'
  linarith only [hp,congrArg (· * (rho ω-s)) he]

end Trial

section Parabola

def parabolaDiff (x z d p : ℝ) :=
  1360000*(p^4-x*d^8)*(2*p^3+z*d^3*(2*d^2-3*z^2)) +
    8*(390625*x-365772)*d^6*p^4

set_option maxHeartbeats 1200000 in
theorem parabola_nonneg {x : ℝ} (h : 0 ≤ x) :
    0 ≤ parabolaDiff x (1-x) (6+2*x) ((6+2*x)^2-(1-x)^2) := by
  apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 15^15 by positivity)
  calc
    0 ≤ 12746740831218765557110199563520 + 77952954670111324784023567948800*x + (15*x-2)^2 *
      (56901927143801623307988075109120 +
       239562881735983905142565234649600*x^1 +
       469599435910826810351258669856000*x^2 +
       567004223476376373167554348800000*x^3 +
       470475181208735903952280677600000*x^4 +
       282436294412961807382715544000000*x^5 +
       125492344656498106352679420000000*x^6 +
       41510324302810141844473200000000*x^7 +
       10163533756514584998802500000000*x^8 +
       1812385289110804652295000000000*x^9 +
       228378430527850103737500000000*x^10 +
       19242196082903259000000000000*x^11 +
       970394398228735312500000000*x^12 +
       22042138257421875000000000*x^13) := by positivity
    _ = _ := by unfold parabolaDiff; ring

theorem parabola_trial {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) (1/2)) :
    5379/20000-(625/2176)*(1-2*s)^2 ≤ trialT s := by
  let x := (1-2*s)^2
  let Z := 1-x
  let D := 6+2*x
  let P := D^2-Z^2
  have hx : 0 ≤ x := sq_nonneg _
  have hz : 0 ≤ Z := by unfold Z x; nlinarith [hs.1,hs.2]
  have hd : 0 < D := by unfold D; positivity
  have hp : 0 < P := by unfold P; nlinarith [show Z < D by unfold Z D; linarith]
  have hv : gateV s = Z/D := by
    rw [gateV,div_eq_div_iff (by nlinarith [sq_nonneg (s-1/2)]) hd.ne']
    unfold Z D x
    ring
  have he : 1-(gateV s)^2 = P/D^2 := by
    rw [hv]
    unfold P
    field_simp
  have h : 0 ≤ parabolaDiff x Z D P := parabola_nonneg hx
  have hi : parabolaDiff x Z D P = 10880000*P^4*D^6*
      (trialT s-(5379/20000-(625/2176)*(1-2*s)^2)) := by
    rw [trialT,gateD,he,hv,parabolaDiff,div_pow (1-2*s)]
    change _ = _ * ((1-x/_) * _ /4 - (5379/20000-625/2176*x))
    field_simp
    ring
  rw [hi] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by positivity))

theorem Minimizes.parabola {ω : State} {t μ : ℝ} (h : Minimizes t μ ω)
    (ht : 0 < t) (hμ : μ ∈ band t) (hm : μ ≤ 0) :
    5379/20000 + (17/1250)*(-μ/t)^2 - (1-2*rho ω)*(-μ/t)/8 ≤ G ω := by
  let u := -μ/t
  have hu : 0 ≤ u := div_nonneg (by linarith) ht.le
  have hl : u ≤ 4 := (div_le_iff₀ ht).mpr (by linarith [hμ.1])
  let s := (1-(136/625)*u)/2
  have hs : s ∈ Set.Icc (0:ℝ) (1/2) := by
    constructor <;> unfold s <;> linarith
  apply le_trans _ (h.trial ht hμ hs)
  apply le_trans _ (add_le_add_left (parabola_trial hs) _)
  unfold s u
  exact le_of_eq (by ring)

end Parabola

section TrialPoly

def gateDiff (a b d Z D P : ℝ) :=
  25*(d^2*P^4-b^2*D^8)*d^2*(2*P^3+Z*D^3*(2*D^2-3*Z^2)) -
    2*(100*a*d^3-a^2*(75*d^2+38*a*d-6*a^2))*P^4*D^6

set_option maxHeartbeats 4000000 in
theorem homogeneous_trial {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let d := 2*a+b
    let Z := a*(d-a)
    let D := 2*(d^2-Z)
    let P := D^2-Z^2
    0 ≤ gateDiff a b d Z D P := by
  dsimp only
  calc
    0 ≤
      16384*a^3*b^29 +
      831488*a^4*b^28 +
      20418560*a^5*b^27 +
      321559552*a^6*b^26 +
      3642153728*a^7*b^25 +
      31592359296*a^8*b^24 +
      218345247424*a^9*b^23 +
      1235436897888*a^10*b^22 +
      5835466144488*a^11*b^21 +
      23343793055544*a^12*b^20 +
      79949019512416*a^13*b^19 +
      236343242185614*a^14*b^18 +
      606729763610004*a^15*b^17 +
      1358504184298522*a^16*b^16 +
      2660715925240224*a^17*b^15 +
      4565635223149638*a^18*b^14 +
      6866483012129780*a^19*b^13 +
      9043680682617394*a^20*b^12 +
      10409916366542736*a^21*b^11 +
      10436988917883450*a^22*b^10 +
      9069933686830556*a^23*b^9 +
      6786033036484750*a^24*b^8 +
      4331978664976160*a^25*b^7 +
      2330957143618850*a^26*b^6 +
      1039740928645300*a^27*b^5 +
      375478108321550*a^28*b^4 +
      105938937050000*a^29*b^3 +
      22025731343600*a^30*b^2 +
      3019881760000*a^31*b^1 +
      206245900000*a^32*b^0 := by positivity
    _ = _ := by unfold gateDiff; ring

end TrialPoly

section TrialQ

def lossQ (s : ℝ) := 3/4+(19/50)*s-(3/50)*s^2

variable {s t μ : ℝ} {ω : State}

theorem trialQ (hs : s ∈ Set.Icc (0:ℝ) (1/2)) :
    s-s^2*lossQ s ≤ trialT s := by
  let Z := s*(1-s)
  let D := 2*(1-Z)
  let P := D^2-Z^2
  have hd : 0 < D := by unfold D Z; nlinarith [sq_nonneg (s-1/2)]
  have hp : 0 < P := by
    have hl : 0 ≤ Z := mul_nonneg hs.1 (by linarith [hs.2])
    have hu : Z < D := by unfold D Z; nlinarith [sq_nonneg (s-1/2)]
    unfold P
    nlinarith
  have he : 1-(gateV s)^2 = P/D^2 := by
    change 1-(Z/D)^2 = (D^2-Z^2)/D^2
    field_simp
  have h := homogeneous_trial hs.1 (show 0 ≤ 1-2*s by linarith [hs.2])
  dsimp only at h
  rw [show 2*s+(1-2*s)=1 by ring,one_pow] at h
  change 0 ≤ gateDiff s (1-2*s) 1 Z D P at h
  have hi : gateDiff s (1-2*s) 1 Z D P =
      200*P^4*D^6*(trialT s-(s-s^2*lossQ s)) := by
    rw [trialT,gateD,he,show gateV s = Z/D from rfl,gateDiff,lossQ]
    field_simp
    ring
  rw [hi] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by positivity))

theorem Minimizes.trial_Q (h : Minimizes t μ ω) (ht : 0 < t) (hμ : μ ∈ band t)
    (hs : s ∈ Set.Icc (0:ℝ) (1/2)) :
    s-s^2*lossQ s + (-μ/t)/4 * (rho ω-s) ≤ G ω :=
  (add_le_add_left (trialQ hs) _).trans (h.trial ht hμ hs)

end TrialQ

end XY

module

public import LambertianBilliards.GraphBalance
public import LambertianBilliards.GraphChordFlux

/-! The two-opening estimate in the strip between parallel sections. -/

@[expose] public section
open Set Real Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace LambertianBilliards
noncomputable section

/-- Vertical opening with inward normal (k,0), k = ±1. Its domain consists of heights. -/
def verticalPatch (D : Set Plane) (r k lo hi : ℝ) (hk : k ^ 2 = 1)
    (hD : ∀ z ∈ D, 0 < k * (z.1 - r)) : ReflectingPatch D where
  domain := Ioo lo hi
  domainMeas := measurableSet_Ioo
  point := Prod.mk r
  pointMeas := measurable_prodMk_left
  tangent _ := (0, 1)
  tangentMeas := measurable_const
  dx := fun x _ ↦ hasDerivAt_const x _
  dy := fun x _ ↦ hasDerivAt_id x
  regular := by intros; norm_num
  injective := fun _ _ _ _ e ↦ congrArg Prod.snd e
  sign := k
  sign_sq := hk
  outside := fun y _ h ↦ by simpa using hD (r,y) h
  inward := by
    intro y _ w h
    have hmid := hD _ (h.2 (show (1/2 : ℝ) ∈ Ioo 0 1 by constructor <;> norm_num))
    change 0 < k * ((r + 1/2*(w.1-r))-r) at hmid
    change 0 ≤ k * ((w.1-r)*1-(w.2-y)*0)
    nlinarith only [hmid]

def sectionStrip (s t : ℝ) : Set Plane := {p | s < p.1 ∧ p.1 < t}

theorem isOpen_sectionStrip (s t : ℝ) : IsOpen (sectionStrip s t) :=
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)

def stripRight (s t lo hi : ℝ) : ReflectingPatch (sectionStrip s t) :=
  verticalPatch _ t (-1) lo hi (by norm_num) (fun z hz ↦ by simpa using sub_pos.2 hz.2)

def stripLeft (s t lo hi : ℝ) : ReflectingPatch (sectionStrip s t) :=
  verticalPatch _ s 1 lo hi (by norm_num) (fun z hz ↦ by simpa using sub_pos.2 hz.1)

theorem patchFlux_le_source {D : Set Plane} (hD : IsOpen D) (a b : ReflectingPatch D) :
    patchFlux a b a.domain b.domain ≤ ∫⁻ x in a.domain, ENNReal.ofReal (a.speed x) := by
  apply setLIntegral_mono' a.domainMeas
  intro x hx
  rw [← finite_patch_row hD a b hx b.domainMeas Subset.rfl]
  exact (mul_le_mul_right (show finitePatchMass a x (b.point '' b.domain) ≤ 1 from prob_le_one) _).trans_eq
    (mul_one _)

theorem strip_flux_bound {s t lo₁ hi₁ lo₂ hi₂ : ℝ} (hst : s < t) (h₁ : lo₁ ≤ hi₁) (h₂ : lo₂ ≤ hi₂) :
    let a := stripRight s t lo₂ hi₂
    let b := stripLeft s t lo₁ hi₁
    patchFlux a b a.domain b.domain ≤ ENNReal.ofReal
      (min (min (hi₁-lo₁) (hi₂-lo₂)) ((hi₁-lo₁)*(hi₂-lo₂)/(2*(t-s)))) := by
  intro a b
  have hD := isOpen_sectionStrip s t
  rw [show ENNReal.ofReal (min (min (hi₁-lo₁) (hi₂-lo₂)) ((hi₁-lo₁)*(hi₂-lo₂)/(2*(t-s)))) =
    min (min (ENNReal.ofReal (hi₁-lo₁)) (ENNReal.ofReal (hi₂-lo₂)))
      (ENNReal.ofReal ((hi₁-lo₁)*(hi₂-lo₂)/(2*(t-s)))) by simp]
  refine le_min (le_min ?_ ?_) ?_
  · rw [patchFlux_swap hD]
    simpa [b, stripLeft, verticalPatch, FlightArc.speed, vecLen, Real.volume_Ioo] using
      patchFlux_le_source hD b a
  · simpa [a, stripRight, verticalPatch, FlightArc.speed, vecLen, Real.volume_Ioo] using
      patchFlux_le_source hD a b
  · have hd := sub_pos.2 hst
    have hxy (x y : ℝ) : patchInteraction a b x y ≤ ENNReal.ofReal (1 / (2*(t-s))) := by
      classical
      unfold patchInteraction
      split_ifs
      · apply ENNReal.ofReal_le_ofReal
        change |((0*(y-x)-1*(s-t))*(0*(y-x)-1*(s-t)))| /
          (2*√((s-t)^2+(y-x)^2)^3) ≤ _
        have hlen : t-s ≤ √((s-t)^2+(y-x)^2) := by
          rw [← sqrt_sq hd.le, sub_sq_comm t s]; apply sqrt_le_sqrt; linarith [sq_nonneg (y-x)]
        have hsimp : 0*(y-x)-1*(s-t) = t-s := by ring
        rw [hsimp, abs_of_nonneg (mul_nonneg hd.le hd.le)]
        apply (div_le_div_iff₀ (by positivity [hd.trans_le hlen]) (by positivity)).2
        nlinarith only [pow_le_pow_left₀ hd.le hlen 3]
      · exact zero_le
    apply (lintegral_mono fun x ↦ lintegral_mono fun y ↦ hxy x y).trans_eq
    simp only [lintegral_const, Measure.restrict_apply_univ]
    change ENNReal.ofReal _ * volume (Ioo lo₁ hi₁) * volume (Ioo lo₂ hi₂) = _
    rw [Real.volume_Ioo, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (sub_nonneg.2 h₁))]
    congr 1; ring

/-- A positive finite ray crosses the intermediate vertical line while still in the domain. -/
theorem vertical_crossing {D : Set Plane} {z e : Plane} {T r : ℝ} (hT : 0 < T)
    (hpath : MapsTo (ray (z,e)) (Ioo 0 T) D)
    (hcross : (z.1 < r ∧ r < (ray (z,e) T).1) ∨ ((ray (z,e) T).1 < r ∧ r < z.1)) :
    ∃ τ ∈ Ioo 0 T, (ray (z,e) τ).1 = r ∧ ray (z,e) τ ∈ D ∧
      ∀ v ∈ Ioo 0 τ, (ray (z,e) v).1 ∈ Ioo (min z.1 r) (max z.1 r) := by
  let τ := (r-z.1)/e.1
  change (z.1 < r ∧ r < z.1 + T*e.1) ∨ (z.1 + T*e.1 < r ∧ r < z.1) at hcross
  have hpos : 0 < τ ∧ τ < T := by
    rcases hcross with h | h
    · have he : 0 < e.1 := by by_contra! hn; linarith [mul_nonpos_of_nonneg_of_nonpos hT.le hn]
      exact ⟨div_pos (sub_pos.2 h.1) he, (div_lt_iff₀ he).2 (by linarith [h.2])⟩
    · have he : e.1 < 0 := by by_contra! hn; linarith [mul_nonneg hT.le hn]
      exact ⟨div_pos_of_neg_of_neg (sub_neg.2 h.2) he, (div_lt_iff_of_neg he).2 (by linarith [h.1])⟩
  have he0 : e.1 ≠ 0 := by intro he; simp [τ, he] at hpos
  have heq : (ray (z,e) τ).1 = r := by change z.1 + ((r-z.1)/e.1)*e.1 = r; field_simp; ring
  refine ⟨τ, hpos, heq, hpath hpos, ?_⟩
  intro v hv
  change z.1 + τ * e.1 = r at heq
  change min z.1 r < z.1 + v*e.1 ∧ z.1 + v*e.1 < max z.1 r
  rcases hcross with h | h
  · rw [min_eq_left h.1.le,max_eq_right h.1.le]
    have he : 0 < e.1 := by by_contra! hn; linarith [mul_nonpos_of_nonneg_of_nonpos hT.le hn]
    constructor <;> linarith [mul_pos hv.1 he, mul_lt_mul_of_pos_right hv.2 he]
  · rw [min_eq_right h.2.le,max_eq_left h.2.le]
    have he : e.1 < 0 := by by_contra! hn; linarith [mul_nonneg hT.le hn]
    constructor <;> linarith [mul_neg_of_pos_of_neg hv.1 he, mul_lt_mul_of_neg_right hv.2 he]

end
end LambertianBilliards

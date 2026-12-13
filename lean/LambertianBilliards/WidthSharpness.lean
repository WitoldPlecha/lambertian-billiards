module

public import LambertianBilliards.ScreenedGeometry
public import LambertianBilliards.ShortFlightCutoffs
public import LambertianBilliards.GraphPhysicalClassification

/-! Width sharpness for two-wall channels under the physical path law. -/

@[expose] public section
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace LambertianBilliards.TwoWallChannel
noncomputable section
variable (C : TwoWallChannel)

private theorem crossing_zero_of_no_chord {s t : ℝ}
    (h : ∀ p q : Plane, p.1 < min s t → max s t < q.1 → ¬clearChord C.D p q) :
    C.J (crossing (fun z : C.State ↦ z.val.1) s t) = 0 := by
  let V := crossing (fun z : C.State ↦ z.val.1) s t
  have hₓ : Measurable (fun z : C.State ↦ z.val.1) := measurable_fst.comp measurable_subtypeVal
  have hV : MeasurableSet V := (measurableSet_lt (hₓ.comp measurable_fst) measurable_const).inter
    (measurableSet_lt measurable_const (hₓ.comp measurable_snd))
  change C.J V = 0
  rw [← lintegral_indicator_one hV,
    C.flight_integral (f := V.indicator 1) (measurable_const.indicator hV)]
  apply tsum_eq_zero_iff.2; intro i
  apply tsum_eq_zero_iff.2; intro j
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_restrict_mem (μ := volume) (C.patch i).domainMeas] with x hx
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_restrict_mem (μ := volume) (C.patch j).domainMeas] with y hy
  by_cases hv : (C.node i x,C.node j y) ∈ V
  · change (C.node i x).val.1 < min s t ∧ max s t < (C.node j y).val.1 at hv
    rw [C.node_val i hx,C.node_val j hy] at hv
    simp [patchInteraction,h _ _ hv.1 hv.2]
  · simp [indicator_of_notMem hv]

/-- For a divergent inverse-square integral there exists a recurrent realization with
the very same width and the same abscissa of the left face. Every admissible start
has the full path conclusions, as well as repeated hits on every fixed positive-length set. -/
theorem exists_recurrent_realization (div : ¬FiniteWidthResistance C.width) :
    ∃ E : TwoWallChannel, E.A = C.A ∧ E.width = C.width ∧
      ∀ (z : E.State) (ν : Measure ℝ) [IsProbabilityMeasure ν], ν ≪ volume →
        (∀ᵐ θ ∂ν, 0 < exitLength E.D (z.val,angleVector θ)) →
        (∀ᵐ ω ∂E.physicalLaw z ν, E.RecurrentPath ω) ∧
        (∀ B : Set E.State, MeasurableSet B → 0 < E.length B →
          ∀ᵐ ω ∂E.physicalLaw z ν, ∀ m, ∃ n ≥ m, ω n ∈ Sum.inl '' B) := by
  obtain ⟨E,hA,hwidth,a,ha,short⟩ := C.exists_short_chord_realization
  have hdiv : ¬FiniteWidthResistance E.width := hwidth ▸ div
  have hm : Measurable E.width := (E.upperMeas.sub E.lowerMeas).div_const 2
  have hp (t : ℝ) (h : E.A < t) : 0 < E.width t := half_pos (sub_pos.2 (E.geometry.ordered t h))
  obtain ⟨s,hs,hg⟩ := sublinear_sections_of_infinite_resistance hm
    ((eventually_gt_atTop E.A).mono fun t ht ↦ hp t ht) hdiv
  have mass (w : E.State) (hw : w ∈ E.Regular) : E.P w univ = 1 := by
    change graphFiniteKernel E.geometry.open_channel E.upperMeas w univ = 1
    rw [graphFiniteKernel,finiteFlightKernel_mass]
    change lambertAngleLaw _ = 1
    apply (mem_ae_iff_prob_eq_one (measurable_prodMk_left
      (measurableSet_finiteLaunches E.geometry.open_channel
        (measurable_graphDirection E.upperMeas)))).1
    obtain ⟨v,k,hk,hv,he⟩ := E.direction_frame w
    filter_upwards [E.regular_inward hw,ae_no_terminal_from_frame (A := E.A) hs hg w.val v hk hv]
      with θ hpos hne
    exact ⟨hpos, lt_top_iff_ne_top.2 (by simpa only [flightLength,he] using hne)⟩
  let : IsMarkovKernel E.recurrentKernel := by
    constructor; intro w; constructor
    by_cases hw : w ∈ E.Regular
    · rw [E.recurrent_row hw]; exact mass w hw
    · simpa [recurrentKernel,Kernel.piecewise_apply,hw] using mass _ E.regular_nonempty.choose_spec
  have he : E.length ⊗ₘ E.recurrentKernel = E.J :=
    Measure.compProd_congr (E.ae_regular.mono fun w hw ↦ E.recurrent_row hw)
  have hc : ContinuousOn E.width (Ici a) :=
    ((E.geometry.localUpper.continuousOn.sub E.geometry.localLower.continuousOn).div_const 2).mono
      (fun _ hx ↦ ha.trans_le hx)
  have hits {B : Set E.State} (hB : MeasurableSet B) (hb : 0 < E.length B) (w : E.State) :
      ∀ᵐ ω ∂chainLaw E.recurrentKernel w, ∀ m, ∃ n ≥ m, ω n ∈ B := by
    apply recurrence_of_radial_cutoffs (μ := E.length) (a := a) (X := fun w : E.State ↦ w.val.1)
      (he ▸ E.flight_symmetric) (fun q hq h ↦ E.constant_of_equal_flights hq (he ▸ h))
      E.recurrent_row_ac (measurable_fst.comp measurable_subtypeVal) E.band_finite _ hB hb w
    intro b hab ε hε
    rw [he]
    apply small_cutoffs_of_short_crossings E.flight_symmetric
      (measurable_fst.comp measurable_subtypeVal)
      hab hm hc (fun _ ht ↦ hp _ (ha.trans_le ht))
      (fun _ hx _ hy ↦ E.crossing_bound (ha.trans_le hx) (ha.trans_le hy)) _ hdiv hε
    intro u hu v hv far
    apply E.crossing_zero_of_no_chord
    intro p q h₁ h₂ ch
    rcases lt_trichotomy u v with huv | huv | hvu
    · rw [min_eq_left huv.le] at h₁; rw [max_eq_right huv.le] at h₂
      rw [abs_of_neg (sub_neg.2 huv),neg_sub] at far
      exact far.not_ge (short u hu v huv p q ch h₁ h₂)
    · subst v; simp [hp u (ha.trans_le hu) |>.not_gt] at far
    · rw [min_eq_right hvu.le] at h₁; rw [max_eq_left hvu.le] at h₂
      rw [abs_of_pos (sub_pos.2 hvu),min_comm] at far
      exact far.not_ge (short v hv u hvu p q ch h₁ h₂)
  refine ⟨E,hA,hwidth,?_⟩
  intro z ν _ hac hin
  have finite : ∀ᵐ θ ∂ν, exitLength E.D (z.val,angleVector θ) ≠ ⊤ := by
    apply hac.ae_le
    change ∀ᵐ θ ∂(volume : Measure ℝ), exitLength E.D (z.val,angleVector θ) ≠ ⊤
    simpa only [zero_add] using
      ae_flightLength_ne_top_of_subsequence (A := E.A) hs hg z.val 0 volume
  have freq (B : Set E.State) (hB : MeasurableSet B) (hpos : 0 < E.length B) :=
    E.physical_frequent_of_hits mass z hac (hin.and (finite.mono fun _ h ↦ lt_top_iff_ne_top.2 h))
      hB (hits hB hpos)
  exact ⟨E.physical_recurrence_of_hits hs hg z hac hin freq,freq⟩

private theorem exists_admissible_start :
    ∃ (z : C.State) (ν : Measure ℝ), IsProbabilityMeasure ν ∧ ν ≪ volume ∧
      ∀ᵐ θ ∂ν, 0 < exitLength C.D (z.val,angleVector θ) := by
  obtain ⟨x,hx,hd⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (show volume (Ioo C.A (C.A+1)) ≠ 0 by simp [Real.volume_Ioo])
    (ae_restrict_of_ae (ae_differentiable_on_graph_tail C.geometry.variationUpper))
  let z := C.node .upper x
  have hz := C.node_val .upper (show x ∈ (C.patch .upper).domain from ⟨hx.1,hd hx.1⟩)
  let b := arctan (deriv C.upper x) - π/2
  let F := fun θ : ℝ ↦ θ+b
  have hm : Measurable F := measurable_id.add_const _
  refine ⟨z, lambertAngleLaw.map F,
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance, ?_, ?_⟩
  · simpa only [F,map_add_right_eq_self] using lambert_ac.map hm
  · have hm' : Measurable (fun θ ↦ exitLength C.D (z.val,angleVector θ)) :=
      (measurable_exitLength C.geometry.open_channel).comp
        (measurable_const.prodMk (measurable_cos.prodMk measurable_sin))
    apply (ae_map_iff hm.aemeasurable (measurableSet_lt measurable_const hm')).2
    filter_upwards [ae_graph_upper_flight_pos hx.1 (C.geometry.ordered x hx.1)
      (C.geometry.localLower.continuousOn.continuousAt (Ioi_mem_nhds hx.1)) (hd hx.1)] with θ hh
    change 0 < exitLength C.D ((C.node .upper x).val,angleVector (θ+b))
    rw [hz, show θ + b = arctan (deriv C.upper x) + θ - π/2 by dsimp [b]; ring,
      ← upper_frame_angleVector]
    exact hh

/-- Theorem 1(iii). All realizations of the width on the physical half-line escape from
every admissible start exactly when the inverse-square integral is finite. -/
theorem all_realizations_escape_iff :
    (∀ E : TwoWallChannel, E.A = C.A → EqOn E.width C.width (Ioi C.A) →
      ∀ (z : E.State) (ν : Measure ℝ) [IsProbabilityMeasure ν], ν ≪ volume →
        (∀ᵐ θ ∂ν, 0 < exitLength E.D (z.val,angleVector θ)) →
        ∀ᵐ ω ∂E.physicalLaw z ν, Tendsto (E.stoppedX ω) atTop atTop) ↔
      FiniteWidthResistance C.width := by
  constructor
  · intro allEscape
    by_contra div
    obtain ⟨E,hA,hw,recurs⟩ := C.exists_recurrent_realization div
    obtain ⟨z,ν,hν,hac,hin⟩ := E.exists_admissible_start
    let := hν
    obtain ⟨ω,hr,he⟩ := ((recurs z ν hac hin).1.and
      (allEscape E hA (fun x _ ↦ congrFun hw x) z ν hac hin)).exists
    exact (hr.2.2.2.1.2.1 1 zero_lt_one)
      ((he.eventually_ge_atTop (E.A+1)).mono fun _ ht ↦ not_lt_of_ge ht)
  · intro h E _ hw z ν _ hac hin
    have htail : E.width =ᶠ[atTop] C.width := (eventually_gt_atTop C.A).mono fun _ hx ↦ hw hx
    exact (E.physical_escape ((finiteWidthResistance_congr_tail htail).2 h) z hac hin).mono
      fun _ hω ↦ hω.1

end
end LambertianBilliards.TwoWallChannel

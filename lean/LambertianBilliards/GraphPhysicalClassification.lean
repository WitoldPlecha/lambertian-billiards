module

public import LambertianBilliards.DoubleLog

public import LambertianBilliards.GraphTerminalCone
public import LambertianBilliards.GraphConvexCapacity

/-! Width classification for one common stopped path law, including the double-log family. -/

@[expose] public section
open Set Real Filter MeasureTheory ProbabilityTheory Function
open scoped ENNReal Topology
namespace LambertianBilliards.TwoWallChannel
noncomputable section
variable (C : TwoWallChannel)

theorem regular_live_row_of_mass (hm : ∀ w ∈ C.Regular, C.P w univ = 1) {z : C.State} (hz : z ∈ C.Regular) :
    C.Q (.inl z) = (C.recurrentKernel z).map Sum.inl := by
  rw [C.recurrent_row hz]
  symm
  apply Measure.eq_of_le_of_measure_univ_eq
  · apply Measure.le_iff.2; intro B hB
    rw [Measure.map_apply measurable_inl hB,← C.Q_live z _ (measurable_inl hB)]
    exact measure_mono (image_preimage_subset ..)
  · rw [Measure.map_apply measurable_inl MeasurableSet.univ,preimage_univ,hm z hz,measure_univ]

theorem physical_frequent_of_hits [IsMarkovKernel C.recurrentKernel]
    (hm : ∀ w ∈ C.Regular, C.P w univ = 1) (z : C.State) {ν : Measure ℝ}
    (hac : ν ≪ volume) (hfin : ∀ᵐ θ ∂ν, exitLength C.D (z.val,angleVector θ) ∈ Ioo 0 ⊤)
    {B : Set C.State} (hB : MeasurableSet B) (hits : ∀ w, ∀ᵐ ω ∂chainLaw C.recurrentKernel w, ∀ m, ∃ n ≥ m, ω n ∈ B) :
    ∀ᵐ ω ∂C.physicalLaw z ν, ∀ m, ∃ n ≥ m, ω n ∈ Sum.inl '' B := by
  let V := (Sum.inl : C.State → FlightState C.D) '' B
  have vm : MeasurableSet V := hB.inl_image
  have his (w : C.State) : Sum.inl w ∈ V ↔ w ∈ B := Sum.inl_injective.mem_set_image
  have reg (w : C.State) : ∀ᵐ y ∂C.recurrentKernel w, y ∈ C.Regular := (C.recurrent_row_ac w).ae_le C.ae_regular
  have equal (n : ℕ) (w : C.State) (hw : w ∈ C.Regular) :
      survival C.Q Vᶜ n (.inl w) = survival C.recurrentKernel Bᶜ n w := by
    induction n generalizing w with
    | zero => rfl
    | succ n ih =>
      rw [survival_succ,survival_succ,killedStep,killedStep]
      by_cases hh : w ∈ B
      · rw [indicator_of_notMem (s := Vᶜ) (not_not_intro ((his w).2 hh)),
          indicator_of_notMem (s := Bᶜ) (not_not_intro hh)]
      · rw [indicator_of_mem (s := Vᶜ) (mt (his w).1 hh),indicator_of_mem (s := Bᶜ) hh,
          C.regular_live_row_of_mass hm hw,lintegral_map (measurable_survival C.Q vm.compl _) measurable_inl]
        exact lintegral_congr_ae ((reg w).mono fun y hy ↦ ih y hy)
  have forever (w : C.State) (hw : w ∈ C.Regular) : survivalForever C.Q Vᶜ (.inl w) = 0 := by
    have h := hits w
    rw [survivalForever,show (fun n ↦ survival C.Q Vᶜ n (.inl w)) = _ from funext (fun n ↦ equal n w hw)]
    change survivalForever C.recurrentKernel Bᶜ w = 0
    rw [survivalForever_eq_probability _ _ hB.compl]
    exact measure_eq_zero_iff_ae_notMem.2 (h.mono fun ω h ha ↦ by
      obtain ⟨n,_,hn⟩ := h 0; exact ha n hn)
  have zero (m : ℕ) (w : C.State) (hw : w ∈ C.Regular) :
      ((rowIntegral C.Q)^[m] (survivalForever C.Q Vᶜ)) (.inl w) = 0 := by
    induction m generalizing w with
    | zero => exact forever w hw
    | succ m ih =>
      rw [iterate_succ_apply',rowIntegral,C.regular_live_row_of_mass hm hw,lintegral_map
        (iterate_row_meas _ (measurable_survivalForever C.Q vm.compl) _) measurable_inl]
      exact lintegral_eq_zero_of_ae_eq_zero ((reg w).mono fun y hy ↦ ih y hy)
  have hfirst : ∀ᵐ θ ∂ν, C.firstStopped z θ ∈ Sum.inl '' C.Regular := by
    filter_upwards [hfin,C.first_avoids_null C.regular_meas.compl
      (ae_iff.1 C.ae_regular) z hac] with θ hh hn
    have he : C.firstStopped z θ = .inl (C.firstLanding z θ) := by
      simp [firstStopped,flightSample,flightLength,hh.2.ne,hh.1,firstLanding,boundaryStep]
    rw [he] at hn ⊢
    exact ⟨_,by by_contra h; exact hn ⟨_,h,rfl⟩,rfl⟩
  have ρh := (ae_map_iff (C.firstStopped_meas z).aemeasurable C.regular_meas.inl_image).2 hfirst
  have meas : MeasurableSet {ω : ℕ → FlightState C.D | ∀ m, ∃ n ≥ m, ω n ∈ V} := by
    rw [show {ω : ℕ → FlightState C.D | ∀ m, ∃ n ≥ m, ω n ∈ V} =
      ⋂ m : ℕ, ⋃ n : {n : ℕ // m ≤ n}, (fun ω ↦ ω n.val) ⁻¹' V by ext; simp]
    exact .iInter fun m ↦ .iUnion fun n ↦ measurable_pi_apply _ vm
  apply (ae_map_iff (withLaunch_meas (.inl z : FlightState C.D)).aemeasurable meas).2
  have h := afterFirst_ae_of_ae_start C.Q (ν.map (C.firstStopped z)) meas (by
    filter_upwards [ρh] with v hv
    obtain ⟨w,hw,rfl⟩ := hv
    apply ae_all_iff.2; intro m
    rw [ae_iff]
    have hh := survivalForever_segment C.Q (.inl w) vm.compl m
    rw [chain_lintegral_iterate _ _ _ (measurable_survivalForever C.Q vm.compl),zero m w hw] at hh
    simpa using hh)
  filter_upwards [h] with ω hh m
  obtain ⟨n,hn,hit⟩ := hh m; exact ⟨n+1,by omega,hit⟩

theorem physical_frequent (ht : ¬FiniteWidthTest C.width) (z : C.State) {ν : Measure ℝ}
    (hac : ν ≪ volume) (hin : ∀ᵐ θ ∂ν, 0 < exitLength C.D (z.val,angleVector θ))
    {B : Set C.State} (hB : MeasurableSet B) (hp : 0 < C.length B) :
    ∀ᵐ ω ∂C.physicalLaw z ν, ∀ m, ∃ n ≥ m, ω n ∈ Sum.inl '' B := by
  let := C.recurrent_markov ht
  exact C.physical_frequent_of_hits (fun _ hw ↦ C.regular_row_mass ht hw) z hac
    (C.first_finite ht z hac hin) hB (C.recurrent_hits ht hB hp)


theorem oscillation_of_interval_hits {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℕ → ℝ} {A : ℝ} (hbound : ∀ᵐ ω ∂μ, ∀ n, A ≤ X ω n)
    (hits : ∀ s t : ℝ, A ≤ s → s < t → ∀ᵐ ω ∂μ, ∀ m, ∃ n ≥ m, X ω n ∈ Ioo s t) :
    ∀ᵐ ω ∂μ, OscillatesFrom A (X ω) := by
  let r := fun i : ℕ ↦ A + 1/((i:ℝ)+1)
  let s := fun i : ℕ ↦ max A (i:ℝ)
  have hlow (i) := hits A (r i) le_rfl (lt_add_of_pos_right _ (show 0 < 1/((i : ℝ)+1) by positivity))
  have hhigh (i) := hits (s i) (s i+1) (le_max_left ..) (lt_add_of_pos_right _ zero_lt_one)
  filter_upwards [hbound,ae_all_iff.2 hlow,ae_all_iff.2 hhigh] with ω hge h₁ h₂
  refine ⟨Eventually.of_forall hge,?_,?_⟩
  · intro ε hε
    obtain ⟨i,hi⟩ := exists_nat_gt ε⁻¹
    have hsmall : 1/((i:ℝ)+1) < ε := by
      apply (div_lt_iff₀ (by positivity)).2
      have hh := (div_lt_iff₀ hε).1 (show 1/ε < (i:ℝ) by simpa [one_div] using hi)
      linarith
    apply frequently_atTop.2; intro m
    obtain ⟨n,hn,hx⟩ := h₁ i m
    exact ⟨n,hn,hx.2.trans (add_lt_add_right hsmall _)⟩
  · intro R
    obtain ⟨i,hi⟩ := exists_nat_ge R
    apply frequently_atTop.2; intro m
    obtain ⟨n,hn,hx⟩ := h₂ i m
    exact ⟨n,hn,hi.trans ((le_max_right ..).trans hx.1.le)⟩

def RecurrentPath (ω : ℕ → FlightState C.D) : Prop :=
  let p := C.recordedPoint ∘ ω
  (∀ n, ∃ w ∈ C.Regular, ω (n+1) = .inl w) ∧ Tendsto (collisionTime p) atTop atTop ∧
    OscillatesFrom C.A (fun n ↦ (p n).1) ∧ OscillatesFrom C.A (C.stoppedX ω) ∧
    (C.L = C.U → ∀ n, C.A < (p (n+1)).1) ∧
    ∀ l u : ℝ, C.L ≤ l → l < u → u ≤ C.U → ∀ (m : ℕ) (T : ℝ),
      ∃ n ≥ m, T ≤ collisionTime p n ∧ (p n).1 = C.A ∧ (p n).2 ∈ Ioo l u

theorem regular_away_from_tip (htip : C.L = C.U) {z : C.State} (hz : z ∈ C.Regular) :
    C.A < z.val.1 := by
  obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.1 hz
  rw [C.node_val i hx]; cases i with
  | upper => exact hx.1
  | lower => exact hx.1
  | left => exact ((hx.1.trans hx.2).ne htip).elim


theorem physical_recurrence_of_hits {s : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    (hg : Tendsto (fun n ↦ C.width (s n) / s n) atTop (𝓝 0)) (z : C.State) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hac : ν ≪ volume) (hin : ∀ᵐ θ ∂ν, 0 < exitLength C.D (z.val,angleVector θ))
    (freq : ∀ B : Set C.State, MeasurableSet B → 0 < C.length B →
      ∀ᵐ ω ∂C.physicalLaw z ν, ∀ m, ∃ n ≥ m, ω n ∈ Sum.inl '' B) :
    ∀ᵐ ω ∂C.physicalLaw z ν, C.RecurrentPath ω := by
  let μ := C.physicalLaw z ν
  let p := fun ω : ℕ → FlightState C.D ↦ C.recordedPoint ∘ ω
  have hX : Measurable (fun z : C.State ↦ z.val.1) := measurable_fst.comp measurable_subtypeVal
  have hfp : ∀ᵐ θ ∂ν, exitLength C.D (z.val,angleVector θ) ≠ ⊤ := hac.ae_le (by
    change ∀ᵐ θ ∂(volume : Measure ℝ), exitLength C.D (z.val,angleVector θ) ≠ ⊤
    simpa only [zero_add] using ae_flightLength_ne_top_of_subsequence (A := C.A) hs hg z.val 0 volume)
  have hgood := C.correct_after_launch z hac hin (V := ∅) MeasurableSet.empty
    (hfp.mono fun _ h hh ↦ (h (by simpa using hh)).elim) (fun w _ ↦ by
      obtain ⟨v,k,hk,hv,he⟩ := C.direction_frame w
      filter_upwards [ae_no_terminal_from_frame (A := C.A) hs hg w.val v hk hv] with θ hh h
      exact (hh (by simpa [flightLength,he] using h)).elim)
  have live : ∀ᵐ ω ∂μ, ∀ n, ∃ w ∈ C.Regular, ω (n+1) = .inl w := by
    filter_upwards [hgood] with ω h n
    rcases h n with ⟨w,hw,he⟩ | ⟨_,⟨v,hv,rfl⟩,_⟩
    · exact ⟨w,hw,he.symm⟩
    · exact hv.elim
  have bound : ∀ᵐ ω ∂μ, ∀ n, C.A ≤ (p ω n).1 := by
    filter_upwards [live,C.physicalLaw_start z ν] with ω hh hz n
    cases n with
    | zero => simpa [p,hz,recordedPoint] using C.abscissa_ge z
    | succ n =>
      obtain ⟨w,_,he⟩ := hh n; simpa [p,he,recordedPoint] using C.abscissa_ge w
  have hits {B : Set C.State} (hB : MeasurableSet B) (hp : 0 < C.length B) :
      ∀ᵐ ω ∂μ, ∀ m, ∃ n ≥ m, ∃ w ∈ B, p ω n = w.val := by
    filter_upwards [freq B hB hp] with ω hh m
    obtain ⟨n,hn,w,hw,he⟩ := hh m
    exact ⟨n,hn,w,hw,by simp [p,← he,recordedPoint]⟩
  have hosc := oscillation_of_interval_hits bound (fun s t hs ht ↦ by
    filter_upwards [hits (hX measurableSet_Ioo) (C.right_interval_positive hs ht)] with ω hh m
    obtain ⟨n,hn,w,hw,he⟩ := hh m; exact ⟨n,hn,he ▸ hw⟩)
  have htime := hosc.mono fun ω hh ↦ collisionTime_tendsto (p ω) (fun R ↦ (hh.2.2 R).exists)
  have hface := ae_all_face_intervals (p := p) (A := C.A) htime (L := C.L) (U := C.U)
    (fun r s hr hrs hs ↦ by
      filter_upwards [hits ((measurableSet_eq_fun hX measurable_const).inter
        ((measurable_snd.comp measurable_subtypeVal) measurableSet_Ioo)) (C.face_interval_positive hr hrs hs)]
        with ω hh m
      obtain ⟨n,hn,w,hw,he⟩ := hh m; exact ⟨n,hn,he ▸ hw⟩)
  filter_upwards [live,C.physicalLaw_start z ν,hosc,htime,hface] with ω hh hz ho hT hf
  have hn : ¬∃ n, C.hasRay ω n := by
    rintro ⟨n,v,he⟩; cases n with
    | zero => rw [hz] at he; contradiction
    | succ n => obtain ⟨w,_,hw⟩ := hh n; rw [hw] at he; contradiction
  have he : C.stoppedX ω = physicalX (p ω) := by funext t; simp [stoppedX,hn,p]
  refine ⟨hh,hT,ho,he ▸ oscillation_in_physical_time hT (physicalX_collision _ hT)
      (fun n t hl hr ↦ (physicalX_between _ hl hr).1) ho,?_,hf⟩
  intro htip n; obtain ⟨w,hw,h⟩ := hh n
  simpa [p,h,recordedPoint] using C.regular_away_from_tip htip hw

theorem physical_recurrence (ht : ¬FiniteWidthTest C.width) (z : C.State) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hac : ν ≪ volume) (hin : ∀ᵐ θ ∂ν, 0 < exitLength C.D (z.val,angleVector θ)) :
    ∀ᵐ ω ∂C.physicalLaw z ν, C.RecurrentPath ω := by
  obtain ⟨s,hs,hg⟩ := sublinear_sections_of_divergence (g := C.width)
    ((C.upperMeas.sub C.lowerMeas).div_const 2)
    ((eventually_gt_atTop C.A).mono fun t hh ↦ half_pos (sub_pos.2 (C.geometry.ordered t hh))) ht
  exact C.physical_recurrence_of_hits hs hg z hac hin (fun _ ↦ C.physical_frequent ht z hac hin)

/-- The logarithmic integral classifies every convex tail. The limiting aperture
distinguishes infinitely many collisions from a last infinite flight in the escape case. -/
theorem convex_tail_classification {a : ℝ} (hl : ConvexOn ℝ (Ici a) C.lower)
    (hu : ConcaveOn ℝ (Ici a) C.upper) :
    ∃ k ≥ (0 : ℝ), Tendsto (fun x ↦ C.width x / x) atTop (𝓝 k) ∧
      ∀ (z : C.State) (ν : Measure ℝ) [IsProbabilityMeasure ν], ν ≪ volume →
      (∀ᵐ θ ∂ν, 0 < exitLength C.D (z.val, angleVector θ)) →
      ∀ᵐ ω ∂C.physicalLaw z ν,
        (¬FiniteWidthTest C.width → C.RecurrentPath ω) ∧
        (FiniteWidthTest C.width → Tendsto (C.stoppedX ω) atTop atTop ∧
          (k = 0 → C.InfiniteCollisionEscape ω) ∧ (0 < k → C.FinalRayEscape ω)) := by
  obtain ⟨_, _, l, u, hlu, _, _, _, hlim⟩ := C.convex_recession hl hu
  let k := (u - l) / 2
  have hk : 0 ≤ k := div_nonneg (sub_nonneg.2 hlu) (by norm_num)
  refine ⟨k, hk, hlim, ?_⟩
  intro z ν _ hac hin
  by_cases ht : FiniteWidthTest C.width
  · refine (ae_of_all _ fun _ h ↦ (h ht).elim).and ?_
    rcases hk.lt_or_eq with hpos | hzero
    · exact (C.final_ray_of_positive_slope hl hu hpos hlim z hac hin).mono fun _ hr _ ↦
        ⟨hr.tendsto, fun h ↦ (hpos.ne' h).elim, fun _ ↦ hr⟩
    · have hsub : Tendsto (fun x ↦ C.width x / x) atTop (𝓝 0) := hzero.symm ▸ hlim
      have cap := C.convex_capacity_of_sublinear ht hl hu hsub
      have hs := tendsto_natCast_atTop_atTop (R := ℝ)
      exact (C.infinite_collisions_of_sublinear_sections cap hs (hsub.comp hs) z hac hin).mono
        fun _ he _ ↦ ⟨he.2, fun _ ↦ he.1, fun hp ↦ (hp.ne hzero).elim⟩
  · exact (C.physical_recurrence ht z hac hin).mono fun _ hr ↦
      ⟨fun _ ↦ hr, fun h ↦ (ht h).elim⟩

theorem convex_physical_escape (ht : FiniteWidthTest C.width) {a : ℝ}
    (hl : ConvexOn ℝ (Ici a) C.lower) (hu : ConcaveOn ℝ (Ici a) C.upper) (z : C.State)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hac : ν ≪ volume)
    (hin : ∀ᵐ θ ∂ν, 0 < exitLength C.D (z.val, angleVector θ)) :
    ∀ᵐ ω ∂C.physicalLaw z ν, Tendsto (C.stoppedX ω) atTop atTop ∧
      (C.FinalRayEscape ω ∨ C.InfiniteCollisionEscape ω) := by
  obtain ⟨k, hk, _, h⟩ := C.convex_tail_classification hl hu
  filter_upwards [h z ν hac hin] with ω hω
  obtain ⟨hx, hzero, hpos⟩ := hω.2 ht
  exact ⟨hx, hk.lt_or_eq.imp hpos (fun h ↦ hzero h.symm)⟩

/-- The logarithmic window for different walls with a convex tail. -/
theorem doubleLog_classification {a c d β : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hl : ConvexOn ℝ (Ici a) C.lower) (hu : ConcaveOn ℝ (Ici a) C.upper)
    (hg : ∀ᶠ x in atTop, sqrtDoubleLog c β x ≤ C.width x ∧ C.width x ≤ sqrtDoubleLog d β x)
    (z : C.State) {ν : Measure ℝ} [IsProbabilityMeasure ν] (hac : ν ≪ volume)
    (hin : ∀ᵐ θ ∂ν, 0 < exitLength C.D (z.val, angleVector θ)) :
    ∀ᵐ ω ∂C.physicalLaw z ν, (β ≤ 1/2 → C.RecurrentPath ω) ∧
      (1/2 < β → C.InfiniteCollisionEscape ω ∧ Tendsto (C.stoppedX ω) atTop atTop) := by
  have hm : Measurable C.width := (C.upperMeas.sub C.lowerMeas).div_const 2
  obtain ⟨ht, hR⟩ := widthTests_doubleLog_of_bounds hc hd hm hg
  obtain ⟨k, _, hlim, h⟩ := C.convex_tail_classification hl hu
  obtain ⟨s, hs, hw⟩ := sublinear_sections_of_infinite_resistance hm
    ((eventually_gt_atTop C.A).mono fun x hx ↦ half_pos (sub_pos.2 (C.geometry.ordered x hx))) hR
  have hk : k = 0 := tendsto_nhds_unique (hlim.comp hs) hw
  filter_upwards [h z ν hac hin] with ω hω
  refine ⟨fun hb ↦ hω.1 (fun hf ↦ hb.not_gt (ht.1 hf)), ?_⟩
  intro hb
  obtain ⟨hx, hzero, _⟩ := hω.2 (ht.2 hb)
  exact ⟨hzero hk, hx⟩

/-- Every fixed Borel target of positive Euclidean Hausdorff length is hit arbitrarily late. -/
theorem physical_frequent_of_hausdorff_pos (ht : ¬FiniteWidthTest C.width) (z : C.State)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hac : ν ≪ volume)
    (hin : ∀ᵐ θ ∂ν, 0 < exitLength C.D (z.val, angleVector θ))
    {B : Set C.State} (hB : MeasurableSet B)
    (hpos : 0 < μH[1] (Complex.equivRealProdCLM.symm '' (Subtype.val '' B))) :
    ∀ᵐ ω ∂C.physicalLaw z ν, ∀ m, ∃ n ≥ m, ω n ∈ Sum.inl '' B := by
  apply C.physical_frequent ht z hac hin hB
  exact pos_iff_ne_zero.mpr (fun hz ↦ hpos.ne' (C.null_target_hausdorff_euclidean hB hz))

end
end LambertianBilliards.TwoWallChannel

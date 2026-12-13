module

public import LambertianBilliards.DoubleLogRealizations

/-! Public statements of the two width tests and the convex-tail classification. -/

@[expose] public section
open Set Real Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
namespace LambertianBilliards.TwoWallChannel
variable (C : TwoWallChannel)

/-- The path conclusions of the general width tests (Theorem 1(i–ii)).
The two implications also apply when the walls oscillate. -/
theorem width_tests (z : C.State) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hac : ν ≪ volume) (hin : ∀ᵐ θ ∂ν, 0 < exitLength C.D (z.val, angleVector θ)) :
    ∀ᵐ ω ∂C.physicalLaw z ν,
      (¬FiniteWidthTest C.width → C.RecurrentPath ω) ∧
      (FiniteWidthResistance C.width → Tendsto (C.stoppedX ω) atTop atTop ∧
        (C.FinalRayEscape ω ∨ C.InfiniteCollisionEscape ω)) := by
  apply Filter.Eventually.and
  · by_cases h : FiniteWidthTest C.width
    · exact ae_of_all _ fun _ hn ↦ (hn h).elim
    · exact (C.physical_recurrence h z hac hin).mono fun _ hh _ ↦ hh
  · by_cases h : FiniteWidthResistance C.width
    · exact (C.physical_escape h z hac hin).mono fun _ hh _ ↦ hh
    · exact ae_of_all _ fun _ hh ↦ (h hh).elim

/-- The power walls are Lipschitz on a tail starting at any positive abscissa. -/
theorem power_tail_lipschitz {c γ b : ℝ} (hc : 0 < c) (hγ : γ < 1) (hb : 0 < b) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun x : ℝ ↦ c * x ^ γ) (Ici b) := by
  let g := fun x : ℝ ↦ c * x ^ γ
  refine ⟨⟨c * |γ| * b ^ (γ - 1), by positivity⟩, ?_⟩
  apply (convex_Ici b).lipschitzOnWith_of_nnNorm_deriv_le
  · intro x hx
    exact (differentiableAt_rpow_const_of_ne γ (hb.trans_le hx).ne').const_mul c
  · intro x hx
    change ‖deriv g x‖ ≤ c * |γ| * b ^ (γ - 1)
    have hder := (Real.hasDerivAt_rpow_const (x := x) (p := γ)
      (Or.inl (hb.trans_le hx).ne')).const_mul c
    rw [show deriv g x = _ from hder.deriv, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos hc, abs_of_pos (rpow_pos_of_pos (hb.trans_le hx) _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hb hx (sub_nonpos.2 hγ.le))
      (mul_nonneg hc.le (abs_nonneg γ))

/-- Power walls for every finite face of Corollary 3, including a point tip at zero. -/
noncomputable def powerChannel {A c γ : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hγ : γ < 1)
    (hface : 0 < A ∨ 0 ≤ γ) : TwoWallChannel := by
  let g := fun x : ℝ ↦ c * x ^ γ
  have hm : Measurable g := by dsimp [g]; fun_prop
  have hp (x : ℝ) (hx : A < x) : 0 < g x := mul_pos hc (rpow_pos_of_pos (hA.trans_lt hx) γ)
  refine ⟨A, -g, g, ?_, hm.neg, hm⟩
  by_cases hpos : 0 < A
  · obtain ⟨K, hK⟩ := power_tail_lipschitz hc hγ hpos
    exact (centeredLipschitz A g hm hp hK).geometry
  · have hexp := hface.resolve_left hpos
    have hloc {f : ℝ → ℝ} (hlip : ∀ b > (0 : ℝ), ∃ K, LipschitzOnWith K f (Ici b)) :
        LocallyLipschitzOn (Ioi A) f := by
      intro x hx
      have hx0 : 0 < x := hA.trans_lt hx
      obtain ⟨K, hK⟩ := hlip (x / 2) (by linarith)
      exact ⟨K, Ici (x / 2), mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds (by linarith)), hK⟩
    have hvar (b : ℝ) (hb : A < b) : BoundedVariationOn g (Ioc A b) := by
      have hmono : MonotoneOn g (Ici 0) := fun _ hx _ _ hxy ↦
        mul_le_mul_of_nonneg_left (rpow_le_rpow hx hxy hexp) hc.le
      have hsub : Ioc A b ⊆ Ici 0 := fun _ hx ↦ hA.trans hx.1.le
      apply (hmono.mono hsub).boundedVariationOn (C := g b)
      intro x hx
      rw [abs_of_pos (hp x hx.1)]
      exact hmono (hA.trans hx.1.le) (hA.trans hb.le) hx.2
    obtain ⟨K, hK⟩ := power_tail_lipschitz hc hγ (show 0 < A + 1 by linarith)
    refine ⟨fun x hx ↦ neg_lt_self (hp x hx), hloc ?_, hloc (fun _ ↦ power_tail_lipschitz hc hγ),
      fun b hb ↦ (LipschitzWith.id (α := ℝ)).neg.comp_boundedVariationOn (hvar b hb), hvar,
      A + 1, by linarith, K, hK.neg, hK⟩
    intro b hb
    obtain ⟨K, hK⟩ := power_tail_lipschitz hc hγ hb
    exact ⟨K, hK.neg⟩

/-- The physical left face has heights ±c A^γ, also when A = 0 (where 0^0 = 1). -/
theorem powerChannel_face {A c γ : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hγ : γ < 1)
    (hface : 0 < A ∨ 0 ≤ γ) :
    let D := powerChannel hA hc hγ hface
    D.L = -(c * A ^ γ) ∧ D.U = c * A ^ γ := by
  let D := powerChannel hA hc hγ hface
  have hu : ContinuousAt D.upper A :=
    continuousAt_const.mul (continuousAt_rpow_const A γ (hface.imp (fun h ↦ h.ne') id))
  have hl : ContinuousAt D.lower A := hu.neg
  have hb : A < A + 1 := by linarith
  exact ⟨tendsto_nhds_unique (tendsto_rightLimit_at_face hb (D.geometry.variationLower _ hb))
      hl.continuousWithinAt,
    tendsto_nhds_unique (tendsto_rightLimit_at_face hb (D.geometry.variationUpper _ hb))
      hu.continuousWithinAt⟩

/-- The domain of the power channel. At `c = 1` this is the channel
`x > A`, `|y| < x ^ γ` of Corollary 3. -/
theorem powerChannel_domain {A c γ : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hγ : γ < 1)
    (hface : 0 < A ∨ 0 ≤ γ) :
    (powerChannel hA hc hγ hface).D = {z : Plane | A < z.1 ∧ |z.2| < c * z.1 ^ γ} :=
  graphChannel_symmetric A (fun x : ℝ ↦ c * x ^ γ)

/-- Corollary 3 for every admissible power channel, obtained from the width tests of Theorem 1.
The sublinear aperture excludes a final infinite flight on the escape side. -/
theorem power_threshold_of_width_tests {A c γ : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hγ : γ < 1)
    (hface : 0 < A ∨ 0 ≤ γ)
    (z : (powerChannel hA hc hγ hface).State) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hac : ν ≪ volume) (hin : ∀ᵐ θ ∂ν, 0 < exitLength (powerChannel hA hc hγ hface).D
      (z.val, angleVector θ)) :
    let D := powerChannel hA hc hγ hface
    ∀ᵐ ω ∂D.physicalLaw z ν, (γ ≤ 1 / 2 → D.RecurrentPath ω) ∧
      (1 / 2 < γ → Tendsto (D.stoppedX ω) atTop atTop ∧ D.InfiniteCollisionEscape ω) := by
  let D := powerChannel hA hc hγ hface
  have hw : D.width = fun x : ℝ ↦ c * x ^ γ := halfWidth_symmetric _
  by_cases hr : γ ≤ 1 / 2
  · have ht : ¬FiniteWidthTest D.width := by
      rw [hw, finiteWidthTest_power hc]
      exact hr.not_gt
    exact (D.width_tests z hac hin).mono fun _ h ↦
      ⟨fun _ ↦ h.1 ht, fun hγ' ↦ (hr.not_gt hγ').elim⟩
  · have ht : FiniteWidthResistance D.width := by
      rw [hw, finiteWidthResistance_power hc]
      exact lt_of_not_ge hr
    have hlim : Tendsto (fun x ↦ D.width x / x) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hγ)).const_mul c
      rw [mul_zero] at h
      apply h.congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [hw]
      simp only [neg_sub, rpow_sub_one hx.ne']
      ring
    have hs := tendsto_natCast_atTop_atTop (R := ℝ)
    filter_upwards [D.width_tests z hac hin,
      D.ae_no_final_ray_of_sublinear_sections hs (hlim.comp hs) z hac hin] with ω h hn
    obtain ⟨hX, he⟩ := h.2 ht
    exact ⟨fun hγ' ↦ (hr hγ').elim, fun _ ↦ ⟨hX, he.resolve_left hn⟩⟩

/-- The symmetric example with walls ±(1 + √x) and a vertical tangent at the finite face. -/
noncomputable def shiftedSqrtChannel : TwoWallChannel := by
  let D := powerChannel (A := 0) (c := 1) (γ := 1 / 2) le_rfl (by norm_num)
    (by norm_num) (Or.inr (by norm_num))
  have hsqrt : D.upper = sqrt := by
    funext x
    change 1 * x ^ (1 / 2 : ℝ) = √x
    rw [one_mul, sqrt_eq_rpow]
  have shift : LipschitzWith 1 (fun y : ℝ ↦ 1 + y) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by simp
  have hg : WidthProfile 0 (fun x ↦ 1 + √x) := by
    obtain ⟨a, ha, K, _, hK⟩ := D.geometry.tail
    rw [hsqrt] at hK
    refine ⟨fun x _ ↦ by positivity, ?_, ?_, a, ha, 1 * K, shift.comp_lipschitzOnWith hK⟩
    · have h := D.geometry.localUpper
      rw [hsqrt] at h
      intro x hx
      obtain ⟨k, s, hs, hk⟩ := h hx
      exact ⟨1 * k, s, hs, shift.comp_lipschitzOnWith hk⟩
    · intro b hb
      have h := D.geometry.variationUpper b hb
      rw [hsqrt] at h
      exact shift.comp_boundedVariationOn h
  exact hg.centered (measurable_const.add continuous_sqrt.measurable)

/-- On one full-probability event each interval in the face {0} × [-1,1] is visited
at arbitrarily late collision indices and physical times. -/
theorem shiftedSqrt_recurrence (z : shiftedSqrtChannel.State) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hac : ν ≪ volume)
    (hin : ∀ᵐ θ ∂ν, 0 < exitLength shiftedSqrtChannel.D (z.val, angleVector θ)) :
    let D := shiftedSqrtChannel
    ∀ᵐ ω ∂D.physicalLaw z ν, D.RecurrentPath ω ∧
      ∀ l u : ℝ, -1 ≤ l → l < u → u ≤ 1 → ∀ (m : ℕ) (T : ℝ),
        ∃ n ≥ m, T ≤ collisionTime (D.recordedPoint ∘ ω) n ∧
          (D.recordedPoint (ω n)).1 = 0 ∧ (D.recordedPoint (ω n)).2 ∈ Ioo l u := by
  let D := shiftedSqrtChannel
  have hw : D.width = fun x ↦ 1 + √x := halfWidth_symmetric _
  have ht : ¬FiniteWidthTest D.width := by
    intro hf
    have hbound : ∀ᶠ x in atTop, 0 < D.width x ∧ D.width x ≤ 2 * x ^ (1 / 2 : ℝ) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have h := sqrt_le_sqrt hx
      rw [sqrt_one] at h
      rw [hw, ← sqrt_eq_rpow]
      exact ⟨by positivity, by dsimp; linarith⟩
    have hfin := finiteWidthTest_mono (by fun_prop) hbound hf
    exact (lt_irrefl (1 / 2 : ℝ)) ((finiteWidthTest_power (by norm_num : (0 : ℝ) < 2)).1 hfin)
  have hu : Tendsto D.upper (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h : Continuous (fun x : ℝ ↦ 1 + √x) := continuous_const.add continuous_sqrt
    change Tendsto (fun x : ℝ ↦ 1 + √x) (𝓝[>] 0) (𝓝 1)
    have h₀ : Tendsto (fun x : ℝ ↦ 1 + √x) (𝓝[>] 0) (𝓝 (1 + √(0 : ℝ))) :=
      h.continuousWithinAt
    rwa [sqrt_zero, add_zero] at h₀
  have hl : Tendsto D.lower (𝓝[>] (0 : ℝ)) (𝓝 (-1)) := hu.neg
  have hL : D.L = -1 := tendsto_nhds_unique
    (tendsto_rightLimit_at_face (b := 1) zero_lt_one (D.geometry.variationLower 1 zero_lt_one)) hl
  have hU : D.U = 1 := tendsto_nhds_unique
    (tendsto_rightLimit_at_face (b := 1) zero_lt_one (D.geometry.variationUpper 1 zero_lt_one)) hu
  filter_upwards [D.physical_recurrence ht z hac hin] with ω hr
  exact ⟨hr, fun l u hl hlu hu ↦ hr.2.2.2.2.2 l u (hL ▸ hl) hlu (hU ▸ hu)⟩

/-- The recurrent half of the double-logarithmic refinement holds for arbitrary
two-wall realizations, including tails which are not convex. -/
theorem doubleLog_recurrence {c d β : ℝ} (hc : 0 < c) (hd : 0 < d) (hβ : β ≤ 1 / 2)
    (hg : ∀ᶠ x in atTop, sqrtDoubleLog c β x ≤ C.width x ∧ C.width x ≤ sqrtDoubleLog d β x)
    (z : C.State) {ν : Measure ℝ} [IsProbabilityMeasure ν] (hac : ν ≪ volume)
    (hin : ∀ᵐ θ ∂ν, 0 < exitLength C.D (z.val, angleVector θ)) :
    ∀ᵐ ω ∂C.physicalLaw z ν, C.RecurrentPath ω := by
  have hm : Measurable C.width := (C.upperMeas.sub C.lowerMeas).div_const 2
  have ht := (widthTests_doubleLog_of_bounds hc hd hm hg).1
  exact C.physical_recurrence (fun h ↦ hβ.not_gt (ht.1 h)) z hac hin

/-- At a point face the full collision positions enter every neighborhood of the tip
arbitrarily late. This is a deterministic consequence of the recurrent path statement. -/
theorem RecurrentPath.approaches_tip {ω : ℕ → FlightState C.D} (hr : C.RecurrentPath ω)
    (htip : C.L = C.U) {V : Set Plane} (hV : V ∈ 𝓝 (C.A, C.L)) :
    ∃ᶠ n in atTop, C.recordedPoint (ω n) ∈ V := by
  have hb : C.A < C.A+1 := lt_add_of_pos_right _ zero_lt_one
  have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[>] C.A) (𝓝 C.A) := nhdsWithin_le_nhds
  have hl := hid.prodMk_nhds (tendsto_rightLimit_at_face hb (C.geometry.variationLower _ hb))
  have hu := hid.prodMk_nhds (tendsto_rightLimit_at_face hb (C.geometry.variationUpper _ hb))
  have hU : V ∈ 𝓝 (C.A,C.U) := htip ▸ hV
  have hnear : {x : ℝ | (x,C.lower x) ∈ V ∧ (x,C.upper x) ∈ V} ∈ 𝓝[>] C.A :=
    inter_mem (show (fun x ↦ (x,C.lower x)) ⁻¹' V ∈ 𝓝[>] C.A from hl hV)
      (show (fun x ↦ (x,C.upper x)) ⁻¹' V ∈ 𝓝[>] C.A from hu hU)
  obtain ⟨δ,hδ,neighborhood⟩ := Metric.mem_nhdsWithin_iff.1 hnear
  have near := hr.2.2.1.2.1 δ hδ
  apply frequently_atTop.2
  intro m
  obtain ⟨n,hn,hx⟩ := frequently_atTop.1 near (m+1)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  obtain ⟨w,hw,he⟩ := hr.1 k
  have hA := C.regular_away_from_tip htip hw
  change (C.recordedPoint (ω (k+1))).1 < C.A+δ at hx
  rw [he] at hx
  change w.val.1 < C.A+δ at hx
  have hd : w.val.1 ∈ Metric.ball C.A δ := by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.2 hA.le)]; linarith
  have hBoth := neighborhood ⟨hd,hA⟩
  refine ⟨k+1,by omega,?_⟩
  rw [he]; change w.val ∈ V
  have side := (C.wall_boundary (x := w.val.1) (y := w.val.2) hA).1 w.property
  rcases side with h | h
  · exact (show (w.val.1,C.lower w.val.1) = w.val by ext <;> simp [h]) ▸ hBoth.1
  · exact (show (w.val.1,C.upper w.val.1) = w.val by ext <;> simp [h]) ▸ hBoth.2

/-- The upper walls of the point-face and segment-face square-root examples both
have slope tending to positive infinity at the left end. -/
theorem sqrt_wall_slopes_at_zero :
    Tendsto (deriv sqrt) (𝓝[>] (0 : ℝ)) atTop ∧
      Tendsto (deriv (fun x : ℝ ↦ 1 + sqrt x)) (𝓝[>] (0 : ℝ)) atTop := by
  have hden : Tendsto (fun x : ℝ ↦ 2 * sqrt x) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : Continuous (fun x : ℝ ↦ 2 * sqrt x) := by fun_prop
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact mul_pos (by norm_num : (0 : ℝ) < 2) (sqrt_pos.2 hx)
  have hinv := tendsto_inv_nhdsGT_zero.comp hden
  constructor <;> apply hinv.congr' <;> filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))]
    with x hx
  · simpa only [Function.comp_apply, one_div] using (hasDerivAt_sqrt (ne_of_gt hx)).deriv.symm
  · simpa only [Function.comp_apply, one_div, zero_add, Pi.add_def] using
      (((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_sqrt (ne_of_gt hx))).deriv.symm)

end LambertianBilliards.TwoWallChannel

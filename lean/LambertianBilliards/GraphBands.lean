module

public import LambertianBilliards.GraphArclength
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable

/-! Finite arclength on initial bands, allowing unbounded derivatives at the finite end. -/

@[expose] public section
open Set Real MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology

namespace LambertianBilliards

theorem integrableOn_wall_deriv {A b : ℝ} {f : ℝ → ℝ} (hab : A < b)
    (hf : BoundedVariationOn f (Ioc A b)) : IntegrableOn (deriv f) (Ioc A b) := by
  classical
  let F := Function.update f A (Function.rightLim f A)
  have hsame {t : ℝ} (h : A < t) : F t = f t := Function.update_of_ne h.ne' _ _
  have hlim : ContinuousWithinAt F (Ici A) A := by
    apply continuousWithinAt_Ioi_iff_Ici.1
    change Tendsto F (𝓝[>] A) (𝓝 (F A))
    rw [show F A = Function.rightLim f A by simp [F]]
    exact (tendsto_rightLimit_at_face hab hf).congr' (by
      filter_upwards [self_mem_nhdsWithin] with t ht; exact (hsame ht).symm)
  have hvar : BoundedVariationOn F (uIcc A b) := by
    change eVariationOn F (uIcc A b) ≠ ⊤
    rw [uIcc_of_le hab.le, ← eVariationOn.eVariationOn_Ioc_eq_Icc_of_continuousWithinAt hlim,
      eVariationOn.congr (s := Ioc A b) (g := f) (fun t ht ↦ hsame ht.1)]
    exact hf
  obtain ⟨p, q, hp, hq, hF⟩ := hvar.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn
  have hint := (hp.intervalIntegrable_deriv.sub hq.intervalIntegrable_deriv).1
  apply hint.congr
  apply (ae_restrict_iff' measurableSet_Ioc).2
  filter_upwards [hp.ae_differentiableWithinAt_of_mem, hq.ae_differentiableWithinAt_of_mem,
    (show ∀ᵐ t : ℝ, t ≠ b by simp [ae_iff])] with t hp' hq' hne ht
  have hbt := lt_of_le_of_ne ht.2 hne
  have hnh : uIcc A b ∈ 𝓝 t := uIcc_of_le hab.le ▸ Icc_mem_nhds ht.1 hbt
  have hpD := (hp' (mem_of_mem_nhds hnh)).differentiableAt hnh
  have hqD := (hq' (mem_of_mem_nhds hnh)).differentiableAt hnh
  have he : F =ᶠ[𝓝 t] f := by
    filter_upwards [Ioi_mem_nhds ht.1] with y hy; exact hsame hy
  rw [← he.deriv_eq, hF, deriv_sub hpD hqD]

theorem integrableOn_wall_speed {A b : ℝ} {f : ℝ → ℝ} (hab : A < b)
    (hf : BoundedVariationOn f (Ioc A b)) : IntegrableOn (arcFactor f) (Ioc A b) := by
  have hone : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc A b) := integrableOn_const (by simp)
  apply (hone.add (integrableOn_wall_deriv hab hf).abs).mono'
  · unfold arcFactor; fun_prop
  · apply ae_of_all; intro x
    rw [Real.norm_eq_abs, abs_of_pos (arcFactor_pos f x)]
    change √(1 + deriv f x ^ 2) ≤ 1 + |deriv f x|
    apply (sqrt_le_iff).2
    exact ⟨by positivity, by nlinarith [sq_abs (deriv f x), abs_nonneg (deriv f x)]⟩

namespace TwoWallChannel
variable (C : TwoWallChannel)

theorem length_set_integral (E : Set C.State) (hE : MeasurableSet E)
    {f : C.State → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z in E, f z ∂C.length) = ∑' i : Face,
      ∫⁻ x in (C.patch i).domain ∩ C.node i ⁻¹' E,
        ENNReal.ofReal ((C.patch i).speed x) * f (C.node i x) := by
  rw [← lintegral_indicator hE, C.length_integral (hf.indicator hE)]
  apply tsum_congr; intro i
  let V := C.node i ⁻¹' E
  have hV : MeasurableSet V := C.node_meas i hE
  rw [inter_comm, ← Measure.restrict_restrict hV, ← lintegral_indicator hV]
  apply lintegral_congr; intro x
  by_cases h : C.node i x ∈ E
  · rw [indicator_of_mem h, indicator_of_mem (show x ∈ V from h)]
  · rw [indicator_of_notMem h, indicator_of_notMem (show x ∉ V from h), mul_zero]

theorem band_finite (R : ℝ) : C.length {z | z.val.1 ≤ R} ≠ ⊤ := by
  let b := max R (C.A + 1)
  have hb : C.A < b := (lt_add_of_pos_right _ zero_lt_one).trans_le (le_max_right ..)
  let E := {z : C.State | z.val.1 ≤ R}
  have hE : MeasurableSet E := measurableSet_le (measurable_fst.comp measurable_subtypeVal)
    measurable_const
  rw [← lintegral_indicator_one hE, lintegral_indicator hE]
  change (∫⁻ _ in E, (1 : ℝ≥0∞) ∂C.length) ≠ ⊤
  rw [C.length_set_integral E hE (f := fun _ ↦ 1) measurable_const, tsum_fintype]
  apply ne_of_lt
  apply ENNReal.sum_lt_top.2
  intro i _
  simp only [mul_one]
  have wall (f : ℝ → ℝ) (hv : BoundedVariationOn f (Ioc C.A b))
      (j : Face) (hdom : ∀ x ∈ (C.patch j).domain, C.A < x)
      (hcoord : ∀ x, ((C.patch j).point x).1 = x)
      (hspeed : ∀ x, (C.patch j).speed x = arcFactor f x) :
      (∫⁻ x in (C.patch j).domain ∩ C.node j ⁻¹' E,
        ENNReal.ofReal ((C.patch j).speed x)) < ⊤ := by
    have sub : (C.patch j).domain ∩ C.node j ⁻¹' E ⊆ Ioc C.A b := by
      intro x hx
      have hh : (C.node j x).val.1 ≤ R := hx.2
      rw [C.node_val j hx.1, hcoord] at hh
      exact ⟨hdom x hx.1, hh.trans (le_max_left ..)⟩
    simp_rw [hspeed]
    have hi := integrableOn_wall_speed hb hv
    exact (lintegral_mono_set sub).trans_lt
      (((lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable
        (ae_of_all _ fun x ↦ (arcFactor_pos f x).le)).2 hi).lt_top)
  cases i with
  | upper =>
    exact wall C.upper (C.geometry.variationUpper b hb) .upper (fun _ hx ↦ hx.1)
      (fun _ ↦ rfl) (fun _ ↦ by simp [patch, upperGraphPatch, graphArc, FlightArc.speed, vecLen, arcFactor])
  | lower =>
    exact wall C.lower (C.geometry.variationLower b hb) .lower (fun _ hx ↦ hx.1)
      (fun _ ↦ rfl) (fun _ ↦ by simp [patch, lowerGraphPatch, graphArc, FlightArc.speed, vecLen, arcFactor])
  | left =>
    apply lt_of_le_of_lt (lintegral_mono_set inter_subset_left)
    simp [patch, leftPatch, FlightArc.speed, vecLen, Real.volume_Ioo]

instance : SigmaFinite C.length := by
  refine ⟨⟨⟨fun n : ℕ ↦ {z : C.State | z.val.1 ≤ (n : ℝ)}, fun _ ↦ trivial,
    fun n ↦ (C.band_finite n).lt_top, ?_⟩⟩⟩
  exact eq_univ_of_forall (fun z ↦ mem_iUnion.2 (exists_nat_ge z.val.1))

end TwoWallChannel
end LambertianBilliards

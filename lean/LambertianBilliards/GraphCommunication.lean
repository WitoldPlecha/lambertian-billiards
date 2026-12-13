module

public import LambertianBilliards.GraphBalance
public import LambertianBilliards.GraphChordFlux
public import Mathlib.Topology.LocallyConstant.Basic

/-! Communication across the two walls in every connected interval of abscissae. -/

@[expose] public section
open Set Real Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace LambertianBilliards

/-- Local almost-everywhere constants agree on overlapping open windows of a connected band. -/
theorem glue_band_constants {I : Set ℝ} (hI : IsPreconnected I) (hne : I.Nonempty)
    {f g : ℝ → ℝ} (h : ∀ x ∈ I, ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ ∃ c : ℝ,
      ∀ᵐ y ∂volume, y ∈ U → f y = c ∧ g y = c) :
    ∃ c : ℝ, ∀ᵐ y ∂volume, y ∈ I → f y = c ∧ g y = c := by
  choose U ho hx c he using fun x : I ↦ h x x.property
  have same (x y : I) (hy : (y : ℝ) ∈ U x) : c y = c x := by
    have hpos := ((ho x).inter (ho y)).measure_pos (μ := volume) ⟨y.val, hy, hx y⟩
    obtain ⟨z, hz, hz'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne'
      ((ae_restrict_iff' ((ho x).inter (ho y)).measurableSet).2 (by
        filter_upwards [he x, he y] with z h₁ h₂ hmem
        exact show f z = c x ∧ f z = c y from ⟨(h₁ hmem.1).1, (h₂ hmem.2).1⟩))
    exact hz'.2.symm.trans hz'.1
  have hc : IsLocallyConstant c := (IsLocallyConstant.iff_eventually_eq _).2 fun x ↦ by
    filter_upwards [((ho x).preimage continuous_subtypeVal).mem_nhds (hx x)] with y hy
    exact same x y hy
  let : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.1 hI
  let x₀ : I := ⟨hne.choose, hne.choose_spec⟩
  refine ⟨c x₀, ?_⟩
  apply ae_iff.2
  apply measure_null_of_locally_null
  intro y hy
  have hyI : y ∈ I := by by_contra hh; exact hy (fun h' ↦ (hh h').elim)
  let z : I := ⟨y, hyI⟩
  let E := {t | ¬(t ∈ I → f t = c x₀ ∧ g t = c x₀)}
  refine ⟨U z ∩ E, inter_mem (mem_nhdsWithin_of_mem_nhds ((ho z).mem_nhds (hx z)))
    self_mem_nhdsWithin, ?_⟩
  apply measure_eq_zero_iff_ae_notMem.2
  filter_upwards [he z] with t ht ⟨hu, hbad⟩
  exact hbad (fun _ ↦ (hc.apply_eq_of_preconnectedSpace z x₀) ▸ ht hu)

namespace TwoWallChannel
noncomputable section
variable (C : TwoWallChannel)

theorem visible_neighborhood {x : ℝ} (hx : C.A < x) :
    ∃ V : Set ℝ, IsOpen V ∧ x ∈ V ∧ V ⊆ Ioi C.A ∧
      ∀ s ∈ V, ∀ t ∈ V, 0 < patchInteraction (C.patch .upper) (C.patch .lower) s t := by
  obtain ⟨K, U, hU, hlu⟩ := C.geometry.localLower hx
  obtain ⟨K', U', hU', huu⟩ := C.geometry.localUpper hx
  rw [nhdsWithin_eq_nhds.mpr (Ioi_mem_nhds hx)] at hU hU'
  let M := max K K'
  have hl := C.geometry.localLower.continuousOn.continuousAt (Ioi_mem_nhds hx)
  have hu := C.geometry.localUpper.continuousOn.continuousAt (Ioi_mem_nhds hx)
  have hgap : ∀ᶠ p : Plane in 𝓝 (x,x), (M : ℝ) * |p.2 - p.1| < C.upper p.1 - C.lower p.2 := by
    apply ContinuousAt.eventually_lt (by fun_prop)
      ((hu.comp continuousAt_fst).sub (hl.comp continuousAt_snd))
    simpa using sub_pos.2 (C.geometry.ordered x hx)
  rw [nhds_prod_eq] at hgap
  obtain ⟨V, hV, W, hW, hsub⟩ := Filter.mem_prod_iff.1 hgap
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.1
    (inter_mem (Ioi_mem_nhds hx) (inter_mem hU (inter_mem hU' (inter_mem hV hW))))
  let B := Metric.ball x r
  have hlB : LipschitzOnWith M C.lower B :=
    (hlu.weaken (le_max_left _ _)).mono (fun y hy ↦ (hrsub hy).2.1)
  have huB : LipschitzOnWith M C.upper B :=
    (huu.weaken (le_max_right _ _)).mono (fun y hy ↦ (hrsub hy).2.2.1)
  refine ⟨B, Metric.isOpen_ball, Metric.mem_ball_self hr, fun y hy ↦ (hrsub hy).1, ?_⟩
  intro s hs t ht
  have hg := hsub (show (s,t) ∈ V ×ˢ W from ⟨(hrsub hs).2.2.2.1, (hrsub ht).2.2.2.2⟩)
  change (M : ℝ) * |t - s| < C.upper s - C.lower t at hg
  have hvis := clearChord_lipschitz_graphs (convex_ball x r) hlB huB hs ht
    (hrsub hs).1 (hrsub ht).1 hg
  have gap (d : ℝ) (hm : |d| ≤ M) : 0 < C.upper s - C.lower t + (t-s)*d := by
    have h := mul_le_mul_of_nonneg_left hm (abs_nonneg (t-s))
    rw [← abs_mul, mul_comm |t-s|] at h
    linarith [(abs_le.1 h).1]
  have h₁ := gap _ (show |deriv C.upper s| ≤ M by
    simpa only [norm_eq_abs] using norm_deriv_le_of_lipschitzOn (Metric.isOpen_ball.mem_nhds hs) huB)
  have h₂ := gap _ (show |deriv C.lower t| ≤ M by
    simpa only [norm_eq_abs] using norm_deriv_le_of_lipschitzOn (Metric.isOpen_ball.mem_nhds ht) hlB)
  change 0 < patchInteraction (upperGraphPatch _ _ _ C.upperMeas)
    (lowerGraphPatch _ _ _ C.lowerMeas) s t
  rw [opposite_patchInteraction C.lowerMeas C.upperMeas hvis h₁.le h₂.le]
  apply ENNReal.ofReal_pos.2
  unfold oppositeChordDensity
  have hH : 0 < C.upper s - C.lower t :=
    lt_of_le_of_lt (mul_nonneg M.coe_nonneg (abs_nonneg _)) hg
  exact div_pos (mul_pos h₁ h₂) (by positivity)

theorem sides_constant {I : Set ℝ} (ho : IsOpen I) (hI : IsPreconnected I) (hne : I.Nonempty)
    (hsub : I ⊆ Ioi C.A) {q : C.State → ℝ}
    (he : ∀ᵐ s ∂volume.restrict (C.patch .upper).domain,
      ∀ᵐ t ∂volume.restrict (C.patch .lower).domain, s ∈ I → t ∈ I →
        0 < patchInteraction (C.patch .upper) (C.patch .lower) s t →
        q (C.node .upper s) = q (C.node .lower t)) :
    ∃ c : ℝ, ∀ᵐ s ∂volume, s ∈ I →
      q (C.node .upper s) = c ∧ q (C.node .lower s) = c := by
  apply glue_band_constants hI hne
  intro x hx
  obtain ⟨V,hV,hxV,hVA,hpos⟩ := C.visible_neighborhood (hsub hx)
  let U := I ∩ V
  have hU : IsOpen U := ho.inter hV
  have hxU : x ∈ U := ⟨hx,hxV⟩
  have good : ∀ᵐ s ∂volume, s ∈ U → ∀ᵐ t ∂volume, t ∈ U →
      q (C.node .upper s) = q (C.node .lower t) := by
    filter_upwards [(ae_restrict_iff' (C.patch .upper).domainMeas).1 he,
      ae_differentiable_on_graph_tail C.geometry.variationUpper] with s hs hd hsU
    have hsr : s ∈ (C.patch .upper).domain := ⟨hsub hsU.1, hd (hsub hsU.1)⟩
    filter_upwards [(ae_restrict_iff' (C.patch .lower).domainMeas).1 (hs hsr),
      ae_differentiable_on_graph_tail C.geometry.variationLower] with t ht hd' htU
    exact ht ⟨hsub htU.1, hd' (hsub htU.1)⟩ hsU.1 htU.1 (hpos s hsU.2 t htU.2)
  have pick {p : ℝ → Prop} (hh : ∀ᵐ s ∂volume, s ∈ U → p s) : ∃ s ∈ U, p s :=
    Measure.exists_mem_of_measure_ne_zero_of_ae (hU.measure_pos (μ := volume) ⟨x,hxU⟩).ne'
      ((ae_restrict_iff' hU.measurableSet).2 hh)
  obtain ⟨s₀, _, h₀⟩ := pick good
  refine ⟨U,hU,hxU,q (C.node .upper s₀),?_⟩
  filter_upwards [good,h₀] with s hs h₀s hsU
  obtain ⟨t, _, h₁, h₂⟩ := pick (p := fun t ↦ q (C.node .upper s) = q (C.node .lower t) ∧
      q (C.node .upper s₀) = q (C.node .lower t)) (by
    filter_upwards [hs hsU,h₀] with t ht ht' htU; exact ⟨ht htU, ht' htU⟩)
  exact ⟨h₁.trans h₂.symm, (h₀s hsU).symm⟩

end
end TwoWallChannel
end LambertianBilliards

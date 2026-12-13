module

public import LambertianBilliards.GraphBoundary
public import LambertianBilliards.AngularNull
public import Mathlib.Analysis.BoundedVariation
public import Mathlib.Analysis.Complex.Norm

/-! Arclength of the full boundary and absolute continuity of finite landings. -/

@[expose] public section
open Set Real Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace LambertianBilliards

/-- Euclidean polygonal length of a graph, with the complex plane carrying its usual norm. -/
noncomputable def graphArcLength (f : ℝ → ℝ) (s : Set ℝ) : ℝ≥0∞ :=
  eVariationOn (fun x ↦ (⟨x, f x⟩ : ℂ)) s

/-- Vertical variation is at most graph length; horizontal travel contributes at most b - A. -/
theorem graphArcLength_bounds (f : ℝ → ℝ) (A b : ℝ) :
    eVariationOn f (Ioc A b) ≤ graphArcLength f (Ioc A b) ∧
    graphArcLength f (Ioc A b) ≤ ENNReal.ofReal (b - A) + eVariationOn f (Ioc A b) := by
  let P := fun x : ℝ ↦ (⟨x, f x⟩ : ℂ)
  have vertical (x y : ℝ) : edist (f x) (f y) ≤ edist (P x) (P y) := by
    rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal (Complex.abs_im_le_norm (P x - P y))
  have chord (x y : ℝ) : edist (P x) (P y) ≤ edist x y + edist (f x) (f y) := by
    simp only [edist_dist]
    rw [← ENNReal.ofReal_add dist_nonneg dist_nonneg, Real.dist_eq, Real.dist_eq, dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal (Complex.norm_le_abs_re_add_abs_im (P x - P y))
  constructor
  · apply iSup_le
    rintro ⟨n, u, hu, hs⟩
    exact (Finset.sum_le_sum fun i _ ↦ vertical (u (i + 1)) (u i)).trans
      (eVariationOn.sum_le (f := P) hu hs)
  · apply iSup_le
    rintro ⟨n, u, hu, hs⟩
    have hx := eVariationOn.sum_le (f := id) (n := n) hu
      (fun i ↦ Ioc_subset_Icc_self (hs i))
    rw [eVariationOn_id_Icc] at hx
    calc
      _ ≤ ∑ i ∈ Finset.range n,
          (edist (u (i + 1)) (u i) + edist (f (u (i + 1))) (f (u i))) :=
        Finset.sum_le_sum fun i _ ↦ chord (u (i + 1)) (u i)
      _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        exact add_le_add hx (eVariationOn.sum_le hu hs)

theorem graphArcLength_lt_top_iff (f : ℝ → ℝ) (A b : ℝ) :
    graphArcLength f (Ioc A b) < ⊤ ↔ BoundedVariationOn f (Ioc A b) := by
  obtain ⟨hl, hu⟩ := graphArcLength_bounds f A b
  exact ⟨fun h ↦ (hl.trans_lt h).ne, fun h ↦ hu.trans_lt
    (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, lt_top_iff_ne_top.mpr h⟩)⟩

theorem ae_differentiable_on_graph_tail {A : ℝ} {f : ℝ → ℝ}
    (hv : ∀ b > A, BoundedVariationOn f (Ioc A b)) :
    ∀ᵐ x ∂volume, A < x → DifferentiableAt ℝ f x := by
  have h (p q : ℚ) : ∀ᵐ x ∂volume, A < p → (p : ℝ) < q → x ∈ Icc (p : ℝ) q →
      DifferentiableAt ℝ f x := by
    by_cases hh : A < p ∧ (p : ℝ) < q
    · have hvar : BoundedVariationOn f (uIcc (p : ℝ) q) := (hv q (hh.1.trans hh.2)).mono
        (by rw [uIcc_of_le hh.2.le]; exact fun x hx ↦ ⟨hh.1.trans_le hx.1, hx.2⟩)
      filter_upwards [hvar.ae_differentiableAt_of_mem_uIcc] with x hx _ _ hx'
      exact hx (by rwa [uIcc_of_le hh.2.le])
    · exact ae_of_all _ fun _ hp hq _ ↦ (hh ⟨hp, hq⟩).elim
  filter_upwards [ae_all_iff.2 (fun p ↦ ae_all_iff.2 (h p))] with x hx hA
  obtain ⟨p, hp, hp'⟩ := exists_rat_btwn hA
  obtain ⟨q, hq⟩ := exists_rat_gt x
  exact hx p q hp (hp'.trans hq) ⟨hp'.le, hq.le⟩

theorem graph_null_image {A : ℝ} {f : ℝ → ℝ} (h : LocallyLipschitzOn (Ioi A) f)
    {B : Set ℝ} (hB : volume B = 0) (hs : B ⊆ Ioi A) :
    μH[1] ((fun x ↦ (x, f x)) '' B) = 0 := by
  apply hausdorff_one_image_null _ (by simpa only [hausdorffMeasure_real] using hB)
  intro x hx
  obtain ⟨K, U, hU, hK⟩ := (h.mono hs) hx
  exact ⟨max 1 K, U, hU, LipschitzWith.id.lipschitzOnWith.prodMk hK⟩

namespace TwoWallChannel
noncomputable section
variable (C : TwoWallChannel)

def length : Measure C.State := Measure.sum fun i : Face ↦
  (((volume.restrict (C.patch i).domain).withDensity fun x ↦
    ENNReal.ofReal ((C.patch i).speed x)).map (C.node i))

instance : SFinite C.length := by unfold length; infer_instance

theorem length_integral {f : C.State → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂C.length) = ∑' i : Face, ∫⁻ x in (C.patch i).domain,
      ENNReal.ofReal ((C.patch i).speed x) * f (C.node i x) := by
  rw [length,lintegral_sum_measure]
  apply tsum_congr
  intro i
  rw [lintegral_map hf (C.node_meas i),lintegral_withDensity_eq_lintegral_mul₀]
  · rfl
  · apply Measurable.aemeasurable
    have h := (C.patch i).tangentMeas
    unfold FlightArc.speed vecLen; fun_prop
  · exact (hf.comp (C.node_meas i)).aemeasurable

theorem length_null_iff {E : Set C.State} (hE : MeasurableSet E) : C.length E = 0 ↔
    ∀ i : Face, ∀ᵐ x ∂volume.restrict (C.patch i).domain, C.node i x ∉ E := by
  rw [length,Measure.sum_apply _ hE,tsum_eq_zero_iff]
  apply forall_congr'; intro i
  rw [Measure.map_apply (C.node_meas i) hE,measure_eq_zero_iff_ae_notMem,
    ae_withDensity_iff (show Measurable (fun x ↦ ENNReal.ofReal ((C.patch i).speed x)) by
      have ht := (C.patch i).tangentMeas; unfold FlightArc.speed vecLen; fun_prop)]
  constructor
  · intro h
    filter_upwards [h,ae_restrict_mem (μ := volume) (C.patch i).domainMeas] with x hx hd
    exact hx (ENNReal.ofReal_pos.2 ((C.patch i).speed_pos hd)).ne'
  · intro h; exact h.mono fun x hx _ ↦ hx

theorem length_ae {p : C.State → Prop} (hp : MeasurableSet {z | p z}) :
    (∀ᵐ z ∂C.length, p z) ↔ ∀ i : Face, ∀ᵐ x ∂volume.restrict (C.patch i).domain,
      p (C.node i x) := by
  rw [ae_iff]
  change (C.length {z | p z}ᶜ = 0) ↔ _
  simpa only [mem_compl_iff,mem_ofPred_eq,not_not] using C.length_null_iff hp.compl

theorem null_target_hausdorff {B : Set C.State} (hB : MeasurableSet B) (hz : C.length B = 0) :
    μH[1] (Subtype.val '' B) = 0 := by
  let E := Subtype.val '' B
  let T (i : Face) := (C.patch i).domain ∩ C.node i ⁻¹' B
  have hT (i) : volume (T i) = 0 := by
    have h := (C.length_null_iff hB).1 hz i
    change ∀ᵐ x ∂volume.restrict (C.patch i).domain, x ∉ C.node i ⁻¹' B at h
    rw [← measure_eq_zero_iff_ae_notMem (s := C.node i ⁻¹' B),
      Measure.restrict_apply (C.node_meas i hB), inter_comm] at h
    exact h
  have wall (f : ℝ → ℝ) (hv : ∀ b > C.A, BoundedVariationOn f (Ioc C.A b))
      (hLip : LocallyLipschitzOn (Ioi C.A) f) (i : Face)
      (hdom : (C.patch i).domain = Ioi C.A ∩ {x | DifferentiableAt ℝ f x})
      (hpoint : ∀ x, (C.patch i).point x = (x, f x)) :
      μH[1] ((fun x ↦ (x, f x)) '' {x | C.A < x ∧ (x, f x) ∈ E}) = 0 := by
    apply graph_null_image (B := {x | C.A < x ∧ (x, f x) ∈ E}) hLip _ (fun _ hx ↦ hx.1)
    apply measure_eq_zero_iff_ae_notMem.2
    filter_upwards [ae_differentiable_on_graph_tail hv,
      measure_eq_zero_iff_ae_notMem.1 (hT i)] with x hd hn hx
    have hreg : x ∈ (C.patch i).domain := hdom ▸ ⟨hx.1, hd hx.1⟩
    obtain ⟨z, hz', he⟩ := hx.2
    have he' : C.node i x = z := Subtype.ext ((C.node_val i hreg).trans ((hpoint x).trans he.symm))
    exact hn ⟨hreg, show C.node i x ∈ B from he' ▸ hz'⟩
  have hup := wall C.upper C.geometry.variationUpper C.geometry.localUpper .upper rfl (fun _ ↦ rfl)
  have hlo := wall C.lower C.geometry.variationLower C.geometry.localLower .lower rfl (fun _ ↦ rfl)
  let F := {y : ℝ | (C.A, y) ∈ E}
  have hleft : volume F = 0 := by
    apply measure_eq_zero_iff_ae_notMem.2
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hT .left),
      (show ∀ᵐ y : ℝ, y ≠ C.L by simp [ae_iff]), (show ∀ᵐ y : ℝ, y ≠ C.U by simp [ae_iff])] with y hn hL hU hy
    obtain ⟨z, hz', he⟩ := hy
    have hface := C.geometry.left_face.1 (he ▸ z.property)
    have hy' : y ∈ (C.patch .left).domain := ⟨lt_of_le_of_ne hface.1 hL.symm,
      lt_of_le_of_ne hface.2 hU⟩
    have he' : C.node .left y = z := Subtype.ext ((C.node_val .left hy').trans he.symm)
    exact hn ⟨hy', show C.node .left y ∈ B from he' ▸ hz'⟩
  have hface := hausdorff_one_image_null
    ((LipschitzWith.prodMk_left C.A).locallyLipschitz.locallyLipschitzOn (s := F))
    (by simpa only [hausdorffMeasure_real] using hleft)
  apply measure_mono_null _ (measure_union_null (measure_union_null hup hlo) hface)
  rintro _ ⟨z, hz', rfl⟩
  rcases (C.abscissa_ge z).eq_or_lt with hx | hx
  · exact Or.inr ⟨z.val.2, ⟨z, hz', Prod.ext hx.symm rfl⟩, Prod.ext hx rfl⟩
  · rcases (C.wall_boundary hx).1 z.property with h | h
    · exact Or.inl (Or.inr ⟨z.val.1, ⟨hx, z, hz', Prod.ext rfl h⟩, Prod.ext rfl h.symm⟩)
    · exact Or.inl (Or.inl ⟨z.val.1, ⟨hx, z, hz', Prod.ext rfl h⟩, Prod.ext rfl h.symm⟩)

/-- An arclength-null boundary target is Hausdorff-null also in the Euclidean plane. -/
theorem null_target_hausdorff_euclidean {B : Set C.State} (hB : MeasurableSet B)
    (hz : C.length B = 0) :
    μH[1] (Complex.equivRealProdCLM.symm '' (Subtype.val '' B)) = 0 :=
  hausdorff_one_image_null
    (Complex.equivRealProdCLM.symm.toContinuousLinearMap.lipschitzWith.locallyLipschitz
      |>.locallyLipschitzOn)
    (C.null_target_hausdorff hB hz)

theorem direction_frame (z : C.State) : ∃ v : Plane, ∃ k : ℝ, k ^ 2 = 1 ∧ 0 < vecLen v ∧
    ∀ θ, graphDirection C.A C.lower C.upper (z, θ) = frameDir v k θ := by
  by_cases h : z.val.1 = C.A
  · exact ⟨(0,1), 1, by norm_num, vecLen_pos (by simp), fun θ ↦ by simp [graphDirection, h]⟩
  · by_cases h' : z.val.2 = C.upper z.val.1
    · exact ⟨(1, deriv C.upper z.val.1), 1, by norm_num, vecLen_pos (by simp),
        fun θ ↦ by simp [graphDirection, h, h']⟩
    · exact ⟨(1, deriv C.lower z.val.1), -1, by norm_num, vecLen_pos (by simp),
        fun θ ↦ by simp [graphDirection, h, h']⟩

theorem row_ac (z : C.State) : C.P z ≪ C.length := by
  apply Measure.AbsolutelyContinuous.mk
  intro B hB hnull
  obtain ⟨v, k, hk, hv, he⟩ := C.direction_frame z
  have hn := ae_finite_endpoint_avoids_null (D := C.D) z.val v hk hv
    (C.null_target_hausdorff hB hnull) lambert_ac
  have hm : Measurable (fun θ ↦ boundaryStep C.geometry.open_channel
      (graphDirection C.A C.lower C.upper) (z, θ)) :=
    (measurable_boundaryStep _ (measurable_graphDirection C.upperMeas)).comp measurable_prodMk_left
  rw [P, graphFiniteKernel, finiteFlightKernel_row, Measure.map_apply hm hB,
    Measure.restrict_apply (hm hB), Kernel.const_apply]
  apply measure_eq_zero_iff_ae_notMem.2
  filter_upwards [hn, ae_lambert_inward] with θ hθ hi hbad
  obtain ⟨hmem, hfin⟩ := hbad
  change exitLength _ (z.val, graphDirection _ _ _ (z, θ)) ∈ Ioo 0 ⊤ at hfin
  rw [he] at hfin
  apply hθ hi hfin
  exact ⟨_, hmem, by change rayEndpoint _ (z.val, graphDirection _ _ _ (z, θ)) = _; rw [he]⟩

theorem ae_in_patches (z : C.State) : ∀ᵐ w ∂C.P z, w ∈ ⋃ i, C.patchSet i := by
  apply (C.row_ac z).ae_le
  apply (C.length_ae (MeasurableSet.iUnion C.patchSet_meas)).2
  intro i
  filter_upwards [ae_restrict_mem (μ := volume) (C.patch i).domainMeas] with x hx
  exact mem_iUnion.2 ⟨i, x, hx, rfl⟩

end
end TwoWallChannel
end LambertianBilliards

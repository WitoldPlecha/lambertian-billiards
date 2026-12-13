module

public import LambertianBilliards.VerticalOpenings
public import LambertianBilliards.WidthRecurrence

/-! Bounding actual finite collision pairs by the cosine flux between two openings. -/

@[expose] public section
open Set Real Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace LambertianBilliards.TwoWallChannel
noncomputable section
variable (C : TwoWallChannel)

def clipped (t : ℝ) := C.D ∩ {p : Plane | p.1 < t}

theorem clipped_open (t : ℝ) : IsOpen (C.clipped t) :=
  C.geometry.open_channel.inter (isOpen_lt continuous_fst continuous_const)

def opening (t : ℝ) : ReflectingPatch (C.clipped t) :=
  verticalPatch _ t (-1) (C.lower t) (C.upper t) (by norm_num) (fun z hz ↦ by
    simpa using sub_pos.2 hz.2)

def clippedPatch (t : ℝ) (i : Face) : ReflectingPatch (C.clipped t) :=
  (C.patch i).clip inter_subset_left

def sourceSet (s : ℝ) (i : Face) :=
  (C.patch i).domain ∩ {x : ℝ | (C.node i x).val.1 < s}

theorem source_meas (s : ℝ) (i : Face) : MeasurableSet (C.sourceSet s i) :=
  (C.patch i).domainMeas.inter
    (measurableSet_lt ((measurable_fst.comp measurable_subtypeVal).comp (C.node_meas i)) measurable_const)

theorem to_opening (t : ℝ) (i : Face) {x : ℝ} (hx : x ∈ (C.patch i).domain)
    (hx' : ((C.patch i).point x).1 < t) :
    ENNReal.ofReal ((C.patch i).speed x) * C.P (C.node i x) {w | t < w.val.1} ≤
      ∫⁻ y in (C.opening t).domain, patchInteraction (C.clippedPatch t i) (C.opening t) x y := by
  let a := C.clippedPatch t i
  let b := C.opening t
  let z := (C.patch i).point x
  let v := (C.patch i).tangent x
  let k := (C.patch i).sign
  have hset : MeasurableSet {w : Plane | t < w.1} := measurableSet_lt measurable_const measurable_fst
  change ENNReal.ofReal (a.speed x) *
    C.P (C.node i x) (Subtype.val ⁻¹' {w : Plane | t < w.1}) ≤ _
  rw [graphFiniteKernel_patch C.geometry.open_channel C.upperMeas (C.patch i)
    (C.node_val i hx) (C.patch_direction i hx) hset,
    ← patch_window (C.clipped_open t) a b (show x ∈ a.domain from hx) b.domainMeas Subset.rfl]
  apply mul_le_mul_right
  apply measure_mono_ae
  filter_upwards [ae_lambert_inward] with θ hθ h
  let e := frameDir v k θ
  let T := (exitLength C.D (z,e)).toReal
  have hfin : exitLength C.D (z,e) ∈ Ioo 0 ⊤ := h.1
  have hp := first_exit_spec C.geometry.open_channel hfin.1 hfin.2.ne
  have hEnd : t < (ray (z,e) T).1 := h.2
  obtain ⟨τ, hτ, he, hD, hband⟩ := vertical_crossing hp.1 hp.2.2 (Or.inl ⟨hx',hEnd⟩)
  let w := ray (z,e) τ
  have hwy : w.2 ∈ b.domain := by
    change C.lower t < w.2 ∧ w.2 < C.upper t
    rw [← he]; exact hD.2
  have hzt : z.1 < t := hx'
  have hclear : clearChord (C.clipped t) z w := clearChord_of_proper hτ.1
    (frameDir_sq (C.patch i).sign_sq ((C.patch i).speed_pos hx) θ) (fun r hr ↦
      ⟨hp.2.2 ⟨hr.1,hr.2.trans hτ.2⟩, by
        change (ray (z,e) r).1 < t
        simpa only [max_eq_right hzt.le] using (hband r hr).2⟩)
  have hw : b.point w.2 = w := Prod.ext he.symm rfl
  refine ⟨w.2, ⟨hwy, hw ▸ hclear⟩, ?_⟩
  change arcsin (chordSine v (b.point w.2 - z)) = θ
  rw [hw, show w-z = τ • e by ext <;> dsimp [w,ray] <;> ring]
  exact frame_projection (C.patch i).sign_sq ((C.patch i).speed_pos hx) hτ.1 ⟨hθ.1.le,hθ.2.le⟩

theorem between_openings {s t y : ℝ} (hst : s < t) (hy : y ∈ (C.opening t).domain) :
    let a := C.opening t
    let b := stripRight s t (C.lower t) (C.upper t)
    let d := stripLeft s t (C.lower s) (C.upper s)
    (∑' i : Face, ∫⁻ x in C.sourceSet s i, patchInteraction a (C.clippedPatch t i) y x) ≤
      ∫⁻ x in d.domain, patchInteraction b d y x := by
  intro a b d
  let T (i : Face) := (C.clippedPatch t i).point '' C.sourceSet s i
  have hT (i : Face) : MeasurableSet (T i) :=
    C.point_image_meas i (C.source_meas s i) inter_subset_left
  let v := a.tangent y
  let k := a.sign
  let z := a.point y
  let W (i : Face) := {θ | exitLength (C.clipped t) (z, frameDir v k θ) ∈ Ioo 0 ⊤ ∧ a.emit y θ ∈ T i}
  have hdir : Measurable (fun θ ↦ frameDir v k θ) := by unfold frameDir; fun_prop
  have hW (i : Face) : MeasurableSet (W i) :=
    (((measurable_exitLength (C.clipped_open t)).comp (measurable_const.prodMk hdir)) measurableSet_Ioo).inter
      (((measurable_emit (C.clipped_open t) a).comp measurable_prodMk_left) (hT i))
  have dis : Pairwise (Function.onFun Disjoint W) := by
    intro i j hij
    apply Set.disjoint_left.2
    intro θ hi hj
    obtain ⟨x,hx,ex⟩ := hi.2
    obtain ⟨x',hx',ex'⟩ := hj.2
    have he : C.node i x = C.node j x' := Subtype.ext
      ((C.node_val i hx.1).trans ((ex.trans ex'.symm).trans (C.node_val j hx'.1).symm))
    exact hij ((C.tag_node i hx.1).symm.trans ((congrArg C.tag he).trans (C.tag_node j hx'.1)))
  have heq (i : Face) : (∫⁻ x in C.sourceSet s i, patchInteraction a (C.clippedPatch t i) y x) =
      lambertAngleLaw (W i) := by
    rw [← finite_patch_row (C.clipped_open t) a (C.clippedPatch t i) hy (C.source_meas s i)
      inter_subset_left]
    change ENNReal.ofReal (vecLen (0,1)) * lambertAngleLaw (W i) = _
    simp [vecLen]
  rw [show (∑' i : Face, ∫⁻ x in C.sourceSet s i, patchInteraction a (C.clippedPatch t i) y x) =
    lambertAngleLaw (⋃ i, W i) by rw [measure_iUnion dis hW]; exact tsum_congr heq,
    ← patch_window (isOpen_sectionStrip s t) b d (show y ∈ b.domain from hy) d.domainMeas Subset.rfl]
  have hb : ENNReal.ofReal (b.speed y) = 1 := by simp [b,stripRight,verticalPatch,FlightArc.speed,vecLen]
  rw [hb, one_mul]
  apply measure_mono_ae
  filter_upwards [ae_lambert_inward] with θ hθ h
  obtain ⟨i, hi⟩ := mem_iUnion.1 h
  let e := frameDir v k θ
  let τ := (exitLength (C.clipped t) (z,e)).toReal
  have hfin : exitLength (C.clipped t) (z,e) ∈ Ioo 0 ⊤ := hi.1
  have hp := first_exit_spec (C.clipped_open t) hfin.1 hfin.2.ne
  obtain ⟨x,hx,hend⟩ := hi.2
  have hEnd : (ray (z,e) τ).1 < s := by
    change (C.patch i).point x = ray (z,e) τ at hend
    have hh : (C.node i x).val.1 < s := hx.2
    rwa [C.node_val i hx.1, hend] at hh
  obtain ⟨u, hu, hu', hD, hband⟩ := vertical_crossing hp.1 hp.2.2 (Or.inr ⟨hEnd,hst⟩)
  let w := ray (z,e) u
  have hwy : w.2 ∈ d.domain := by
    change C.lower s < w.2 ∧ w.2 < C.upper s
    rw [← hu']; exact hD.1.2
  have hw : d.point w.2 = w := Prod.ext hu'.symm rfl
  have hh : clearChord (sectionStrip s t) z w := clearChord_of_proper hu.1
    (frameDir_sq a.sign_sq (a.speed_pos hy) θ) (fun r hr ↦ by
      have h := hband r hr
      change (ray (z,e) r).1 ∈ Ioo (min t s) (max t s) at h
      change (ray (z,e) r).1 ∈ Ioo s t
      simpa only [min_eq_right hst.le,max_eq_left hst.le] using h)
  refine ⟨w.2, ⟨hwy, hw ▸ hh⟩, ?_⟩
  change arcsin (chordSine v (d.point w.2-z)) = θ
  rw [hw, show w-z = u • e by ext <;> dsimp [w,ray] <;> ring]
  exact frame_projection a.sign_sq (a.speed_pos hy) hu.1 ⟨hθ.1.le,hθ.2.le⟩

theorem crossing_le_strip {s t : ℝ} (hst : s < t) :
    C.J (crossing (fun z ↦ z.val.1) s t) ≤
      patchFlux (stripRight s t (C.lower t) (C.upper t)) (stripLeft s t (C.lower s) (C.upper s))
        (Ioo (C.lower t) (C.upper t)) (Ioo (C.lower s) (C.upper s)) := by
  let E := {z : C.State | z.val.1 < s}
  let F := {w : C.State | t < w.val.1}
  have hX : Measurable (fun z : C.State ↦ z.val.1) := measurable_fst.comp measurable_subtypeVal
  have hE : MeasurableSet E := measurableSet_lt hX measurable_const
  have hF : MeasurableSet F := measurableSet_lt measurable_const hX
  have he : crossing (fun z : C.State ↦ z.val.1) s t = E ×ˢ F := by
    ext p; simp [crossing,E,F,min_eq_left hst.le,max_eq_right hst.le]
  rw [he, J, Measure.compProd_apply_prod hE hF, C.length_set_integral E hE (C.P.measurable_coe hF)]
  let a := C.opening t
  calc
    _ ≤ ∑' i : Face, patchFlux (C.clippedPatch t i) a (C.sourceSet s i) a.domain := by
      apply tsum_le_tsum; intro i
      apply setLIntegral_mono' (C.source_meas s i)
      intro x hx
      apply C.to_opening t i hx.1
      have hh : (C.node i x).val.1 < s := hx.2
      rw [C.node_val i hx.1] at hh
      exact hh.trans hst
    _ = ∫⁻ y in a.domain, ∑' i : Face, ∫⁻ x in C.sourceSet s i,
        patchInteraction a (C.clippedPatch t i) y x := by
      simp_rw [fun i ↦ patchFlux_swap (C.clipped_open t) (C.clippedPatch t i) a]
      unfold patchFlux
      exact (lintegral_tsum (fun i ↦
        (measurable_patchInteraction (C.clipped_open t) a (C.clippedPatch t i)).lintegral_prod_right'.aemeasurable)).symm
    _ ≤ _ := setLIntegral_mono' a.domainMeas (fun y hy ↦ C.between_openings hst hy)

theorem crossing_bound {s t : ℝ} (hs : C.A < s) (ht : C.A < t) (hne : s ≠ t) :
    C.J (crossing (fun z ↦ z.val.1) s t) ≤ ENNReal.ofReal
      (2 * min (min (halfWidth C.lower C.upper s) (halfWidth C.lower C.upper t))
        (halfWidth C.lower C.upper s * halfWidth C.lower C.upper t / |s-t|)) := by
  wlog hst : s < t generalizing s t with h
  · have hh := h ht hs hne.symm (lt_of_le_of_ne (le_of_not_gt hst) hne.symm)
    simpa only [crossing, min_comm t s, max_comm t s, min_comm (halfWidth _ _ t),
      mul_comm (halfWidth _ _ t), abs_sub_comm t s] using hh
  apply (C.crossing_le_strip hst).trans
  have h := strip_flux_bound hst (C.geometry.ordered s hs).le (C.geometry.ordered t ht).le
  apply h.trans_eq
  congr 1
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
    mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), abs_of_neg (sub_neg.2 hst)]
  unfold halfWidth
  rw [show -(s-t) = t-s by ring]
  congr 2 <;> field_simp

end
end LambertianBilliards.TwoWallChannel

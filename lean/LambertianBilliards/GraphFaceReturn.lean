module

public import LambertianBilliards.GraphCommunication

/-! The face communicates with side walls in every finite band, at every interior height. -/

@[expose] public section
open Set Real Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace LambertianBilliards.TwoWallChannel
noncomputable section
variable (C : TwoWallChannel)

theorem face_reaches_band {y b : ℝ} (hy : y ∈ (C.patch .left).domain) (hb : C.A < b) :
    0 < C.P (C.node .left y) {w | C.A < w.val.1 ∧ w.val.1 < b} := by
  let z := C.node .left y
  obtain ⟨r, hr, hrb⟩ := exists_between hb
  let d := r-C.A
  let α := arctan ((C.upper r-y)/d)
  have hd : 0 < d := sub_pos.2 hr
  have hα : α ∈ Ioo (-(π/2)) (π/2) := arctan_mem_Ioo _
  have hmass : 0 < lambertAngleLaw (Ioo α (π/2)) := by
    rw [lambert_interval hα.1.le le_rfl hα.2.le]
    apply ENNReal.ofReal_pos.2
    exact half_pos (sub_pos.2 (strictMonoOn_sin ⟨hα.1.le,hα.2.le⟩
      ⟨by linarith [Real.pi_pos],le_rfl⟩ hα.2))
  have hset : MeasurableSet {w : Plane | C.A < w.1 ∧ w.1 < b} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_const)
  change 0 < C.P z (Subtype.val ⁻¹' {w : Plane | C.A < w.1 ∧ w.1 < b})
  rw [graphFiniteKernel_patch C.geometry.open_channel C.upperMeas (C.patch .left)
    (C.node_val .left hy) (C.patch_direction .left hy) hset]
  apply hmass.trans_le (measure_mono ?_)
  intro θ hθ
  have hi : θ ∈ Ioo (-(π/2)) (π/2) := ⟨hα.1.trans hθ.1,hθ.2⟩
  have hc := cos_pos_of_mem_Ioo hi
  let e := frameDir (0,1) 1 θ
  have hX : e.1 = cos θ := by simp [e,frameDir,vecLen]
  have hY : e.2 = sin θ := by simp [e,frameDir,vecLen]
  let p : Plane := (C.A,y)
  let T := d/cos θ
  have hT : 0 < T := div_pos hd hc
  have hp : 0 < exitLength C.D (p,e) := C.geometry.face_inward hy (hX ▸ hc)
  have hstop : ray (p,e) T ∉ C.D := by
    have hx : (ray (p,e) T).1 = r := by
      change C.A + d/cos θ * e.1 = r
      rw [hX,div_mul_cancel₀ _ hc.ne']; dsimp [d]; ring
    have htan := strictMonoOn_tan hα hi hθ.1
    rw [show tan α = (C.upper r-y)/d from tan_arctan _] at htan
    have hhit := (div_lt_iff₀ hd).1 htan
    intro h
    have hh := h.2.2
    rw [hx] at hh
    change y + d/cos θ * e.2 < C.upper r at hh
    rw [hY] at hh; rw [tan_eq_sin_div_cos] at hhit
    linarith only [hh,hhit,show d/cos θ*sin θ = (sin θ/cos θ)*d by ring]
  have hle := exitLength_le_of_outside hT hstop
  have hfin := hle.trans_lt ENNReal.ofReal_lt_top
  have hτ := ENNReal.toReal_pos hp.ne' hfin.ne
  have hτT := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal hT.le] at hτT
  refine ⟨⟨hp,hfin⟩,?_⟩
  change C.A < C.A + (exitLength C.D (p,e)).toReal * e.1 ∧
    C.A + (exitLength C.D (p,e)).toReal * e.1 < b
  rw [hX]
  refine ⟨lt_add_of_pos_right _ (mul_pos hτ hc),?_⟩
  have h := mul_le_mul_of_nonneg_right hτT hc.le
  change _ ≤ d/cos θ * cos θ at h
  rw [div_mul_cancel₀ _ hc.ne'] at h; dsimp [d] at h
  linarith

/-- Communication on the whole boundary. This result includes geometries with terminal rays. -/
theorem constant_of_equal_flights {q : C.State → ℝ} (hq : Measurable q)
    (he : ∀ᵐ p ∂C.J, q p.1 = q p.2) : ∃ a : ℝ, ∀ᵐ z ∂C.length, q z = a := by
  have hp := C.pair_equality hq he .upper .lower
  obtain ⟨c, hc⟩ := C.sides_constant isOpen_Ioi isPreconnected_Ioi (nonempty_Ioi (a := C.A))
    Subset.rfl (q := q) (hp.mono fun s hs ↦ hs.mono fun t ht _ _ ↦ ht)
  have hX : Measurable (fun z : C.State ↦ z.val.1) := measurable_fst.comp measurable_subtypeVal
  have hsides : ∀ᵐ z ∂C.length, C.A < z.val.1 → q z = c := by
    apply (C.length_ae (p := fun z ↦ C.A < z.val.1 → q z = c) ?_).2
    swap
    · simp only [imp_iff_not_or]; exact (measurableSet_lt measurable_const hX).compl.union
        (measurableSet_eq_fun hq measurable_const)
    intro i
    apply (ae_restrict_iff' (C.patch i).domainMeas).2
    filter_upwards [hc] with x hx hdom
    cases i with
    | upper => exact fun _ ↦ (hx hdom.1).1
    | lower => exact fun _ ↦ (hx hdom.1).2
    | left =>
      rw [C.node_val .left hdom]
      exact fun h ↦ (lt_irrefl C.A h).elim
  have hrow := Measure.ae_ae_of_ae_compProd he
  have hrowM : MeasurableSet {z : C.State | ∀ᵐ w ∂C.P z, q z = q w} := by
    simp only [ae_iff]
    have hm := C.P.measurable_kernel_prodMk_left
      (t := {p : C.State × C.State | q p.1 ≠ q p.2})
      (measurableSet_eq_fun (hq.comp measurable_fst) (hq.comp measurable_snd)).compl
    exact measurableSet_eq_fun hm measurable_const
  refine ⟨c,(C.length_ae (measurableSet_eq_fun hq measurable_const)).2 ?_⟩
  intro i
  filter_upwards [(C.length_ae hrowM).1 hrow i, ae_restrict_mem (μ := volume) (C.patch i).domainMeas,
    (ae_restrict_of_ae hc : ∀ᵐ x ∂volume.restrict (C.patch i).domain, _)] with x hr hx hs
  cases i with
  | upper => exact (hs hx.1).1
  | lower => exact (hs hx.1).2
  | left =>
    let z := C.node .left x
    have hb := lt_add_of_pos_right C.A zero_lt_one
    have hv := C.face_reaches_band hx hb
    have hfind : ∀ᵐ w ∂C.P z, C.A < w.val.1 → q z = c := by
      filter_upwards [hr, (C.row_ac z).ae_le hsides] with w hw hv hA using hw.trans (hv hA)
    obtain ⟨w, hw, hh⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hv.ne' (ae_restrict_of_ae hfind)
    exact hh hw.1

end
end LambertianBilliards.TwoWallChannel

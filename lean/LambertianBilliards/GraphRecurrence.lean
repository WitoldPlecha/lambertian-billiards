module

public import LambertianBilliards.GraphCrossings
public import LambertianBilliards.GraphBands
public import LambertianBilliards.GraphFaceReturn
public import LambertianBilliards.FirstLaunch

/-! The divergent integral implies repeated physical collisions for independently chosen walls. -/

@[expose] public section
open Set Real Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace LambertianBilliards.TwoWallChannel
noncomputable section
variable (C : TwoWallChannel)

abbrev width := halfWidth C.lower C.upper
theorem ae_regular : ∀ᵐ z ∂C.length, z ∈ C.Regular := by
  apply (C.length_ae C.regular_meas).2
  intro i
  filter_upwards [ae_restrict_mem (μ := volume) (C.patch i).domainMeas] with t ht
  exact mem_iUnion.2 ⟨i,t,ht,rfl⟩

theorem regular_nonempty : C.Regular.Nonempty := by
  obtain ⟨x,hx,hd⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (show volume (Ioo C.A (C.A+1)) ≠ 0 by simp [Real.volume_Ioo])
    (ae_restrict_of_ae (ae_differentiable_on_graph_tail C.geometry.variationUpper))
  exact ⟨C.node .upper x, mem_iUnion.2 ⟨.upper, x, ⟨hx.1,hd hx.1⟩,rfl⟩⟩

theorem regular_row_mass (ht : ¬FiniteWidthTest C.width) {z : C.State} (hz : z ∈ C.Regular) :
    C.P z univ = 1 := by
  obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.1 hz
  have he := C.node_val i hx
  cases i with
  | upper =>
    exact graphFiniteKernel_side_mass_one C.geometry C.lowerMeas C.upperMeas hx.1 ht _
      (Or.inl ⟨he,hx.2⟩)
  | lower =>
    exact graphFiniteKernel_side_mass_one C.geometry C.lowerMeas C.upperMeas hx.1 ht _
      (Or.inr ⟨he,hx.2⟩)
  | left => exact graphFiniteKernel_face_mass_one C.geometry C.lowerMeas C.upperMeas hx ht _ he

/-- A total probability kernel used after the first actual landing. Its rows on regular
points are the finite first-hit rows. All its rows are supported on regular points. -/
def recurrentKernel : Kernel C.State C.State :=
  @Kernel.piecewise _ _ _ _ C.Regular (Classical.decPred _) C.regular_meas C.P
    (Kernel.const _ (C.P C.regular_nonempty.choose))

theorem recurrent_row {z : C.State} (hz : z ∈ C.Regular) : C.recurrentKernel z = C.P z := by
  simp [recurrentKernel, Kernel.piecewise_apply, hz]

theorem recurrent_row_ac (z : C.State) : C.recurrentKernel z ≪ C.length := by
  by_cases hz : z ∈ C.Regular
  · rw [C.recurrent_row hz]; exact C.row_ac z
  · simpa [recurrentKernel, Kernel.piecewise_apply, hz] using C.row_ac C.regular_nonempty.choose

theorem recurrent_markov (ht : ¬FiniteWidthTest C.width) : IsMarkovKernel C.recurrentKernel := by
  constructor; intro z; constructor
  by_cases hz : z ∈ C.Regular
  · rw [C.recurrent_row hz]; exact C.regular_row_mass ht hz
  · simpa [recurrentKernel, Kernel.piecewise_apply, hz] using
      C.regular_row_mass ht C.regular_nonempty.choose_spec

theorem recurrent_hits (ht : ¬FiniteWidthTest C.width) {B : Set C.State}
    (hB : MeasurableSet B) (hpos : 0 < C.length B) (z : C.State) :
    letI := C.recurrent_markov ht
    ∀ᵐ ω ∂chainLaw C.recurrentKernel z, ∀ m, ∃ n ≥ m, ω n ∈ B := by
  let := C.recurrent_markov ht
  have he : C.length ⊗ₘ C.recurrentKernel = C.J :=
    Measure.compProd_congr (C.ae_regular.mono fun w hw ↦ C.recurrent_row hw)
  let a := max (C.A + 1) 1
  have ha : C.A < a := (lt_add_of_pos_right _ zero_lt_one).trans_le (le_max_left ..)
  have ha' : 0 < a := zero_lt_one.trans_le (le_max_right ..)
  have hm : Measurable C.width :=
    (C.upperMeas.sub C.lowerMeas).div_const 2
  have hc : ContinuousOn C.width (Ici a) :=
    ((C.geometry.localUpper.continuousOn.sub C.geometry.localLower.continuousOn).div_const 2).mono
      (fun _ hx ↦ ha.trans_le hx)
  apply width_recurrence_of_crossing_bound (μ := C.length) (X := fun w ↦ w.val.1)
    (he ▸ C.flight_symmetric) (fun q hq h ↦ C.constant_of_equal_flights hq (he ▸ h))
    C.recurrent_row_ac (measurable_fst.comp measurable_subtypeVal) C.band_finite ha' hm hc
    (fun t hh ↦ half_pos (sub_pos.2 (C.geometry.ordered t (ha.trans_le hh)))) _ ht hB hpos z
  intro s hs t ht' hn; rw [he]
  exact C.crossing_bound (ha.trans_le hs) (ha.trans_le ht') hn

theorem right_interval_positive {s t : ℝ} (hs : C.A ≤ s) (hst : s < t) :
    0 < C.length {z | z.val.1 ∈ Ioo s t} := by
  let E := {z : C.State | z.val.1 ∈ Ioo s t}
  have hE : MeasurableSet E := (measurable_fst.comp measurable_subtypeVal) measurableSet_Ioo
  apply pos_iff_ne_zero.2
  intro h
  have h0 := (ae_restrict_iff' (C.patch .upper).domainMeas).1 ((C.length_null_iff hE).1 h .upper)
  obtain ⟨x,hx,hh,hd⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (show volume (Ioo s t) ≠ 0 by simp [Real.volume_Ioo, hst])
    (ae_restrict_of_ae (h0.and (ae_differentiable_on_graph_tail C.geometry.variationUpper)))
  have hA := hs.trans_lt hx.1
  have hreg : x ∈ (C.patch .upper).domain := ⟨hA,hd hA⟩
  apply hh hreg; change (C.node .upper x).val.1 ∈ Ioo s t
  rw [C.node_val .upper hreg]; exact hx

theorem face_interval_positive {l u : ℝ} (hl : C.L ≤ l) (hlu : l < u) (hu : u ≤ C.U) :
    0 < C.length {z | z.val.1 = C.A ∧ z.val.2 ∈ Ioo l u} := by
  have hE : MeasurableSet {z : C.State | z.val.1 = C.A ∧ z.val.2 ∈ Ioo l u} :=
    (measurableSet_eq_fun (measurable_fst.comp measurable_subtypeVal) measurable_const).inter
      ((measurable_snd.comp measurable_subtypeVal) measurableSet_Ioo)
  apply pos_iff_ne_zero.2; intro h
  have h0 := (ae_restrict_iff' (C.patch .left).domainMeas).1 ((C.length_null_iff hE).1 h .left)
  obtain ⟨y,hy,hh⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (show volume (Ioo l u) ≠ 0 by simp [Real.volume_Ioo,hlu]) (ae_restrict_of_ae h0)
  have hreg : y ∈ (C.patch .left).domain := ⟨hl.trans_lt hy.1, hy.2.trans_le hu⟩
  apply hh hreg; change (C.node .left y).val.1 = C.A ∧ (C.node .left y).val.2 ∈ Ioo l u
  rw [C.node_val .left hreg]; exact ⟨rfl,hy⟩

end
end LambertianBilliards.TwoWallChannel

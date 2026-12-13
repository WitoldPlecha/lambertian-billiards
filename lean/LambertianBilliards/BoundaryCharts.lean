module

public import LambertianBilliards.FinitePatchFlux
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! Integration of finite-flight rows in boundary charts. -/

@[expose] public section
open Set Real MeasureTheory ProbabilityTheory Filter Function
open scoped ENNReal Topology

namespace LambertianBilliards
noncomputable section

structure BoundaryCharts (D : Set Plane) (S ι : Type*) [MeasurableSpace S] (P : Kernel S S) where
  openD : IsOpen D
  patch : ι → ReflectingPatch D
  node : ι → ℝ → S
  node_meas : ∀ i, Measurable (node i)
  node_image_meas : ∀ i {E : Set ℝ}, MeasurableSet E → E ⊆ (patch i).domain →
    MeasurableSet (node i '' E)
  patchSets_disjoint : Pairwise (Disjoint on fun i ↦ node i '' (patch i).domain)
  ae_in_patches : ∀ z, ∀ᵐ w ∂P z, w ∈ ⋃ i, node i '' (patch i).domain
  chart_row : ∀ i j {x : ℝ}, x ∈ (patch i).domain → ∀ {E : Set ℝ}, MeasurableSet E →
    E ⊆ (patch j).domain → ENNReal.ofReal ((patch i).speed x) * P (node i x) (node j '' E) =
      ∫⁻ y in E, patchInteraction (patch i) (patch j) x y

namespace BoundaryCharts
variable {D : Set Plane} {S ι : Type*} [MeasurableSpace S] [Countable ι] {P : Kernel S S}
  [IsFiniteKernel P] (B : BoundaryCharts D S ι P)

def patchSet (i : ι) := B.node i '' (B.patch i).domain

def length : Measure S := Measure.sum fun i : ι ↦
  (((volume.restrict (B.patch i).domain).withDensity fun x ↦
    ENNReal.ofReal ((B.patch i).speed x)).map (B.node i))

instance : SFinite B.length := by unfold length; infer_instance

omit [Countable ι] [IsFiniteKernel P] in
theorem length_integral {f : S → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂B.length) = ∑' i : ι, ∫⁻ x in (B.patch i).domain,
      ENNReal.ofReal ((B.patch i).speed x) * f (B.node i x) := by
  rw [length,lintegral_sum_measure]
  apply tsum_congr
  intro i
  rw [lintegral_map hf (B.node_meas i),lintegral_withDensity_eq_lintegral_mul₀]
  · rfl
  · apply Measurable.aemeasurable
    have h := (B.patch i).tangentMeas
    unfold FlightArc.speed vecLen; fun_prop
  · exact (hf.comp (B.node_meas i)).aemeasurable

omit [IsFiniteKernel P] in
theorem chart_distribution (i : ι) {x : ℝ} (hx : x ∈ (B.patch i).domain) :
    ENNReal.ofReal ((B.patch i).speed x) • P (B.node i x) =
    Measure.sum (fun j : ι ↦ (((volume.restrict (B.patch j).domain).withDensity
      (patchInteraction (B.patch i) (B.patch j) x)).map (B.node j))) := by
  ext E hB
  let T := fun j : ι ↦ (B.patch j).domain ∩ B.node j ⁻¹' E
  have hT (j) : MeasurableSet (T j) := (B.patch j).domainMeas.inter (B.node_meas j hB)
  have hm (j : ι) : MeasurableSet (B.node j '' T j) := B.node_image_meas j
    (hT j) inter_subset_left
  have hi (j : ι) : B.node j '' T j = E ∩ B.patchSet j := by
    ext w; exact ⟨fun ⟨y, ⟨hy, hb⟩, e⟩ ↦ ⟨e ▸ hb, ⟨y, hy, e⟩⟩, fun ⟨hb, y, hy, e⟩ ↦ ⟨y,
      ⟨hy, show B.node j y ∈ E from e.symm ▸ hb⟩, e⟩⟩
  let z := B.node i x
  have he : P z E = ∑' j : ι, P z (B.node j '' T j) := by
    rw [← measure_iUnion (fun j k h ↦ ((B.patchSets_disjoint h).mono
      ((hi j) ▸ inter_subset_right) ((hi k) ▸ inter_subset_right))) hm]
    apply measure_congr
    filter_upwards [B.ae_in_patches z] with w hw
    change w ∈ ⋃ j, B.patchSet j at hw
    simp only [hi,← inter_iUnion,mem_inter_iff,hw,and_true]
  rw [smul_apply,smul_eq_mul,show P (B.node i x) E = _ from he,← ENNReal.tsum_mul_left,
    Measure.sum_apply _ hB]
  apply tsum_congr
  intro j
  rw [B.chart_row i j hx (hT j) inter_subset_left,Measure.map_apply (B.node_meas j) hB,
    withDensity_apply _ (B.node_meas j hB),Measure.restrict_restrict (B.node_meas j hB),inter_comm]

def J := B.length ⊗ₘ P

theorem flight_integral {f : S × S → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p ∂B.J) =
    ∑' i : ι, ∑' j : ι, ∫⁻ x in (B.patch i).domain, ∫⁻ y in (B.patch j).domain,
      patchInteraction (B.patch i) (B.patch j) x y * f (B.node i x,B.node j y) := by
  rw [J, Measure.lintegral_compProd hf, B.length_integral (hf.lintegral_kernel_prod_right' (κ :=
    P))]
  apply tsum_congr
  intro i
  have hm (j : ι) : Measurable (fun x ↦ ∫⁻ y in (B.patch j).domain,
      patchInteraction (B.patch i) (B.patch j) x y * f (B.node i x,B.node j y)) := by
    have hm := measurable_patchInteraction B.openD (B.patch i) (B.patch j)
    exact (hm.mul (hf.comp ((B.node_meas i).prodMap (B.node_meas j)))).lintegral_prod_right'
  rw [← lintegral_tsum (fun j ↦ (hm j).aemeasurable)]
  apply setLIntegral_congr_fun (B.patch i).domainMeas
  intro x hx
  have hh := congrArg (fun μ : Measure S ↦ ∫⁻ w, f (B.node i x,
    w) ∂μ) (B.chart_distribution i hx)
  rw [lintegral_smul_measure,smul_eq_mul,lintegral_sum_measure] at hh
  refine hh.trans (tsum_congr fun j ↦ ?_)
  have hw : Measurable (patchInteraction (B.patch i) (B.patch j) x) :=
    (measurable_patchInteraction B.openD (B.patch i) (B.patch j)).comp (measurable_prodMk_left
    (x := x))
  rw [lintegral_map (show Measurable (fun a ↦ f (B.node i x,
    a)) from hf.comp measurable_prodMk_left) (B.node_meas j),
    lintegral_withDensity_eq_lintegral_mul₀ hw.aemeasurable
      (show AEMeasurable (fun y ↦ f (B.node i x,
        B.node j y)) _ from (hf.comp (measurable_const.prodMk (B.node_meas j))).aemeasurable)]
  rfl

theorem chart_pair_ae {E : Set (S × S)} (hE : MeasurableSet E) (he : B.J E = 0) (i j : ι) :
    ∀ᵐ x ∂volume.restrict (B.patch i).domain, ∀ᵐ y ∂volume.restrict (B.patch j).domain,
      0 < patchInteraction (B.patch i) (B.patch j) x y → (B.node i x,B.node j y) ∉ E := by
  let f := E.indicator (fun _ ↦ (1:ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hE
  have hz : (∫⁻ w, f w ∂B.J) = 0 := by simpa [f,lintegral_indicator hE] using he
  rw [B.flight_integral hf,tsum_eq_zero_iff] at hz
  have hm := (measurable_patchInteraction B.openD (B.patch i) (B.patch j)).mul (hf.comp
    ((B.node_meas i).prodMap (B.node_meas j)))
  have h₁ := (lintegral_eq_zero_iff (hm.lintegral_prod_right' (ν :=
    volume.restrict (B.patch j).domain))).1 ((tsum_eq_zero_iff.1 (hz i)) j)
  filter_upwards [h₁] with x hx
  have hm' : Measurable (fun y ↦ patchInteraction (B.patch i) (B.patch j) x y*f (B.node i x,
    B.node j y)) := hm.comp measurable_prodMk_left
  filter_upwards [(lintegral_eq_zero_iff hm').1 hx] with y hy hpos
  intro he'
  exact hpos.ne' (by simpa only [f,indicator_of_mem he',mul_one,Pi.zero_apply] using hy)

theorem pair_equality {q : S → ℝ} (hq : Measurable q)
    (he : ∀ᵐ p ∂B.J, q p.1 = q p.2) (i j : ι) :
    ∀ᵐ x ∂volume.restrict (B.patch i).domain, ∀ᵐ y ∂volume.restrict (B.patch j).domain,
      0 < patchInteraction (B.patch i) (B.patch j) x y → q (B.node i x)=q (B.node j y) := by
  let E := {w : S × S | q w.1 ≠ q w.2}
  have hE : MeasurableSet E := (measurableSet_eq_fun (hq.comp measurable_fst)
    (hq.comp measurable_snd)).compl
  exact (B.chart_pair_ae hE (ae_iff.1 he) i j).mono fun x hx ↦ hx.mono fun y hy hp ↦
    not_not.1 (hy hp)


end BoundaryCharts
end
end LambertianBilliards

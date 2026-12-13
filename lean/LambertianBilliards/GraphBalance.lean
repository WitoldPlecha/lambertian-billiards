module

public import LambertianBilliards.BoundaryCharts
public import LambertianBilliards.GraphBands
public import LambertianBilliards.NormalDensity
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-! Global detailed balance for finite flights of the physical two-wall channel. -/

@[expose] public section
open Set Real Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace LambertianBilliards.TwoWallChannel
noncomputable section
variable (C : TwoWallChannel)

def charts : BoundaryCharts C.D C.State Face C.P where
  openD := C.geometry.open_channel
  patch := C.patch
  node := C.node
  node_meas := C.node_meas
  node_image_meas := C.node_image_meas
  patchSets_disjoint := C.patchSets_disjoint
  ae_in_patches := C.ae_in_patches
  chart_row := C.chart_row

abbrev J := C.length ⊗ₘ C.P

theorem flight_integral {f : C.State × C.State → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p ∂C.J) =
      ∑' i : Face, ∑' j : Face, ∫⁻ x in (C.patch i).domain, ∫⁻ y in (C.patch j).domain,
        patchInteraction (C.patch i) (C.patch j) x y * f (C.node i x, C.node j y) :=
  C.charts.flight_integral hf

private theorem length_prod_integral {f : C.State × C.State → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p ∂C.length.prod C.length) =
      ∑' i : Face, ∑' j : Face, ∫⁻ x in (C.patch i).domain, ∫⁻ y in (C.patch j).domain,
        ENNReal.ofReal ((C.patch i).speed x) *
          (ENNReal.ofReal ((C.patch j).speed y) * f (C.node i x, C.node j y)) := by
  have hs (i : Face) : Measurable (fun x ↦ ENNReal.ofReal ((C.patch i).speed x)) := by
    have ht := (C.patch i).tangentMeas
    unfold FlightArc.speed vecLen
    fun_prop
  rw [lintegral_prod _ hf.aemeasurable, C.length_integral hf.lintegral_prod_right']
  apply tsum_congr
  intro i
  have hm (j : Face) : Measurable (fun x ↦ ∫⁻ y in (C.patch j).domain,
      ENNReal.ofReal ((C.patch i).speed x) *
        (ENNReal.ofReal ((C.patch j).speed y) * f (C.node i x, C.node j y))) :=
    (((hs i).comp measurable_fst).mul (((hs j).comp measurable_snd).mul
      (hf.comp ((C.node_meas i).prodMap (C.node_meas j))))).lintegral_prod_right'
  rw [← lintegral_tsum (fun j ↦ (hm j).aemeasurable)]
  apply lintegral_congr
  intro x
  rw [C.length_integral (show Measurable (fun w ↦ f (C.node i x, w)) from
    hf.comp measurable_prodMk_left), ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro j
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Global cosine law for ordered pairs of finite-flight endpoints, with
arclength as reference measure at both ends. -/
theorem flight_measure_eq_withDensity :
    C.J = (C.length.prod C.length).withDensity C.normalDensity := by
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [C.flight_integral hf, lintegral_withDensity_eq_lintegral_mul _ C.measurable_normalDensity hf,
    C.length_prod_integral (C.measurable_normalDensity.mul hf)]
  apply tsum_congr
  intro i
  apply tsum_congr
  intro j
  apply setLIntegral_congr_fun (C.patch i).domainMeas
  intro x hx
  apply setLIntegral_congr_fun (C.patch j).domainMeas
  intro y hy
  dsimp only
  rw [C.patchInteraction_eq_normalDensity i j hx hy]
  simp only [Pi.mul_apply, mul_assoc]

/-- Equation (2) as a Radon–Nikodym derivative, modulo product-arclength null sets. -/
theorem flight_rnDeriv :
    C.J.rnDeriv (C.length.prod C.length) =ᵐ[C.length.prod C.length] C.normalDensity := by
  rw [C.flight_measure_eq_withDensity]
  exact Measure.rnDeriv_withDensity _ C.measurable_normalDensity

theorem flight_symmetric : C.J.map Prod.swap = C.J := by
  rw [C.flight_measure_eq_withDensity]
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_map hf measurable_swap,
    lintegral_withDensity_eq_lintegral_mul _ C.measurable_normalDensity
      (show Measurable (fun p ↦ f (Prod.swap p)) from hf.comp measurable_swap),
    lintegral_withDensity_eq_lintegral_mul _ C.measurable_normalDensity hf]
  refine Eq.trans (lintegral_congr fun p ↦ ?_) (lintegral_prod_swap (C.normalDensity * f))
  exact congrArg (· * f p.swap) (C.normalDensity_swap p.1 p.2).symm

theorem pair_equality {q : C.State → ℝ} (hq : Measurable q) (he : ∀ᵐ p ∂C.J, q p.1 = q p.2)
    (i j : Face) :
    ∀ᵐ x ∂volume.restrict (C.patch i).domain, ∀ᵐ y ∂volume.restrict (C.patch j).domain,
      0 < patchInteraction (C.patch i) (C.patch j) x y → q (C.node i x) = q (C.node j y) :=
  C.charts.pair_equality hq he i j

end
end LambertianBilliards.TwoWallChannel

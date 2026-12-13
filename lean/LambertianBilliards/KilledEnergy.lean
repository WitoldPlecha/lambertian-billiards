module

public import LambertianBilliards.FlightEnergy
public import LambertianBilliards.FiniteFlights
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Energy for the finite-hit subkernel, retaining loss of mass along terminal rays. -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace LambertianBilliards

variable {S : Type*} [MeasurableSpace S] {μ : Measure S} [SFinite μ]
variable {P : Kernel S S} [IsFiniteKernel P]

/-- The first marginal of the finite-flight measure is dominated by arclength. -/
theorem fst_compProd_le_of_subprob (hm : ∀ x, P x univ ≤ 1) :
    (μ ⊗ₘ P).map Prod.fst ≤ μ := by
  apply Measure.le_iff.2
  intro C hC
  rw [Measure.map_apply measurable_fst hC]
  rw [show (Prod.fst ⁻¹' C : Set (S × S)) = C ×ˢ univ by ext z; simp]
  rw [Measure.compProd_apply_prod hC MeasurableSet.univ]
  exact (lintegral_mono (fun x ↦ hm x)).trans_eq (by simp)

noncomputable def killingProbability (P : Kernel S S) (x : S) : ℝ := 1 - (P x).real univ

/-- First-hit kernel form of the paper's energy identity. It includes all measurable
tests in [0,1] that are integrable for arclength, in particular all the bounded-band
hitting probabilities used in the escape argument. -/
theorem killed_energy_identity (hm : ∀ x, P x univ ≤ 1)
    (hs : (μ ⊗ₘ P).map Prod.swap = μ ⊗ₘ P) {f : S → ℝ}
    (hf : Measurable f) (hb : ∀ x, f x ∈ Icc 0 1) (hi : Integrable f μ) :
    (∫ x, f x * (f x - ∫ y, f y ∂P x) ∂μ) =
      (∫ z : S × S, (f z.1 - f z.2) ^ 2 ∂(μ ⊗ₘ P)) / 2 +
      ∫ x, killingProbability P x * f x ^ 2 ∂μ := by
  let J := μ ⊗ₘ P
  let m := fun x ↦ (P x).real univ
  have hmass (x : S) : m x ∈ Icc 0 1 := ⟨ENNReal.toReal_nonneg, by
    simpa [m, measureReal_def] using ENNReal.toReal_mono ENNReal.one_ne_top (hm x)⟩
  have hmeas : Measurable m := (Kernel.measurable_coe P MeasurableSet.univ).ennreal_toReal
  have hfst : Integrable (fun z : S × S ↦ f z.1) J :=
    (integrable_map_measure hf.aestronglyMeasurable measurable_fst.aemeasurable).1
      (hi.mono_measure (fst_compProd_le_of_subprob hm))
  let F := fun z : S × S ↦ f z.1 * (f z.1 - f z.2)
  have hF : Measurable F := by unfold F; fun_prop
  have hFi : Integrable F J := hfst.mono' hF.aestronglyMeasurable (ae_of_all _ fun z ↦ by
    change ‖f z.1 * (f z.1 - f z.2)‖ ≤ f z.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb _).1]
    apply mul_le_of_le_one_right (hb _).1
    exact abs_le.2 ⟨by linarith [(hb z.1).1, (hb z.2).2], by linarith [(hb z.1).2, (hb z.2).1]⟩)
  have hswap : MeasurePreserving Prod.swap J J := ⟨measurable_swap, hs⟩
  have hFs : Integrable (fun z ↦ F z.swap) J := hswap.integrable_comp_of_integrable hFi
  have hjump : (∫ z : S × S, (f z.1 - f z.2) ^ 2 ∂J) = 2 * (∫ z, F z ∂J) := by
    calc
      _ = ∫ z, F z + F z.swap ∂J := integral_congr_ae (ae_of_all _ fun z ↦ by dsimp [F]; ring)
      _ = _ := by rw [integral_add hFi hFs,
        hswap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding F]; ring
  have hrow (x : S) : Integrable f (P x) := (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hb _).1]; exact (hb _).2)
  have hrowValue (x : S) : (∫ y, F (x, y) ∂P x) = f x * (m x * f x-∫ y, f y ∂P x) := by
    dsimp [F, m]
    rw [integral_const_mul, integral_sub (integrable_const _) (hrow x), integral_const, smul_eq_mul]
  have hk : Integrable (fun x ↦ killingProbability P x * f x ^ 2) μ := by
    apply hi.mono' (by change AEStronglyMeasurable (fun x ↦ (1 - m x) * f x ^ 2) μ; fun_prop)
    apply ae_of_all
    intro x
    have hx := hb x
    have hm' := hmass x
    change ‖(1 - m x) * f x ^ 2‖ ≤ f x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sub_nonneg.2 hm'.2) (sq_nonneg _))]
    nlinarith [mul_nonneg hm'.1 (sq_nonneg (f x)), mul_nonneg hx.1 (sub_nonneg.2 hx.2)]
  have hIp : Integrable (fun x ↦ ∫ y, F (x, y) ∂P x) μ := by
    have hn := ((Measure.integrable_compProd_iff hF.aestronglyMeasurable).1 hFi).2
    exact hn.mono' hF.stronglyMeasurable.integral_kernel_prod_right'.aestronglyMeasurable
      (ae_of_all _ fun x ↦ norm_integral_le_integral_norm _)
  rw [hjump, Measure.integral_compProd hFi]
  have hsplit : (fun x ↦ f x * (f x-∫ y, f y ∂P x)) =
      fun x ↦ (∫ y, F (x, y) ∂P x) + killingProbability P x * f x ^ 2 := by
    funext x
    rw [hrowValue]; unfold killingProbability m; ring
  rw [hsplit, integral_add hIp hk]; ring

/-- For a potential with the condenser boundary data, the full killed energy is the
loss through the inner band. -/
theorem killed_energy_of_band_potential (hm : ∀ x, P x univ ≤ 1)
    (hs : (μ ⊗ₘ P).map Prod.swap = μ ⊗ₘ P) {f : S → ℝ}
    (hf : Measurable f) (hb : ∀ x, f x ∈ Icc 0 1) (hi : Integrable f μ)
    {B : Set S} (hB : MeasurableSet B) (hone : ∀ x ∈ B, f x = 1)
    (hh : ∀ x ∉ B, f x = 0 ∨ f x = ∫ y, f y ∂P x) :
    (∫ z : S × S, (f z.1 - f z.2) ^ 2 ∂(μ ⊗ₘ P)) / 2 +
      (∫ x, killingProbability P x * f x ^ 2 ∂μ) = ∫ x in B, (1-∫ y, f y ∂P x) ∂μ := by
  rw [← killed_energy_identity hm hs hf hb hi, ← integral_indicator hB]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  by_cases hx : x ∈ B
  · simp [hx, hone x hx]
  · rcases hh x hx with hz | he
    · simp [hx, hz]
    · simp [hx, he]


/-- The jump part alone is bounded by the equilibrium flux out of the inner band. -/
theorem flightEnergy_le_band_flux (hm : ∀ x, P x univ ≤ 1)
    (hs : (μ ⊗ₘ P).map Prod.swap = μ ⊗ₘ P) {f : S → ℝ}
    (hf : Measurable f) (hb : ∀ x, f x ∈ Icc 0 1) (hi : Integrable f μ)
    {B : Set S} (hB : MeasurableSet B) (hone : ∀ x ∈ B, f x = 1)
    (hh : ∀ x ∉ B, f x = 0 ∨ f x = ∫ y, f y ∂P x) :
    flightEnergy (μ ⊗ₘ P) f ≤ ENNReal.ofReal (∫ x in B, (1-∫ y, f y ∂P x) ∂μ) := by
  let J := μ ⊗ₘ P
  have hfst : Integrable (fun z : S × S ↦ f z.1) J :=
    (integrable_map_measure hf.aestronglyMeasurable measurable_fst.aemeasurable).1
      (hi.mono_measure (fst_compProd_le_of_subprob hm))
  have hswap : MeasurePreserving Prod.swap J J := ⟨measurable_swap,hs⟩
  have hsnd : Integrable (fun z : S × S ↦ f z.2) J := hswap.integrable_comp_of_integrable hfst
  have hsq : Integrable (fun z : S × S ↦ (f z.1 - f z.2)^2) J := by
    apply (hfst.add hsnd).mono' (by fun_prop)
    apply ae_of_all; intro z
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    rcases hb z.1 with ⟨ha,ha'⟩
    rcases hb z.2 with ⟨hc,hc'⟩
    change _ ≤ f z.1 + f z.2
    nlinarith [mul_nonneg ha (sub_nonneg.2 ha'),mul_nonneg hc (sub_nonneg.2 hc'),mul_nonneg ha hc]
  have hk : 0 ≤ ∫ x, killingProbability P x * f x^2 ∂μ := by
    apply integral_nonneg; intro x
    apply mul_nonneg _ (sq_nonneg _)
    apply sub_nonneg.2
    simpa [measureReal_def] using ENNReal.toReal_mono ENNReal.one_ne_top (hm x)
  have he := killed_energy_of_band_potential hm hs hf hb hi hB hone hh
  rw [flightEnergy, ← ofReal_integral_eq_lintegral_ofReal hsq (ae_of_all _ fun _ ↦ sq_nonneg _)]
  rw [← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  apply ENNReal.ofReal_le_ofReal; linarith

end LambertianBilliards

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Tactic

/-! Arclength on a graph and the Lambertian distribution of the reflection angle. -/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal

namespace LambertianBilliards

/-- The arclength element on either graph, divided by the horizontal length element. -/
noncomputable def arcFactor (g : ℝ → ℝ) (x : ℝ) := √(1 + (deriv g x) ^ 2)

theorem arcFactor_pos (g : ℝ → ℝ) (x : ℝ) : 0 < arcFactor g x := by
  unfold arcFactor
  positivity

/-- Changing from the cosine-law angle to its sine gives uniform mass with density 1/2. -/
theorem lambert_sine_mass {B : Set ℝ} (hB : MeasurableSet B)
    (hb : B ⊆ Icc (-(π / 2)) (π / 2)) :
    (∫⁻ θ in B, ENNReal.ofReal (cos θ / 2)) = ENNReal.ofReal (1 / 2 : ℝ) * volume (sin '' B) := by
  have h := lintegral_image_eq_lintegral_abs_deriv_mul hB
    (fun θ _ ↦ (hasDerivAt_sin θ).hasDerivWithinAt) (strictMonoOn_sin.injOn.mono hb)
    (fun _ ↦ (1 : ℝ≥0∞))
  simp only [mul_one, lintegral_one, Measure.restrict_apply_univ] at h
  rw [h, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun hB
  intro θ hθ
  have hn := cos_nonneg_of_mem_Icc (hb hθ)
  dsimp only
  rw [abs_of_nonneg hn, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring


/-- Probability law of the angle from the inward normal at a regular collision. -/
noncomputable def lambertAngleLaw : Measure ℝ :=
  (volume.restrict (Icc (-(π / 2)) (π / 2))).withDensity (fun θ ↦ ENNReal.ofReal (cos θ / 2))

theorem lambertAngleLaw_apply {B : Set ℝ} (hB : MeasurableSet B)
    (hb : B ⊆ Icc (-(π / 2)) (π / 2)) :
    lambertAngleLaw B = ∫⁻ θ in B, ENNReal.ofReal (cos θ / 2) := by
  rw [lambertAngleLaw, withDensity_apply _ hB, Measure.restrict_restrict hB, inter_eq_left.mpr hb]

instance : IsProbabilityMeasure lambertAngleLaw where
  measure_univ := by
    rw [lambertAngleLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lambert_sine_mass measurableSet_Icc Subset.rfl]
    have himg : sin '' Icc (-(π / 2)) (π / 2) = Icc (-1) 1 := by
      ext z
      constructor
      · rintro ⟨θ, _, rfl⟩
        exact ⟨neg_one_le_sin _, sin_le_one _⟩
      · intro hz
        exact ⟨arcsin z, arcsin_mem_Icc _, sin_arcsin' hz⟩
    rw [himg, Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num

theorem lambert_ac : lambertAngleLaw ≪ volume :=
  (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous

private theorem ae_ne_real (r : ℝ) : ∀ᵐ x : ℝ ∂volume, x ≠ r := by
  simp [ae_iff]

theorem ae_lambert_inward : ∀ᵐ θ ∂lambertAngleLaw, θ ∈ Ioo (-(π/2)) (π/2) := by
  have h : ∀ᵐ θ ∂volume.restrict (Icc (-(π/2)) (π/2)), θ ∈ Icc (-(π/2)) (π/2) :=
    ae_restrict_mem measurableSet_Icc
  filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le h,
    lambert_ac.ae_le (ae_ne_real (-(π/2))), lambert_ac.ae_le (ae_ne_real (π/2))]
    with θ hθ h₁ h₂
  exact ⟨lt_of_le_of_ne hθ.1 (Ne.symm h₁), lt_of_le_of_ne hθ.2 h₂⟩

theorem lambert_interval {l r : ℝ} (hl : -(π / 2) ≤ l) (hr : r ≤ π / 2) (hlr : l ≤ r) :
    lambertAngleLaw (Ioo l r) = ENNReal.ofReal ((sin r - sin l)/2) := by
  rw [lambertAngleLaw_apply measurableSet_Ioo (fun θ h ↦ ⟨hl.trans h.1.le, h.2.le.trans hr⟩)]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlr,
      intervalIntegral.integral_div, integral_cos]
  · exact ((continuous_cos.div_const 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  · exact ae_restrict_of_forall_mem measurableSet_Ioo fun θ h ↦
      div_nonneg (cos_nonneg_of_mem_Icc ⟨hl.trans h.1.le, h.2.le.trans hr⟩) (by norm_num)

end LambertianBilliards

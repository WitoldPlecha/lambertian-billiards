module

public import LambertianBilliards.Block
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Tactic

/-! Passage from squared pair differences to Lebesgue variance on the interval. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace LambertianBilliards

theorem integral_square_about_mean {μ : Measure ℝ} [IsFiniteMeasure μ] {u : ℝ → ℝ}
    (hu : MemLp u 2 μ) (hμ : μ.real univ ≠ 0) (c : ℝ) :
    (∫ y, (c - u y) ^ 2 ∂μ) =
      μ.real univ * (c - (⨍ y, u y ∂μ)) ^ 2 + ∫ y, (u y - (⨍ z, u z ∂μ)) ^ 2 ∂μ := by
  let m := ⨍ y, u y ∂μ
  have huc : Integrable (fun y ↦ u y - m) μ := (hu.sub (memLp_const m)).integrable (by norm_num)
  have hus : Integrable (fun y ↦ (u y - m) ^ 2) μ := (hu.sub (memLp_const m)).integrable_sq
  have hz : (∫ y, (u y - m) ∂μ) = 0 := by
    rw [integral_sub (hu.integrable (by norm_num)) (integrable_const _), integral_const]
    dsimp [m]; rw [average_eq]; simp [smul_eq_mul, hμ]
  change _ = μ.real univ * (c - m) ^ 2 + ∫ y, (u y - m) ^ 2 ∂μ
  simp_rw [show ∀ y, (c - u y) ^ 2 = ((c - m) ^ 2 + (u y - m) ^ 2) - (2 * (c - m)) * (u y - m) by
    intro y; ring]
  rw [integral_sub (f := fun y ↦ (c - m) ^ 2 + (u y - m) ^ 2) (g := fun y ↦
    (2 * (c - m)) * (u y - m)) ((integrable_const _).add hus) (huc.const_mul _),
    integral_add (integrable_const ((c - m) ^ 2)) hus, integral_const, integral_const_mul, hz]
  simp [smul_eq_mul]

theorem incrementMass_eq_variance (a : ℝ) {D : ℝ} (hD : 0 < D) {u : ℝ → ℝ}
    (hu : MemLp u 2 (volume.restrict (Icc a (a + D)))) :
    incrementMass (Icc a (a + D)) u D = ENNReal.ofReal (2 * D *
      ∫ x in Icc a (a + D), (u x - ⨍ y in Icc a (a + D), u y) ^ 2) := by
  let I := Icc a (a + D)
  let μ : Measure ℝ := volume.restrict I
  let m := ⨍ y, u y ∂μ
  let V := ∫ y, (u y - m) ^ 2 ∂μ
  have hμ : μ.real univ = D := by
    simp [μ, I, Real.volume_real_Icc, hD.le]
  have hV : Integrable (fun y ↦ (u y - m) ^ 2) μ := (hu.sub (memLp_const m)).integrable_sq
  have hV₀ : 0 ≤ V := integral_nonneg fun _ ↦ sq_nonneg _
  have hinner (x : ℝ) : (∫⁻ y, ENNReal.ofReal ((u x - u y) ^ 2) ∂μ) =
      ENNReal.ofReal (D * (u x - m) ^ 2 + V) := by
    have hi : Integrable (fun y ↦ (u x - u y) ^ 2) μ := ((memLp_const (u x)).sub hu).integrable_sq
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all μ (fun _ ↦ sq_nonneg _))]
    exact congrArg ENNReal.ofReal ((integral_square_about_mean (μ := μ) hu (hμ ▸ hD.ne')
      (u x)).trans (by rw [hμ]))
  calc
    _ = ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((u x - u y) ^ 2) ∂μ ∂μ := by
      apply setLIntegral_congr_fun measurableSet_Icc
      intro x hx
      apply setLIntegral_congr_fun measurableSet_Icc
      intro y hy
      have h : |x - y| ≤ D := abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hy.1, hx.2]⟩
      simp [truncatedSq, h]
    _ = ENNReal.ofReal (∫ x, D * (u x - m) ^ 2 + V ∂μ) := by
      simp_rw [hinner]
      apply (ofReal_integral_eq_lintegral_ofReal ((hV.const_mul D).add (integrable_const V))
        (ae_of_all μ (fun x ↦ add_nonneg (mul_nonneg hD.le (sq_nonneg _)) hV₀))).symm
    _ = _ := by
      rw [integral_add (hV.const_mul D) (integrable_const V), integral_const_mul,
        integral_const, hμ]
      change ENNReal.ofReal (D * V + D * V) = ENNReal.ofReal (2 * D * V)
      congr 1; ring

/-- The logarithmic block estimate with the same powers of D as in the manuscript.
Multiplying both sides by W² restores the factor from the flight density. -/
theorem block_variance (a : ℝ) {D W : ℝ} (hW : 0 < W) (hWD : W ≤ D)
    {u : ℝ → ℝ} (hu : Measurable u) (h₂ : MemLp u 2 (volume.restrict (Icc a (a + D)))) :
    ENNReal.ofReal (Real.log (D / W) / (8 * Real.log 2 * D ^ 2)) *
      ENNReal.ofReal (∫ x in Icc a (a + D), (u x - ⨍ y in Icc a (a + D), u y) ^ 2) ≤
      blockEnergy (Icc a (a + D)) W u := by
  have hD := hW.trans_le hWD
  have h := logarithmic_block a hW hWD hu
  rw [incrementMass_eq_variance a hD h₂, ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * D)] at h
  have hk : 0 < 16 * D ^ 3 := by positivity
  have hlog := Real.log_nonneg ((one_le_div hW).2 hWD)
  have hc := mul_le_mul_right h (ENNReal.ofReal (16 * D ^ 3)⁻¹)
  have he : ENNReal.ofReal (16 * D ^ 3)⁻¹ * ENNReal.ofReal (16 * D ^ 3) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hk.ne', ENNReal.ofReal_one]
  rw [← mul_assoc _ (ENNReal.ofReal (16 * D ^ 3)), he, one_mul, ← mul_assoc, ← mul_assoc] at hc
  convert hc using 2
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp; ring

end LambertianBilliards

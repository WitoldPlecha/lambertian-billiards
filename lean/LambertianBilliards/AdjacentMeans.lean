module

public import LambertianBilliards.Variance
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Adjacent dyadic means and the cost of moving between them. -/

@[expose] public section

open Set MeasureTheory Real
open scoped ENNReal

namespace LambertianBilliards

noncomputable def cellMean (u : ℝ → ℝ) (x y : ℝ) := ⨍ t in Icc x y, u t

theorem mean_lower {u : ℝ → ℝ} {a b : ℝ} (hab : a < b) (c : ℝ)
    (hu : MemLp u 2 (volume.restrict (Icc a b))) :
    (b - a) * (c - cellMean u a b) ^ 2 ≤ ∫ t in a..b, (u t - c) ^ 2 := by
  let μ := volume.restrict (Icc a b)
  have hμ : μ.real univ = b - a := by simp [μ, Real.volume_real_Icc_of_le hab.le]
  have h := integral_square_about_mean hu (hμ ▸ (sub_pos.mpr hab).ne') c
  rw [hμ] at h
  rw [intervalIntegral.integral_of_le hab.le, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hex : (∫ t, (u t - c) ^ 2 ∂μ) = ∫ t, (c - u t) ^ 2 ∂μ :=
    integral_congr_ae (ae_of_all _ fun t ↦ sub_sq_comm _ _)
  change (b - a) * (c - (⨍ z, u z ∂μ)) ^ 2 ≤ ∫ t, (u t - c) ^ 2 ∂μ
  rw [hex, h]
  exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)

theorem adjacent_means {u : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hu : MemLp u 2 (volume.restrict (Icc L (4 * L)))) (c : ℝ) :
    (2 * L / 3) * (cellMean u L (2 * L) - cellMean u (2 * L) (4 * L)) ^ 2 ≤
      ∫ x in Icc L (4 * L), (u x - c) ^ 2 := by
  have h12 : L < 2 * L := by linarith
  have h24 : 2 * L < 4 * L := by linarith
  have hl := hu.mono_measure (Measure.restrict_mono_set (μ :=
    volume) (Icc_subset_Icc le_rfl h24.le))
  have hr := hu.mono_measure (Measure.restrict_mono_set (μ :=
    volume) (Icc_subset_Icc h12.le le_rfl))
  have hil : IntervalIntegrable (fun x ↦ (u x - c) ^ 2) volume L (2 * L) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le h12.le (by finiteness)]
    exact (hl.sub (memLp_const c)).integrable_sq
  have hir : IntervalIntegrable (fun x ↦ (u x - c) ^ 2) volume (2 * L) (4 * L) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le h24.le (by finiteness)]
    exact (hr.sub (memLp_const c)).integrable_sq
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le (h12.trans h24).le,
      ← intervalIntegral.integral_add_adjacent_intervals hil hir]
  have hsq := mul_nonneg hL.le (sq_nonneg (3 * c - cellMean u L (2 * L) - 2 * cellMean u (2 * L)
    (4 * L)))
  nlinarith [mean_lower h12 c hl, mean_lower h24 c hr]

end LambertianBilliards

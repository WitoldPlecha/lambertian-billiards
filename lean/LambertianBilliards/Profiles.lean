module

public import LambertianBilliards.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Asymptotics
public import Mathlib.Tactic

/-! Integrability of powers with logarithmic factors on a tail. -/

@[expose] public section

open Filter Set MeasureTheory Real Asymptotics
open scoped Topology

namespace LambertianBilliards

private theorem tail_mono {f g : ℝ → ℝ} (hf : Measurable f)
    (h : ∀ᶠ x in atTop, ‖f x‖ ≤ ‖g x‖) (hg : IntegrableAtFilter g atTop volume) :
    IntegrableAtFilter f atTop volume :=
  (isBigO_iff.mpr ⟨1, by simpa using h⟩).integrableAtFilter
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hg

private theorem logPow_le_power (q : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, (log x) ^ q ≤ x ^ δ := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop q hδ).bound zero_lt_one,
    eventually_gt_atTop (1 : ℝ)] with x h hx
  simpa [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (log_pos hx).le _),
    abs_of_nonneg (rpow_nonneg (by linarith : 0 ≤ x) _)] using h

private theorem borderline_integrable (q : ℝ) :
    IntegrableAtFilter (fun x : ℝ ↦ x⁻¹ * (log x) ^ q) atTop volume ↔ q < -1 := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := integrableAtFilter_atTop_iff.mp h
    let t := max a (exp 1)
    have ht : 1 < t := lt_of_lt_of_le (by simp) (le_max_right ..)
    have hi := ha.mono_set (show Ioi t ⊆ Ici a from fun x hx ↦ (le_max_left ..).trans hx.le)
    exact (integrableOn_Ioi_rpow_iff (log_pos ht)).1
      ((integrableOn_comp_log_Ioi (fun y ↦ y ^ q) (by linarith : 0 < t)).1 hi)
  · intro h
    refine ⟨Ioi (exp 1), Ioi_mem_atTop _, ?_⟩
    apply (integrableOn_comp_log_Ioi (fun y ↦ y ^ q) (exp_pos 1)).2
    simpa using integrableOn_Ioi_rpow_of_lt h zero_lt_one

/-- Integral test for the comparison density x^p (log x)^q, including the endpoint. -/
theorem integrable_power_log_iff (p q : ℝ) :
    IntegrableAtFilter (fun x : ℝ ↦ x ^ p * (log x) ^ q) atTop volume ↔
      p < -1 ∨ p = -1 ∧ q < -1 := by
  rcases lt_trichotomy p (-1) with hp | rfl | hp
  · simp only [hp, true_or, iff_true]
    let δ := (-1 - p) / 2
    have hd : 0 < δ := by dsimp [δ]; linarith
    apply tail_mono (by fun_prop) (g := fun x : ℝ ↦ x ^ (p + δ))
    · filter_upwards [logPow_le_power q hd, eventually_gt_atTop (1 : ℝ)] with x h hx
      have hx' : 0 < x := by linarith
      simp only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (rpow_nonneg hx'.le _) (rpow_nonneg
        (log_pos hx).le _)),
        rpow_add hx', abs_of_nonneg (mul_nonneg (rpow_nonneg hx'.le _) (rpow_nonneg hx'.le _))]
      gcongr
    · apply integrableAtFilter_rpow_atTop_iff.mpr
      dsimp [δ]; linarith
  · simpa [Real.rpow_neg_one] using borderline_integrable q
  · simp only [hp.not_gt, hp.ne', false_and, or_self, iff_false]
    intro h
    let δ := (p + 1) / 2
    have hd : 0 < δ := by dsimp [δ]; linarith
    have hi : IntegrableAtFilter (fun x : ℝ ↦ x ^ (p - δ)) atTop volume := by
      apply tail_mono (by fun_prop) _ h
      filter_upwards [logPow_le_power (-q) hd, eventually_gt_atTop (1 : ℝ)] with x hq hx
      have hx' : 0 < x := by linarith
      have hl := log_pos hx
      simp only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (rpow_nonneg hx'.le _)
        (rpow_nonneg hl.le _)),
        rpow_sub hx', abs_of_nonneg (div_nonneg (rpow_nonneg hx'.le _) (rpow_nonneg hx'.le _))]
      rw [rpow_neg hl.le] at hq
      have hh : 1 ≤ x ^ δ * (log x) ^ q := (inv_le_iff_one_le_mul₀ (rpow_pos_of_pos hl _)).mp hq
      apply (div_le_iff₀ (rpow_pos_of_pos hx' _)).2
      calc
        _ ≤ x ^ p * (x ^ δ * (log x) ^ q) := by
          simpa using mul_le_mul_of_nonneg_left hh (rpow_nonneg hx'.le p)
        _ = _ := by ring
    have := integrableAtFilter_rpow_atTop_iff.mp hi
    dsimp [δ] at this; linarith

end LambertianBilliards

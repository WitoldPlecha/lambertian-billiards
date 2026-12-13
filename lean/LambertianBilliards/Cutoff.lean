module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Tactic

/-! Choosing the outer radius in the inverse-weight cutoff. -/

@[expose] public section

open MeasureTheory Set Filter

namespace LambertianBilliards

/-- A divergent positive tail integral exceeds any prescribed bound on a finite interval. -/
theorem exists_radius_of_divergent_integral {w : ℝ → ℝ} {b : ℝ}
    (hw : ContinuousOn w (Ici b)) (hp : ∀ t ≥ b, 0 < w t)
    (hdiv : ¬ IntegrableAtFilter (fun t ↦ (w t)⁻¹) atTop volume) (T : ℝ) :
    ∃ R > b, T < ∫ t in b..R, (w t)⁻¹ := by
  have hc := hw.inv₀ (fun x hx ↦ (hp x hx).ne')
  by_contra! hn
  apply hdiv
  refine ⟨Ioi b, Ioi_mem_atTop _, ?_⟩
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (b := id) T b ?_ tendsto_id ?_
  · intro R
    simp only [id_eq]
    by_cases h : b ≤ R
    · exact ((hc.mono (show Icc b R ⊆ Ici b from fun _ hx ↦ hx.1)).integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self
    · simp [Ioc_eq_empty (by linarith : ¬b < R)]
  · filter_upwards [eventually_gt_atTop b] with R hR
    apply le_trans _ (hn R hR)
    apply le_of_eq
    apply intervalIntegral.integral_congr
    simp only [id_eq, uIcc_of_le hR.le]
    intro x hx
    exact Real.norm_of_nonneg (inv_nonneg.2 (hp x hx.1).le)

end LambertianBilliards

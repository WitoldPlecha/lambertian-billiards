module

public import LambertianBilliards.Basic
public import Mathlib.MeasureTheory.Integral.Asymptotics

/-! The two tail integrals for channels with independently specified walls. -/

@[expose] public section

open Filter MeasureTheory Set

namespace LambertianBilliards

/-- Weight in the logarithmic test, also when the half-width exceeds the abscissa. -/
noncomputable def widthWeight (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  g x ^ 2 * (1 + max 0 (Real.log (x / g x)))

def FiniteWidthTest (g : ℝ → ℝ) : Prop :=
  IntegrableAtFilter (fun x ↦ (widthWeight g x)⁻¹) atTop volume

/-- Finiteness of the integral of the inverse squared half-width. -/
def FiniteWidthResistance (g : ℝ → ℝ) : Prop :=
  IntegrableAtFilter (fun x ↦ (g x ^ 2)⁻¹) atTop volume

theorem widthWeight_eq_weight {g : ℝ → ℝ} {x : ℝ} (hp : 0 < g x) (hx : g x ≤ x) :
    widthWeight g x = weight g x := by
  simp [widthWeight, weight, logFactor, max_eq_right (Real.log_nonneg ((one_le_div hp).2 hx))]

theorem integrableAtTop_congr_tail {f h : ℝ → ℝ} (he : f =ᶠ[atTop] h) :
    IntegrableAtFilter f atTop volume ↔ IntegrableAtFilter h atTop volume := by
  have go {f h : ℝ → ℝ} (e : f =ᶠ[atTop] h) (hf : IntegrableAtFilter f atTop volume) :
      IntegrableAtFilter h atTop volume := by
    obtain ⟨a, ha⟩ := integrableAtFilter_atTop_iff.mp hf
    obtain ⟨b, hb⟩ := eventually_atTop.1 e
    refine ⟨Ici (max a b), Ici_mem_atTop _, ?_⟩
    exact (ha.mono_set (Ici_subset_Ici.2 (le_max_left a b))).congr_fun
      (fun x hx ↦ hb x ((le_max_right a b).trans hx)) measurableSet_Ici
  exact ⟨go he, go he.symm⟩

theorem finiteWidthTest_iff_finiteTest {g : ℝ → ℝ}
    (hg : ∀ᶠ x in atTop, 0 < g x ∧ g x ≤ x) : FiniteWidthTest g ↔ FiniteTest g :=
  integrableAtTop_congr_tail (hg.mono fun _ hx ↦ congrArg Inv.inv (widthWeight_eq_weight hx.1 hx.2))

theorem finiteWidthTest_congr_tail {g h : ℝ → ℝ} (he : g =ᶠ[atTop] h) :
    FiniteWidthTest g ↔ FiniteWidthTest h :=
  integrableAtTop_congr_tail (he.mono fun _ e ↦ by simp only [widthWeight, e])

theorem finiteWidthResistance_congr_tail {g h : ℝ → ℝ} (he : g =ᶠ[atTop] h) :
    FiniteWidthResistance g ↔ FiniteWidthResistance h :=
  integrableAtTop_congr_tail (he.mono fun _ e ↦ by simp only [e])

/-- At a fixed positive section the logarithm cannot undo an increase in width. -/
theorem widthWeight_mono {g h : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (hg : 0 < g x) (hgh : g x ≤ h x) : widthWeight g x ≤ widthWeight h x := by
  have hh := hg.trans_le hgh
  have hlog := Real.log_nonneg ((one_le_div hg).2 hgh)
  have hl : Real.log (x / g x) = Real.log (x / h x) + Real.log (h x / g x) := by
    rw [Real.log_div hx.ne' hg.ne', Real.log_div hx.ne' hh.ne', Real.log_div hh.ne' hg.ne']
    ring
  let L := max 0 (Real.log (x / h x))
  have hL : 0 ≤ L := le_max_left _ _
  have hb : max 0 (Real.log (x / g x)) ≤ L + Real.log (h x / g x) := by
    rw [hl]
    exact max_le (add_nonneg hL hlog) (add_le_add (le_max_right _ _) le_rfl)
  have hlog' := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hh hg)) hg.le
  have he : g x * (h x / g x - 1) = h x - g x := by field_simp
  rw [he] at hlog'
  have hsmall : g x * (1 + max 0 (Real.log (x / g x))) ≤ h x * (1 + L) := by
    nlinarith [mul_le_mul_of_nonneg_left hb hg.le, mul_nonneg (sub_nonneg.2 hgh) hL]
  dsimp [widthWeight]
  simpa only [sq, mul_assoc] using
    mul_le_mul hgh hsmall (mul_nonneg hg.le (by positivity)) hh.le

/-- Convergence of the logarithmic test is preserved on increasing the tail width. -/
theorem finiteWidthTest_mono {g h : ℝ → ℝ} (hm : Measurable h)
    (hgh : ∀ᶠ x in atTop, 0 < g x ∧ g x ≤ h x) (hf : FiniteWidthTest g) : FiniteWidthTest h := by
  have hmeas : Measurable (fun x ↦ (widthWeight h x)⁻¹) := by unfold widthWeight; fun_prop
  apply Asymptotics.IsBigO.integrableAtFilter _
    hmeas.stronglyMeasurable.stronglyMeasurableAtFilter hf
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨1, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), hgh] with x hx gh
  have hg := gh.1
  have hp : 0 < widthWeight g x := by unfold widthWeight; positivity
  have hw := widthWeight_mono hx gh.1 gh.2
  simpa only [Real.norm_eq_abs, one_mul, abs_of_pos (inv_pos.2 hp),
    abs_of_pos (inv_pos.2 (hp.trans_le hw))] using inv_anti₀ hp hw

theorem finiteWidthResistance_mono {g h : ℝ → ℝ} (hm : Measurable h)
    (hgh : ∀ᶠ x in atTop, 0 < g x ∧ g x ≤ h x) (hf : FiniteWidthResistance g) :
    FiniteWidthResistance h := by
  have hmeas : Measurable (fun x ↦ (h x ^ 2)⁻¹) := by fun_prop
  apply Asymptotics.IsBigO.integrableAtFilter _
    hmeas.stronglyMeasurable.stronglyMeasurableAtFilter hf
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨1, ?_⟩
  filter_upwards [hgh] with x gh
  have hp : 0 < g x ^ 2 := pow_pos gh.1 _
  have hw : g x ^ 2 ≤ h x ^ 2 := pow_le_pow_left₀ gh.1.le gh.2 2
  simpa [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hp), abs_of_pos (inv_pos.2 (hp.trans_le hw))]
    using inv_anti₀ hp hw


end LambertianBilliards

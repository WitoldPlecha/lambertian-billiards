module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! The logarithmic weight on sublinear tails. -/

@[expose] public section

open Filter MeasureTheory Set

namespace LambertianBilliards

noncomputable def logFactor (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  1 + Real.log (x / g x)

noncomputable def weight (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  g x ^ 2 * logFactor g x

/-- Finiteness of the integral on a sufficiently far tail. For a positive continuous
weight there, this is convergence of the paper's improper integral. -/
def FiniteTest (g : ℝ → ℝ) : Prop :=
  IntegrableAtFilter (fun x ↦ (weight g x)⁻¹) atTop volume

theorem one_le_logFactor {g : ℝ → ℝ} {x : ℝ} (hg : 0 < g x) (hx : g x ≤ x) :
    1 ≤ logFactor g x := by
  exact le_add_of_nonneg_right (Real.log_nonneg ((one_le_div hg).2 hx))

end LambertianBilliards

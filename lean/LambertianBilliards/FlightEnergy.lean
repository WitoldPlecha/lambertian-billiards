module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Tactic

/-! Dirichlet energy of the measure of finite flights. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace LambertianBilliards

variable {α : Type*} [MeasurableSpace α]

noncomputable def flightEnergy (J : Measure (α × α)) (f : α → ℝ) : ℝ≥0∞ :=
  2⁻¹ * ∫⁻ p, ENNReal.ofReal ((f p.1 - f p.2) ^ 2) ∂J

end LambertianBilliards

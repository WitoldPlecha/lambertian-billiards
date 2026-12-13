module

public import LambertianBilliards.Block
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Weighted quadratic-form estimate and the two Hardy integrals used for long flights. -/

@[expose] public section

open MeasureTheory Real Set
open scoped ENNReal

namespace LambertianBilliards

/-- Schur's estimate for a symmetric nonnegative kernel on an interval or tail.
All integrals are positive integrals, including when the right side is infinite. -/
theorem schur_bound {I : Set ℝ} (hI : MeasurableSet I) {K : ℝ → ℝ → ℝ} {h p w : ℝ → ℝ}
    (hK : Measurable (Function.uncurry K)) (hh : Measurable h) (hp : Measurable p)
    (hpos : ∀ x ∈ I, 0 < p x) (hKpos : ∀ x ∈ I, ∀ y ∈ I, 0 ≤ K x y)
    (hsym : ∀ x ∈ I, ∀ y ∈ I, K x y = K y x)
    (hrow : ∀ x ∈ I, (∫⁻ y in I, ENNReal.ofReal (K x y * p y / p x)) ≤ ENNReal.ofReal (w x)) :
    pairIntegral I (fun x y ↦ ENNReal.ofReal (K x y * h x * h y)) ≤
      ∫⁻ x in I, ENNReal.ofReal (h x ^ 2) * ENNReal.ofReal (w x) := by
  let F := fun x y ↦ ENNReal.ofReal (h x ^ 2) * ENNReal.ofReal (K x y * p y / p x)
  have hF : Measurable (Function.uncurry F) := by
    change Measurable (fun z : ℝ × ℝ ↦ ENNReal.ofReal (h z.1 ^ 2) *
      ENNReal.ofReal (Function.uncurry K z * p z.2 / p z.1))
    fun_prop
  have hmajor : pairIntegral I (fun x y ↦ ENNReal.ofReal (K x y * h x * h y)) ≤
      pairIntegral I (fun x y ↦ ENNReal.ofReal (1 / 2) * (F x y + F y x)) := by
    refine pairIntegral_mono hI fun x hx y hy ↦ ?_
    have px := hpos x hx
    have py := hpos y hy
    have hk := hKpos x hx y hy
    dsimp only [F]
    rw [← hsym x hx y hy, ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by norm_num :
        (0 : ℝ) ≤ 1 / 2)]
    apply ENNReal.ofReal_le_ofReal
    field_simp
    nlinarith [mul_nonneg hk (sq_nonneg (h x * p y - h y * p x))]
  have hhalf : ENNReal.ofReal (1 / 2) * 2 = 1 := by
    rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  rw [pairIntegral_const_mul _ _ ENNReal.ofReal_ne_top, pairIntegral_add _ _ _ hF,
    pairIntegral_swap _ F hF, ← two_mul, ← mul_assoc, hhalf, one_mul] at hmajor
  apply hmajor.trans
  unfold pairIntegral
  refine setLIntegral_mono' hI fun x hx ↦ ?_
  dsimp only [F]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right (hrow x hx) _

theorem hardy_left_integral {x : ℝ} (hx : 0 < x) :
    (∫ y in Ioc 0 x, x ^ (-(1 / 2 : ℝ)) * y ^ (-(1 / 2 : ℝ))) = 2 := by
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hx.le,
    integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2)))]
  norm_num [Real.zero_rpow, Real.rpow_neg hx.le, show (1 / 2 : ℝ) ≠ 0 by norm_num]
  field_simp [(rpow_pos_of_pos hx (2 : ℝ)⁻¹).ne']

theorem hardy_right_integral {x : ℝ} (hx : 0 < x) :
    (∫ y in Ioi x, x ^ (1 / 2 : ℝ) * y ^ (-(3 / 2 : ℝ))) = 2 := by
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hx]
  norm_num [Real.rpow_neg hx.le]
  field_simp [(rpow_pos_of_pos hx (2 : ℝ)⁻¹).ne']

end LambertianBilliards

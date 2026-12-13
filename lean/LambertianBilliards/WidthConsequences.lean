module

public import LambertianBilliards.Profiles
public import LambertianBilliards.TerminalRays
public import LambertianBilliards.WidthTests

/-! Consequences of the general width tests for powers and terminal flight directions. -/

@[expose] public section

open Set Real Filter MeasureTheory Asymptotics
open scoped ENNReal Topology

namespace LambertianBilliards

theorem finiteWidthTest_of_resistance {g : ℝ → ℝ} (hm : Measurable g)
    (hp : ∀ᶠ x in atTop, 0 < g x) (h : FiniteWidthResistance g) : FiniteWidthTest g := by
  have hmeas : Measurable (fun x ↦ (widthWeight g x)⁻¹) := by unfold widthWeight; fun_prop
  apply IsBigO.integrableAtFilter _ hmeas.stronglyMeasurable.stronglyMeasurableAtFilter h
  apply isBigO_iff.mpr
  refine ⟨1, ?_⟩
  filter_upwards [hp] with x hx
  have hg := pow_pos hx 2
  have hw : g x ^ 2 ≤ widthWeight g x := by
    unfold widthWeight
    nlinarith [mul_nonneg hg.le (le_max_left 0 (log (x / g x)))]
  simpa only [Real.norm_eq_abs, one_mul, abs_of_pos (inv_pos.2 hg),
    abs_of_pos (inv_pos.2 (hg.trans_le hw))] using inv_anti₀ hg hw

theorem finiteWidthResistance_power {c γ : ℝ} (hc : 0 < c) :
    FiniteWidthResistance (fun x : ℝ ↦ c * x ^ γ) ↔ 1 / 2 < γ := by
  let f := fun x : ℝ ↦ ((c * x ^ γ) ^ 2)⁻¹
  have he : c ^ 2 • f =ᶠ[atTop] (fun x : ℝ ↦ x ^ (-(γ * 2))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    change c ^ 2 * ((c * x ^ γ) ^ 2)⁻¹ = x ^ (-(γ * 2))
    rw [mul_pow, rpow_neg hx.le, ← Nat.cast_ofNat (R := ℝ) (n := 2), rpow_mul_natCast hx.le]
    field_simp [hc.ne', (rpow_pos_of_pos hx γ).ne']
  have h := integrableAtTop_congr_tail he
  rw [integrableAtFilter_smul_iff, or_iff_right (pow_ne_zero _ hc.ne'),
    integrableAtFilter_rpow_atTop_iff] at h
  exact h.trans (by constructor <;> intro hγ <;> linarith)

/-- The direct comparison on page 10. For c = 1 the coefficient is exactly 2 - γ. -/
private theorem power_widthWeight_le {c γ x : ℝ} (hc : 0 < c) (hγ : γ ≤ 1 / 2)
    (hx : exp 1 ≤ x) :
    widthWeight (fun t : ℝ ↦ c * t ^ γ) x ≤
      (c ^ 2 * (2 - γ + |log c|)) * (x * log x) := by
  have hx1 : 1 ≤ x := (one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hx
  have hx0 := zero_lt_one.trans_le hx1
  have hl : 1 ≤ log x := by simpa using log_le_log (exp_pos 1) hx
  have hs : (x ^ γ) ^ 2 ≤ x := by
    calc
      _ = x ^ (γ * (2 : ℝ)) := (rpow_mul_natCast hx0.le γ 2).symm
      _ ≤ x ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = x := rpow_one x
  have hlog : log (x / (c * x ^ γ)) = (1 - γ) * log x - log c := by
    rw [log_div hx0.ne' (mul_pos hc (rpow_pos_of_pos hx0 γ)).ne',
      log_mul hc.ne' (rpow_pos_of_pos hx0 γ).ne', log_rpow hx0]
    ring
  have habs := mul_le_mul_of_nonneg_left hl (abs_nonneg (log c))
  have hfac : 1 + max 0 (log (x / (c * x ^ γ))) ≤ (2 - γ + |log c|) * log x := by
    rw [hlog]
    have hnon := mul_nonneg (show 0 ≤ 1 - γ by linarith) (show 0 ≤ log x by linarith)
    rcases le_total ((1 - γ) * log x - log c) 0 with h | h
    · rw [max_eq_left h]; nlinarith [abs_nonneg (log c)]
    · rw [max_eq_right h]; nlinarith [neg_abs_le (log c)]
  unfold widthWeight
  rw [mul_pow]
  calc
    _ ≤ (c ^ 2 * x) * ((2 - γ + |log c|) * log x) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hs (sq_nonneg c)) hfac (by positivity) (by positivity)
    _ = _ := by ring

/-- Both general width integrals have the same cutoff for exact powers of any exponent. -/
theorem finiteWidthTest_power {c γ : ℝ} (hc : 0 < c) :
    FiniteWidthTest (fun x : ℝ ↦ c * x ^ γ) ↔ 1 / 2 < γ := by
  constructor
  · intro h
    by_contra! hγ
    let C := c ^ 2 * (2 - γ + |log c|)
    have hcomp : (fun x : ℝ ↦ x⁻¹ * (log x)⁻¹) =O[atTop]
        (fun x ↦ (widthWeight (fun t : ℝ ↦ c * t ^ γ) x)⁻¹) := by
      apply isBigO_iff.mpr
      refine ⟨C, ?_⟩
      filter_upwards [eventually_ge_atTop (exp 1)] with x hx
      have hx0 := (exp_pos 1).trans_le hx
      have hl := log_pos ((one_lt_exp_iff.mpr zero_lt_one).trans_le hx)
      have hw : 0 < widthWeight (fun t : ℝ ↦ c * t ^ γ) x := by
        unfold widthWeight
        have hg := mul_pos hc (rpow_pos_of_pos hx0 γ)
        positivity
      change ‖x⁻¹ * (log x)⁻¹‖ ≤ C * ‖(widthWeight (fun t : ℝ ↦ c * t ^ γ) x)⁻¹‖
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos (inv_pos.2 hx0) (inv_pos.2 hl)),
        Real.norm_eq_abs, abs_of_pos (inv_pos.2 hw), ← mul_inv, ← one_div, ← div_eq_mul_inv,
        div_le_div_iff₀ (mul_pos hx0 hl) hw, one_mul]
      exact power_widthWeight_le hc hγ hx
    have hmeas : Measurable (fun x : ℝ ↦ x⁻¹ * (log x)⁻¹) := by fun_prop
    have hi := hcomp.integrableAtFilter hmeas.stronglyMeasurable.stronglyMeasurableAtFilter h
    have hbad := (integrable_power_log_iff (-1) (-1)).1 (by simpa [rpow_neg_one] using hi)
    norm_num at hbad
  · intro h
    apply finiteWidthTest_of_resistance (by fun_prop)
      ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ mul_pos hc (rpow_pos_of_pos hx _))
    exact (finiteWidthResistance_power hc).2 h

/-- Divergence of the inverse-square integral forces a sequence of sublinear sections;
there is no assumption of a width limit or of monotonicity. -/
theorem sublinear_sections_of_infinite_resistance {g : ℝ → ℝ} (hm : Measurable g)
    (hp : ∀ᶠ x in atTop, 0 < g x) (ht : ¬FiniteWidthResistance g) :
    ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧ Tendsto (fun n ↦ g (s n) / s n) atTop (𝓝 0) := by
  have small (n : ℕ) : ∃ x : ℝ, (n : ℝ) + 1 ≤ x ∧ 0 < g x ∧ g x / x < ((n : ℝ) + 1)⁻¹ := by
    by_contra! h
    let c := ((n : ℝ) + 1)⁻¹
    have hc : 0 < c := by dsimp [c]; positivity
    have hcomp : ∀ᶠ x : ℝ in atTop, 0 < c * x ^ (1 : ℝ) ∧ c * x ^ (1 : ℝ) ≤ g x := by
      filter_upwards [hp, eventually_ge_atTop ((n : ℝ) + 1)] with x hx hx'
      have hx0 : 0 < x := lt_of_lt_of_le (by positivity : (0 : ℝ) < n + 1) hx'
      simpa only [rpow_one] using And.intro (mul_pos hc hx0) ((le_div_iff₀ hx0).1 (h x hx' hx))
    exact ht (finiteWidthResistance_mono hm hcomp ((finiteWidthResistance_power hc).2 (by norm_num)))
  choose s hs hpos hratio using small
  have hd : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
  refine ⟨s, tendsto_atTop_mono hs hd, ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd.inv_tendsto_atTop
  · refine Eventually.of_forall fun n ↦ div_nonneg (hpos n).le ?_
    exact (by positivity : (0 : ℝ) ≤ n + 1).trans (hs n)
  · exact Eventually.of_forall fun n ↦ (hratio n).le

/-- Divergence of the log-plus integral forces a sequence of sublinear sections;
there is no assumption of a width limit or of monotonicity. -/
theorem sublinear_sections_of_divergence {g : ℝ → ℝ} (hm : Measurable g)
    (hp : ∀ᶠ x in atTop, 0 < g x) (ht : ¬FiniteWidthTest g) :
    ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧ Tendsto (fun n ↦ g (s n) / s n) atTop (𝓝 0) :=
  sublinear_sections_of_infinite_resistance hm hp (fun h ↦ ht (finiteWidthTest_of_resistance hm hp h))

theorem ae_no_terminal_of_width_divergence {A : ℝ} {l u : ℝ → ℝ}
    (hm : Measurable (halfWidth l u)) (hp : ∀ᶠ x in atTop, 0 < halfWidth l u x)
    (ht : ¬FiniteWidthTest (halfWidth l u))
      (p : Plane) (α : ℝ) (μ : Measure ℝ) [NullSingletonClass μ] :
    ∀ᵐ θ ∂μ, exitLength (graphChannel A l u) (p, angleVector (α + θ)) ≠ ⊤ := by
  obtain ⟨s, hs, hg⟩ := sublinear_sections_of_divergence hm hp ht
  exact ae_flightLength_ne_top_of_subsequence hs hg p α μ

end LambertianBilliards

module

public import LambertianBilliards.Profiles
public import LambertianBilliards.WidthTests

/-! Evaluation of both width tests at the doubly logarithmic threshold. -/

@[expose] public section

open Filter MeasureTheory Real Set Asymptotics
open scoped Topology

namespace LambertianBilliards

/-- Substitution by the logarithm, with the finite lower endpoint left free. -/
theorem integrableAtTop_comp_log (f : ℝ → ℝ) :
    IntegrableAtFilter (fun x : ℝ ↦ x⁻¹ * f (log x)) atTop volume ↔
      IntegrableAtFilter f atTop volume := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := integrableAtFilter_atTop_iff.mp h
    let t := max a 1
    have ht : 0 < t := zero_lt_one.trans_le (le_max_right _ _)
    refine ⟨Ioi (log t), Ioi_mem_atTop _, (integrableOn_comp_log_Ioi f ht).1 ?_⟩
    exact ha.mono_set (fun x (hx : t < x) ↦ (le_max_left a 1).trans hx.le)
  · intro h
    obtain ⟨a, ha⟩ := integrableAtFilter_atTop_iff.mp h
    refine ⟨Ioi (exp a), Ioi_mem_atTop _, (integrableOn_comp_log_Ioi f (exp_pos _)).2 ?_⟩
    simpa only [log_exp] using ha.mono_set Ioi_subset_Ici_self

noncomputable def sqrtDoubleLog (c β x : ℝ) : ℝ :=
  c * √x * (log (log x)) ^ β

private theorem triple_log_div_log :
    Tendsto (fun x ↦ log (log (log x)) / log x) atTop (𝓝 0) := by
  have h := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_log_atTop
  have hh := (h.comp tendsto_log_atTop).mul h
  simp only [mul_zero] at hh
  apply hh.congr'
  filter_upwards [tendsto_log_atTop.comp tendsto_log_atTop |>.eventually_gt_atTop 0] with x hx
  dsimp [Function.comp_def] at hx ⊢
  field_simp [hx.ne']

private theorem doubleLog_factor_ratio {c β : ℝ} (hc : 0 < c) :
    Tendsto (fun x ↦ logFactor (sqrtDoubleLog c β) x / log x) atTop (𝓝 (1 / 2)) := by
  have h₁ := (tendsto_const_nhds (x := 1 - log c)).div_atTop tendsto_log_atTop
  have h := (h₁.add (tendsto_const_nhds (x := (1 / 2 : ℝ)))).sub (triple_log_div_log.const_mul β)
  simp only [zero_add, mul_zero, sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_gt_atTop 0] with x hx hll
  change 0 < log (log x) at hll
  have hx' : 0 < x := by linarith
  dsimp [logFactor, sqrtDoubleLog]
  rw [log_div hx'.ne' (by positivity), log_mul (by positivity) (by positivity),
    log_mul hc.ne' (by positivity), sqrt_eq_rpow, log_rpow hx', log_rpow hll]
  field_simp [ne_of_gt (log_pos hx)]
  ring

/-- Convergence of the logarithmic test on the sublinear model profile. -/
theorem finiteTest_sqrtDoubleLog {c β : ℝ} (hc : 0 < c) :
    FiniteTest (sqrtDoubleLog c β) ↔ 1 / 2 < β := by
  let f := fun x ↦ (weight (sqrtDoubleLog c β) x)⁻¹
  let d := fun x : ℝ ↦ x⁻¹ * ((log x)⁻¹ * (log (log x)) ^ (-(β * 2)))
  have hr : Tendsto (fun x ↦ d x / f x) atTop (𝓝 (c ^ 2 * (1 / 2))) := by
    apply ((doubleLog_factor_ratio (β := β) hc).const_mul (c ^ 2)).congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      (tendsto_log_atTop.comp tendsto_log_atTop).eventually_gt_atTop 0] with x hx hll
    change 0 < log (log x) at hll
    have hx' : 0 < x := by linarith
    dsimp [d, f, weight, sqrtDoubleLog]
    rw [div_inv_eq_mul, rpow_neg hll.le, ← Nat.cast_ofNat (R := ℝ) (n := 2),
      rpow_mul_natCast hll.le]
    field_simp [ne_of_gt (log_pos hx), hx'.ne', (rpow_pos_of_pos hll β).ne']
    simp only [sq_sqrt hx'.le]
    ring
  have ht : f =Θ[atTop] d := isTheta_of_div_tendsto_nhds_ne_zero hr (by positivity)
  have hm₁ : Measurable f := by dsimp [f, weight, sqrtDoubleLog, logFactor]; fun_prop
  have hm₂ : Measurable d := by dsimp [d]; fun_prop
  change IntegrableAtFilter f atTop volume ↔ _
  rw [show IntegrableAtFilter f atTop volume ↔ IntegrableAtFilter d atTop volume from
    ⟨ht.2.integrableAtFilter hm₂.stronglyMeasurable.stronglyMeasurableAtFilter,
     ht.1.integrableAtFilter hm₁.stronglyMeasurable.stronglyMeasurableAtFilter⟩]
  change IntegrableAtFilter (fun x : ℝ ↦ x⁻¹ * ((log x)⁻¹ * (log (log x)) ^ (-(β * 2))))
    atTop volume ↔ _
  rw [integrableAtTop_comp_log (fun y ↦ y⁻¹ * (log y) ^ (-(β * 2))),
    integrableAtTop_comp_log (fun y ↦ y ^ (-(β * 2))), integrableAtFilter_rpow_atTop_iff]
  constructor <;> intro h <;> linarith

/-- Even arbitrarily high fixed powers of log log are eventually below the linear scale. -/
theorem sqrtDoubleLog_pos_le_id {c β : ℝ} (hc : 0 < c) :
    ∀ᶠ x in atTop, 0 < sqrtDoubleLog c β x ∧ sqrtDoubleLog c β x ≤ x := by
  have hr := (doubleLog_factor_ratio (β := β) hc).eventually
    (lt_mem_nhds (show (1 / 4 : ℝ) < 1 / 2 by norm_num))
  filter_upwards [hr, tendsto_log_atTop.eventually_gt_atTop 4,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_gt_atTop 0,
    eventually_gt_atTop (0 : ℝ)] with x hx hlog hll hx'
  change 0 < log (log x) at hll
  have hg : 0 < sqrtDoubleLog c β x := by unfold sqrtDoubleLog; positivity
  have h := (lt_div_iff₀ (show 0 < log x by linarith)).1 hx
  unfold logFactor at h
  have hn : 0 ≤ log (x / sqrtDoubleLog c β x) := by linarith
  exact ⟨hg, (one_le_div hg).1 ((log_nonneg_iff (div_pos hx' hg)).1 hn)⟩

theorem finiteWidthTest_sqrtDoubleLog {c β : ℝ} (hc : 0 < c) :
    FiniteWidthTest (sqrtDoubleLog c β) ↔ 1 / 2 < β :=
  (finiteWidthTest_iff_finiteTest (sqrtDoubleLog_pos_le_id hc)).trans (finiteTest_sqrtDoubleLog hc)

/-- In contrast to the logarithmic test, the integral of the inverse square diverges
for every fixed exponent in this family. -/
theorem not_finiteWidthResistance_sqrtDoubleLog {c β : ℝ} (hc : 0 < c) :
    ¬ FiniteWidthResistance (sqrtDoubleLog c β) := by
  intro hf
  have he : (c ^ 2 • (fun x : ℝ ↦ ((sqrtDoubleLog c β x) ^ 2)⁻¹)) =ᶠ[atTop]
      (fun x : ℝ ↦ x⁻¹ * (log (log x)) ^ (-(β * 2))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      (tendsto_log_atTop.comp tendsto_log_atTop).eventually_gt_atTop 0] with x hx hll
    change 0 < log (log x) at hll
    simp only [Pi.smul_apply, smul_eq_mul, sqrtDoubleLog, mul_pow, sq_sqrt hx.le]
    rw [rpow_neg hll.le, ← Nat.cast_ofNat (R := ℝ) (n := 2), rpow_mul_natCast hll.le]
    field_simp [hc.ne', hx.ne', (rpow_pos_of_pos hll β).ne']
  have hd := (integrableAtTop_congr_tail he).1 (hf.smul (c ^ 2))
  have hl := (integrableAtTop_comp_log (fun y ↦ (log y) ^ (-(β * 2)))).1 hd
  have hbad := (integrable_power_log_iff 0 (-(β * 2))).1 (by simpa using hl)
  norm_num at hbad


/-- Two-sided comparability on the tail suffices, including at the critical exponent.
The two widths may have different asymptotic constants or an oscillating ratio. -/
theorem widthTests_doubleLog_of_bounds {g : ℝ → ℝ} {c C β : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hm : Measurable g)
      (hb : ∀ᶠ x in atTop, sqrtDoubleLog c β x ≤ g x ∧ g x ≤ sqrtDoubleLog C β x) :
    (FiniteWidthTest g ↔ 1 / 2 < β) ∧ ¬FiniteWidthResistance g := by
  have hl := (sqrtDoubleLog_pos_le_id (β := β) hc).and hb
  have hl' : ∀ᶠ x in atTop, 0 < sqrtDoubleLog c β x ∧ sqrtDoubleLog c β x ≤ g x :=
    hl.mono fun _ h ↦ ⟨h.1.1, h.2.1⟩
  have hu' : ∀ᶠ x in atTop, 0 < g x ∧ g x ≤ sqrtDoubleLog C β x :=
    hl.mono fun _ h ↦ ⟨h.1.1.trans_le h.2.1, h.2.2⟩
  have hm' : Measurable (sqrtDoubleLog C β) := by unfold sqrtDoubleLog; fun_prop
  exact ⟨⟨fun hf ↦ (finiteWidthTest_sqrtDoubleLog hC).1 (finiteWidthTest_mono hm' hu' hf),
    fun h ↦ finiteWidthTest_mono hm hl' ((finiteWidthTest_sqrtDoubleLog hc).2 h)⟩,
    fun hf ↦ not_finiteWidthResistance_sqrtDoubleLog hC (finiteWidthResistance_mono hm' hu' hf)⟩


end LambertianBilliards

module

public import LambertianBilliards.DoubleLog
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Eventual concavity of the exact model used in the double-logarithmic example. -/

@[expose] public section
open Set Real Filter
open scoped Topology
namespace LambertianBilliards

private noncomputable def logCorrection (x : ℝ) := ((log x) * log (log x))⁻¹
private noncomputable def modelSlope (β x : ℝ) := 1/2 + β * logCorrection x
private noncomputable def modelCurvature (β x : ℝ) :=
  modelSlope β x ^ 2 - modelSlope β x -
    β * logCorrection x * ((log x)⁻¹ + logCorrection x)

private theorem correction_limit : Tendsto logCorrection atTop (𝓝 0) := by
  have hi := tendsto_log_atTop.inv_tendsto_atTop
  have hj := (tendsto_log_atTop.comp tendsto_log_atTop).inv_tendsto_atTop
  change Tendsto (fun x ↦ (log x * log (log x))⁻¹) atTop (𝓝 0)
  simpa [Function.comp_def,Pi.inv_apply,mul_comm] using hi.mul hj

private theorem slope_limit (β : ℝ) : Tendsto (modelSlope β) atTop (𝓝 (1/2)) := by
  change Tendsto (fun x ↦ 1/2 + β * logCorrection x) atTop (𝓝 (1/2))
  simpa using (correction_limit.const_mul β).const_add (1/2 : ℝ)

private theorem model_first {c β x : ℝ} (hx : exp 1 < x) :
    HasDerivAt (sqrtDoubleLog c β) (sqrtDoubleLog c β x * modelSlope β x / x) x := by
  have xp : 0 < x := (exp_pos _).trans hx
  have l₁ : 1 < log x := (lt_log_iff_exp_lt xp).2 hx
  have lp : 0 < log x := zero_lt_one.trans l₁
  have l₂ := log_pos l₁
  have dl := (hasDerivAt_log xp.ne').log lp.ne'
  have df := ((hasDerivAt_sqrt xp.ne').const_mul c).mul (dl.rpow_const (p := β) (Or.inl l₂.ne'))
  apply df.congr_deriv
  unfold sqrtDoubleLog modelSlope logCorrection
  rw [rpow_sub l₂,rpow_one]
  field_simp [xp.ne',lp.ne',l₂.ne',(sqrt_pos.2 xp).ne']
  ring_nf
  simp [sq_sqrt xp.le]
  ring

private theorem model_second {c β x : ℝ} (hx : exp 1 < x) :
    HasDerivAt (deriv (sqrtDoubleLog c β)) (sqrtDoubleLog c β x * modelCurvature β x / x^2) x := by
  have xp : 0 < x := (exp_pos _).trans hx
  have l₁ : 1 < log x := (lt_log_iff_exp_lt xp).2 hx
  have lp : 0 < log x := zero_lt_one.trans l₁
  have l₂ := log_pos l₁
  have dl := hasDerivAt_log xp.ne'
  have dll := dl.log lp.ne'
  have dv := (dl.mul dll).inv (mul_ne_zero lp.ne' l₂.ne')
  have ds := (dv.const_mul β).const_add (1/2 : ℝ)
  have df := (((model_first (c := c) (β := β) hx).mul ds).div (hasDerivAt_id x) xp.ne')
  apply HasDerivAt.congr_of_eventuallyEq (f := fun y ↦ sqrtDoubleLog c β y * modelSlope β y / y) _ _
  · apply df.congr_deriv
    simp only [modelCurvature,modelSlope,logCorrection,Pi.mul_apply,Pi.inv_apply,id_eq]
    field_simp
    ring
  · filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (model_first hy).deriv

/-- The normalized second derivative tends to minus one quarter for every real beta. -/
theorem sqrtDoubleLog_curvature_limit {c β : ℝ} (hc : 0 < c) :
    Tendsto (fun x ↦ x^2 * deriv (deriv (sqrtDoubleLog c β)) x / sqrtDoubleLog c β x)
      atTop (𝓝 (-(1/4 : ℝ))) := by
  have hi := tendsto_log_atTop.inv_tendsto_atTop
  have hv := correction_limit
  have hs := slope_limit β
  have hk := ((hs.pow 2).sub hs).sub (((hv.const_mul β).mul (hi.add hv)))
  norm_num at hk
  apply hk.congr'
  filter_upwards [eventually_gt_atTop (exp 1),(sqrtDoubleLog_pos_le_id (β := β) hc).mono
    fun _ h ↦ h.1] with x hx hf
  rw [(model_second (c := c) (β := β) hx).deriv]
  have xp : 0 < x := (exp_pos _).trans hx
  change modelCurvature β x = _
  field_simp

/-- In particular the centered exact model has a convex channel tail. -/
theorem sqrtDoubleLog_concave_tail {c β : ℝ} (hc : 0 < c) :
    ∃ a : ℝ, ConcaveOn ℝ (Ici a) (sqrtDoubleLog c β) := by
  have hn := (sqrtDoubleLog_curvature_limit (β := β) hc).eventually_lt_const
    (show -(1/4 : ℝ) < 0 by norm_num)
  obtain ⟨a,ha⟩ := eventually_atTop.1 (((eventually_gt_atTop (exp 1)).and
    (sqrtDoubleLog_pos_le_id (β := β) hc)).and hn)
  refine ⟨a,concaveOn_of_deriv2_nonpos' (convex_Ici _) (fun x hx ↦
    (model_first (c := c) (β := β) (ha x hx).1.1).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (model_second (c := c) (β := β)
      (ha x hx).1.1).differentiableAt.differentiableWithinAt) ?_⟩
  intro x hx
  obtain ⟨⟨he,hpos,_⟩,hneg⟩ := ha x hx
  have xp : 0 < x := (exp_pos _).trans he
  change deriv (deriv _) x ≤ 0
  apply le_of_not_gt
  exact fun h ↦ (not_lt_of_ge (div_nonneg (mul_nonneg (sq_nonneg _) h.le) hpos.le)) hneg

/-- The exact model is positive with bounded slope on a sufficiently far tail. -/
theorem sqrtDoubleLog_lipschitz_tail {c β : ℝ} (hc : 0 < c) :
    ∃ a : ℝ, (∀ x ≥ a, 0 < sqrtDoubleLog c β x) ∧
      LipschitzOnWith 1 (sqrtDoubleLog c β) (Ici a) := by
  have hs := (slope_limit β).eventually (Ioo_mem_nhds (show (0 : ℝ) < 1/2 by norm_num)
    (show (1/2 : ℝ) < 1 by norm_num))
  obtain ⟨a,ha⟩ := eventually_atTop.1 (((eventually_gt_atTop (exp 1)).and
    (sqrtDoubleLog_pos_le_id (β := β) hc)).and hs)
  refine ⟨a,fun x hx ↦ (ha x hx).1.2.1, (convex_Ici _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (fun x hx ↦ (model_first (c := c) (β := β) (ha x hx).1.1).hasDerivWithinAt) ?_⟩
  intro x hx
  obtain ⟨⟨he,hpos,hxg⟩,hsl⟩ := ha x hx
  have xp := (exp_pos _).trans he
  change |sqrtDoubleLog c β x * modelSlope β x / x| ≤ 1
  rw [abs_of_nonneg (div_nonneg (mul_nonneg hpos.le hsl.1.le) xp.le)]
  apply (div_le_one xp).2
  exact (mul_le_of_le_one_right hpos.le hsl.2.le).trans hxg

end LambertianBilliards

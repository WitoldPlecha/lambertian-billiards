module

public import LambertianBilliards.Schur

/-! The upper energy estimate for the explicit two-section flux kernel. -/

@[expose] public section

open MeasureTheory Real Set
open scoped ENNReal

namespace LambertianBilliards

/-- Integral of the near-diagonal envelope with its exact logarithmic factor.
Writing the envelope as the inverse of a maximum avoids a removable endpoint value. -/
theorem integral_inv_max {c L : ℝ} (hc : 0 < c) (hL : c ≤ L) :
    (∫ h in 0..L, (max c h)⁻¹) = 1 + log (L / c) := by
  have hcont : Continuous (fun h : ℝ ↦ (max c h)⁻¹) :=
    (continuous_const.max continuous_id).inv₀ (fun h ↦ (hc.trans_le (le_max_left c h)).ne')
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 c) (hcont.intervalIntegrable c L)]
  have left : (∫ h in 0..c, (max c h)⁻¹) = ∫ _ in 0..c, c⁻¹ := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hc.le]; intro x hx; simp [max_eq_left hx.2]
  have right : (∫ h in c..L, (max c h)⁻¹) = ∫ h in c..L, h⁻¹ := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hL]; intro x hx; simp [max_eq_right hx.1]
  rw [left, right, integral_inv_of_pos hc (hc.trans_le hL)]
  simp [hc.ne']

private noncomputable def nearRow (x W : ℝ) :=
  (Ioc 0 (2 * x)).indicator fun y ↦ ENNReal.ofReal (4 * (max W |x - y|)⁻¹)

private noncomputable def leftRow (x : ℝ) :=
  (Ioc 0 x).indicator fun y ↦ ENNReal.ofReal (4 * (x ^ (-(1 / 2 : ℝ)) * y ^ (-(1 / 2 : ℝ))))

private noncomputable def rightRow (x : ℝ) :=
  (Ioi x).indicator fun y ↦ ENNReal.ofReal (4 * (x ^ (1 / 2 : ℝ) * y ^ (-(3 / 2 : ℝ))))

private theorem near_integral {x W : ℝ} (hW : 0 < W) (hx : W ≤ x) :
    (∫⁻ y, nearRow x W y) = ENNReal.ofReal (8 * (1 + log (x / W))) := by
  have hx' := hW.trans_le hx
  let f := fun h : ℝ ↦ (max W h)⁻¹
  let k := fun y : ℝ ↦ (max W |x - y|)⁻¹
  have hk : Continuous k := (continuous_const.max (continuous_const.sub continuous_id).abs).inv₀
    (fun y ↦ (hW.trans_le (le_max_left ..)).ne')
  rw [nearRow, lintegral_indicator measurableSet_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal (f := fun y ↦ 4 * k y)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (show 0 ≤ 2 * x by positivity)).1
        ((continuous_const.mul hk).intervalIntegrable _ _)) (ae_of_all _ (fun _ ↦ by
          dsimp [k]; positivity)),
    integral_const_mul, ← intervalIntegral.integral_of_le (show 0 ≤ 2 * x by positivity)]
  have hl : (∫ y in 0..x, k y) = ∫ h in 0..x, f h := by
    calc
      _ = ∫ y in 0..x, f (x - y) := by
        apply intervalIntegral.integral_congr; rw [uIcc_of_le hx'.le]
        intro y hy; simp [k, f, abs_of_nonneg (sub_nonneg.2 hy.2)]
      _ = _ := by simp [intervalIntegral.integral_comp_sub_left]
  have hr : (∫ y in x..2 * x, k y) = ∫ h in 0..x, f h := by
    calc
      _ = ∫ y in x..2 * x, f (y - x) := by
        apply intervalIntegral.integral_congr; rw [uIcc_of_le (by linarith)]
        intro y hy; simp [k, f, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 hy.1)]
      _ = _ := by rw [intervalIntegral.integral_comp_sub_right]; simp; ring_nf
  rw [← intervalIntegral.integral_add_adjacent_intervals (hk.intervalIntegrable 0 x)
    (hk.intervalIntegrable x (2 * x)),
    hl, hr, show (∫ h in 0..x, f h) = _ from integral_inv_max hW hx]
  congr 1; ring

private theorem left_integral {x : ℝ} (hx : 0 < x) : (∫⁻ y, leftRow x y) = 8 := by
  have hi : IntegrableOn (fun y : ℝ ↦ y ^ (-(1 / 2 : ℝ))) (Ioc 0 x) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).1
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  rw [leftRow, lintegral_indicator measurableSet_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal (f := fun y ↦ 4 * (x ^ (-(1 / 2 : ℝ)) * y ^
      (-(1 / 2 : ℝ))))
      ((hi.const_mul _).const_mul _) (ae_restrict_of_forall_mem measurableSet_Ioc (fun y hy ↦ by
        have := hy.1; positivity)), integral_const_mul, hardy_left_integral hx]
  norm_num

private theorem right_integral {x : ℝ} (hx : 0 < x) : (∫⁻ y, rightRow x y) = 8 := by
  have hi := integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hx
  rw [rightRow, lintegral_indicator measurableSet_Ioi,
    ← ofReal_integral_eq_lintegral_ofReal (f := fun y ↦ 4 * (x ^ (1 / 2 : ℝ) * y ^ (-(3 / 2 : ℝ))))
      ((hi.const_mul _).const_mul _) (ae_restrict_of_forall_mem measurableSet_Ioi (fun y hy ↦ by
        have := hx.trans hy; positivity)), integral_const_mul, hardy_right_integral hx]
  norm_num

private theorem weighted_row_point {W K x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hgx : 0 < W) (hnear : K ≤ 2 / max W |x - y|)
    (hfar : x ≠ y → K ≤ 2 / |x - y|) :
    ENNReal.ofReal (K * (√y)⁻¹ / (√x)⁻¹) ≤
      nearRow x W y + leftRow x y + rightRow x y := by
  have sx := sqrt_pos.2 hx
  have sy := sqrt_pos.2 hy
  rw [div_inv_eq_mul]
  by_cases hl : 2 * y ≤ x
  · apply le_trans _ (le_trans (le_add_self : leftRow x y ≤ nearRow x W y + leftRow x y)
      (le_self_add ..))
    have hyx : y < x := by linarith
    simp only [leftRow, Set.indicator_of_mem (show y ∈ Ioc 0 x from ⟨hy, hyx.le⟩)]
    apply ENNReal.ofReal_le_ofReal
    rw [rpow_neg hx.le, rpow_neg hy.le, ← sqrt_eq_rpow, ← sqrt_eq_rpow]
    specialize hfar hyx.ne'
    rw [abs_of_pos (sub_pos.mpr hyx)] at hfar
    have hK : K ≤ 4 / x :=
      hfar.trans (by apply (div_le_div_iff₀ (by linarith) hx).2; linarith)
    calc
      _ ≤ (4 / x) * (√y)⁻¹ * √x := by gcongr
      _ = _ := by field_simp; nlinarith [sq_sqrt hx.le]
  · by_cases hr : 2 * x < y
    · apply le_trans _ (le_add_self ..)
      simp only [rightRow, Set.indicator_of_mem (show y ∈ Ioi x by change x < y; linarith)]
      apply ENNReal.ofReal_le_ofReal
      have hyx : x < y := by linarith
      specialize hfar hyx.ne
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hyx)] at hfar
      have hK : K ≤ 4 / y :=
        hfar.trans (by apply (div_le_div_iff₀ (by linarith) hy).2; linarith)
      rw [show -(3 / 2 : ℝ) = -1 + -(1 / 2) by ring, rpow_add hy, rpow_neg_one, rpow_neg hy.le,
        ← sqrt_eq_rpow, ← sqrt_eq_rpow]
      calc
        _ ≤ (4 / y) * (√y)⁻¹ * √x := by gcongr
        _ = _ := by ring
    · apply le_trans _ (le_trans (le_self_add ..) (le_self_add ..))
      simp only [nearRow, Set.indicator_of_mem (show y ∈ Ioc 0 (2 * x) from ⟨hy, le_of_not_gt hr⟩)]
      apply ENNReal.ofReal_le_ofReal
      have hlen : √x ≤ 2 * √y := by nlinarith [sq_sqrt hx.le, sq_sqrt hy.le]
      have hm : 0 < max W |x - y| := hgx.trans_le (le_max_left ..)
      calc
        _ ≤ (2 / max W |x - y|) * (√y)⁻¹ * (2 * √y) := by gcongr
        _ = _ := by field_simp; norm_num

/-- Schur estimate for any symmetric normalized section kernel under the two-opening bound. -/
theorem section_bound_energy {g h : ℝ → ℝ} {K : ℝ → ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hK : Measurable (Function.uncurry K))
    (hh : Measurable h) (hpos : ∀ x ≥ a, 0 < g x) (hKn : ∀ x ≥ a, ∀ y ≥ a, 0 ≤ K x y)
    (hKs : ∀ x ≥ a, ∀ y ≥ a, K x y = K y x)
    (hb : ∀ x ≥ a, ∀ y ≥ a, K x y ≤ 2 / max (g x) |x - y|) :
    pairIntegral (Ici a) (fun x y ↦ ENNReal.ofReal (K x y * h x * h y)) ≤
      ∫⁻ x in Ici a, ENNReal.ofReal (h x ^ 2)
        * ENNReal.ofReal (24 * (1 + max 0 (log (x / g x)))) := by
  apply schur_bound (p := fun x ↦ (√x)⁻¹) measurableSet_Ici _ hh (by fun_prop)
    (fun x hx ↦ inv_pos.2 (sqrt_pos.2 (ha.trans_le hx)))
    hKn hKs
  · intro x hx
    have hx' := ha.trans_le hx
    have hW := hpos x hx
    let W := min (g x) x
    have hW' : 0 < W := lt_min hW hx'
    have hweight : log (x / W) = max 0 (log (x / g x)) := by
      rcases le_total (g x) x with hh | hh
      · simp [W, min_eq_left hh, max_eq_right (log_nonneg ((one_le_div hW).2 hh))]
      · simp [W, min_eq_right hh, div_self hx'.ne',
          max_eq_left (log_nonpos (div_nonneg hx'.le hW.le) ((div_le_one hW).2 hh))]
    let f := nearRow x W
    let l := leftRow x
    let r := rightRow x
    have hf : Measurable f := Measurable.indicator (by fun_prop) measurableSet_Ioc
    have hl : Measurable l := Measurable.indicator (by fun_prop) measurableSet_Ioc
    calc
      _ ≤ ∫⁻ y in Ici a, f y + l y + r y := setLIntegral_mono' measurableSet_Ici fun y hy ↦
        weighted_row_point hx' (ha.trans_le hy) hW'
          ((hb x hx y hy).trans (div_le_div_of_nonneg_left (by norm_num)
            (hW'.trans_le (le_max_left ..)) (max_le_max_right _ (min_le_left ..))))
          (fun hxy ↦ (hb x hx y hy).trans (div_le_div_of_nonneg_left (by norm_num)
            (abs_pos.2 (sub_ne_zero.2 hxy)) (le_max_right ..)))
      _ ≤ ∫⁻ y, f y + l y + r y := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (8 * (1 + max 0 (log (x / g x)))) + 8 + 8 := by
        rw [lintegral_add_left (f := fun y ↦ f y + l y) (hf.add hl), lintegral_add_left hf,
          near_integral hW' (min_le_right ..), hweight, left_integral hx', right_integral hx']
      _ ≤ _ := by
        rw [← ENNReal.ofReal_ofNat (n := 8)]
        have hlog := le_max_left (0 : ℝ) (log (x / g x))
        rw [← ENNReal.ofReal_add (by positivity) (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
  · exact hK

end LambertianBilliards

module

public import LambertianBilliards.WidthRecurrence

/-! When a single flight cannot cross distant sections, the energy weight loses its logarithm. -/

@[expose] public section
open Set MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal
namespace LambertianBilliards

private noncomputable def shortMajorant (g : ℝ → ℝ) (x y : ℝ) : ℝ :=
  if |x-y| ≤ min (g x) (g y) then openingMajorant g x y else 0

private theorem shortMajorant_row {g : ℝ → ℝ} {a x : ℝ} (hx : 0 < g x) :
    (∫⁻ y in Ici a, ENNReal.ofReal (shortMajorant g x y)) ≤ ENNReal.ofReal 24 := by
  let B := Icc (x-g x) (x+g x)
  calc
    _ ≤ ∫⁻ y in Ici a, B.indicator (fun _ ↦ ENNReal.ofReal (2 / g x)) y := by
      apply lintegral_mono; intro y
      change ENNReal.ofReal (shortMajorant g x y) ≤ B.indicator _ y
      by_cases h : |x-y| ≤ min (g x) (g y)
      · have hh := abs_le.1 (h.trans (min_le_left ..))
        have hy : y ∈ B := ⟨by linarith [hh.2],by linarith [hh.1]⟩
        simp only [indicator_of_mem hy,shortMajorant,ite_eq_left h,openingMajorant]
        exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (by norm_num) hx
          ((le_max_left _ _).trans (le_max_left _ _)))
      · simp [shortMajorant,h]
    _ ≤ ∫⁻ y, B.indicator (fun _ ↦ ENNReal.ofReal (2 / g x)) y :=
      setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal 4 := by
      rw [lintegral_indicator measurableSet_Icc,setLIntegral_const,Real.volume_Icc,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp; ring
    _ ≤ _ := by norm_num

theorem small_cutoffs_of_short_crossings {S : Type*} [MeasurableSpace S]
    {J : Measure (S × S)} [SFinite J] (hs : J.map Prod.swap = J)
    {X : S → ℝ} (hX : Measurable X) {a b : ℝ} (hab : a ≤ b)
    {g : ℝ → ℝ} (hm : Measurable g) (hc : ContinuousOn g (Ici a)) (hp : ∀ x ≥ a, 0 < g x)
    (flux : ∀ s ≥ a, ∀ t ≥ a, s ≠ t → J (crossing X s t) ≤
      ENNReal.ofReal (2 * min (min (g s) (g t)) (g s * g t / |s - t|)))
    (short : ∀ s ≥ a, ∀ t ≥ a, min (g s) (g t) < |s - t| → J (crossing X s t) = 0)
    (div : ¬FiniteWidthResistance g) {ε : ℝ} (hε : 0 < ε) :
    ∃ R > b, ∃ v : ℝ → ℝ, Measurable v ∧ (∀ x, v x ∈ Icc 0 1) ∧
      (∀ x ≤ b, v x = 1) ∧ (∀ x ≥ R, v x = 0) ∧ flightEnergy J (v ∘ X) < ENNReal.ofReal ε := by
  apply small_flight_tests_of_weight_bound J hab (g := g) (q := fun _ ↦ 1)
    (by fun_prop) hp (by simp) (by
      simpa only [mul_one] using (show ContinuousOn (fun x ↦ g x ^ 2) (Ici a) from hc.pow 2))
    _ (by simpa [FiniteWidthResistance] using div) hε
  intro f v hf hn hd
  let K := shortMajorant g
  have hK : Measurable (Function.uncurry K) := by
    unfold K Function.uncurry shortMajorant openingMajorant
    apply Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) <;> fun_prop
  have hKs : ∀ x ≥ a, ∀ y ≥ a, K x y = K y x := by
    intro x _ y _; simp only [K,shortMajorant,openingMajorant,abs_sub_comm x y,
      min_comm (g x) (g y),max_comm (g x) (g y)]
  have hKn : ∀ x ≥ a, ∀ y ≥ a, 0 ≤ K x y := by
    intro x hx y _; unfold K shortMajorant openingMajorant
    split
    · exact div_nonneg (by norm_num) ((hp x hx).le.trans ((le_max_left ..).trans (le_max_left ..)))
    · rfl
  apply upper_flight_energy_of_pair_estimate J hs hX hf (K := K) _ hn _ hd
  · apply schur_bound measurableSet_Ici hK (hm.mul hf) (p := fun _ ↦ 1) measurable_const
      (fun _ _ ↦ zero_lt_one) hKn hKs
    intro x hx
    simpa only [div_one,mul_one] using shortMajorant_row (a := a) (hp x hx)
  · intro s hs' t ht' hst
    by_cases h : |s - t| ≤ min (g s) (g t)
    · simpa only [K,shortMajorant,ite_eq_left h,openingMajorant_mul (hp s hs') (hp t ht') hst]
        using flux s hs' t ht' hst
    · rw [short s hs' t ht' (lt_of_not_ge h)]; exact zero_le

end LambertianBilliards

module

public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Tactic

/-! The elementary block estimate. Bisecting the chord between two arguments
gives the same dyadic scales as partitioning the interval into cells. All
energy integrals take values in the extended nonnegative reals. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace LambertianBilliards

noncomputable def pairIntegral (I : Set ℝ) (f : ℝ → ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x in I, ∫⁻ y in I, f x y

theorem pairIntegral_mono {I : Set ℝ} (hI : MeasurableSet I) {f g : ℝ → ℝ → ℝ≥0∞}
    (h : ∀ x ∈ I, ∀ y ∈ I, f x y ≤ g x y) : pairIntegral I f ≤ pairIntegral I g :=
  setLIntegral_mono' hI fun x hx ↦ setLIntegral_mono' hI (h x hx)

theorem pairIntegral_const_mul (I : Set ℝ) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (f : ℝ → ℝ → ℝ≥0∞) :
    pairIntegral I (fun x y ↦ c * f x y) = c * pairIntegral I f := by
  simp [pairIntegral, lintegral_const_mul' _ _ hc]

theorem pairIntegral_add (I : Set ℝ) (f g : ℝ → ℝ → ℝ≥0∞)
    (hf : Measurable (Function.uncurry f)) :
    pairIntegral I (fun x y ↦ f x y + g x y) = pairIntegral I f + pairIntegral I g := by
  unfold pairIntegral
  have hm : Measurable (fun x ↦ ∫⁻ y in I, f x y) := hf.lintegral_prod_right'
  rw [← lintegral_add_left hm (fun x ↦ ∫⁻ y in I, g x y)]
  apply lintegral_congr
  intro x
  exact lintegral_add_left (show Measurable (f x) from hf.comp (measurable_const.prodMk
    measurable_id)) _

theorem pairIntegral_swap (I : Set ℝ) (f : ℝ → ℝ → ℝ≥0∞)
    (hf : Measurable (Function.uncurry f)) :
    pairIntegral I (fun x y ↦ f y x) = pairIntegral I f :=
  (lintegral_lintegral_swap hf.aemeasurable).symm

noncomputable def truncatedSq (u : ℝ → ℝ) (r x y : ℝ) : ℝ≥0∞ :=
  if |x - y| ≤ r then ENNReal.ofReal ((u x - u y) ^ 2) else 0

theorem truncatedSq_measurable {u : ℝ → ℝ} (hu : Measurable u) (r : ℝ) :
    Measurable (Function.uncurry (truncatedSq u r)) := by
  unfold Function.uncurry truncatedSq
  apply Measurable.ite (measurableSet_le (by fun_prop) measurable_const) <;> fun_prop

noncomputable def incrementMass (I : Set ℝ) (u : ℝ → ℝ) (r : ℝ) : ℝ≥0∞ :=
  pairIntegral I (truncatedSq u r)

/-- Substitution in one end of a chord. The midpoint remains in the interval. -/
private theorem midpoint_integral_le {a b x : ℝ} (hx : x ∈ Icc a b) (f : ℝ → ℝ≥0∞) :
    (∫⁻ y in Icc a b, f ((x + y) / 2)) ≤ 2 * ∫⁻ z in Icc a b, f z := by
  let m := fun y : ℝ ↦ (x + y) / 2
  have hd : ∀ y ∈ Icc a b, HasDerivWithinAt m (1 / 2) (Icc a b) y := by
    intro y _
    convert (((hasDerivAt_const y x).add (hasDerivAt_id y)).div_const 2).hasDerivWithinAt using
      1 <;> norm_num [m]
  have hi : InjOn m (Icc a b) := by intro y _ z _ h; dsimp [m] at h; linarith
  have hsub : m '' Icc a b ⊆ Icc a b := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨by dsimp [m]; linarith [hx.1, hy.1], by dsimp [m]; linarith [hx.2, hy.2]⟩
  have he := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc hd hi f
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at he
  calc
    _ = 2 * ∫⁻ z in m '' Icc a b, f z := by rw [he, ← mul_assoc,
      show 2 * ENNReal.ofReal |(1 : ℝ) / 2| = 1 by
      rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]; norm_num, one_mul]
    _ ≤ _ := by exact mul_le_mul_right (lintegral_mono_set hsub) _

/-- Passing from a distance cutoff to half that cutoff costs at most eight. -/
theorem incrementMass_halve (a b r : ℝ) {u : ℝ → ℝ} (hu : Measurable u) :
    incrementMass (Icc a b) u r ≤ 8 * incrementMass (Icc a b) u (r / 2) := by
  let f := fun x y : ℝ ↦ truncatedSq u (r / 2) x ((x + y) / 2)
  have hf : Measurable (Function.uncurry f) := by
    exact (truncatedSq_measurable hu _).comp (measurable_fst.prodMk (by fun_prop : Measurable
      (fun p : ℝ × ℝ ↦ (p.1 + p.2) / 2)))
  have hpair : pairIntegral (Icc a b) f ≤ 2 * incrementMass (Icc a b) u (r / 2) := by
    unfold pairIntegral incrementMass
    rw [pairIntegral, ← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
    exact setLIntegral_mono' measurableSet_Icc fun x hx ↦ midpoint_integral_le hx (truncatedSq u
      (r / 2) x)
  calc
    _ ≤ pairIntegral (Icc a b) (fun x y ↦ 2 * (f x y + f y x)) := by
      refine pairIntegral_mono measurableSet_Icc fun x _ y _ ↦ ?_
      by_cases h : |x - y| ≤ r
      · have h₁ : |x - (x + y) / 2| ≤ r / 2 := by
          rw [show x - (x + y) / 2 = (x - y) / 2 by ring, abs_div]; norm_num; linarith
        have h₂ : |y - (y + x) / 2| ≤ r / 2 := by
          rw [show y - (y + x) / 2 = (y - x) / 2 by ring, abs_div,
            abs_sub_comm y x]; norm_num; linarith
        simp only [f, truncatedSq, h, h₁, h₂, ↓reduceIte]
        rw [add_comm y x]
        rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
          ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (u x + u y - 2 * u ((x + y) / 2))])
      · simp [truncatedSq, h]
    _ = 2 * (pairIntegral (Icc a b) f + pairIntegral (Icc a b) f) := by
      rw [pairIntegral_const_mul _ _ (by norm_num), pairIntegral_add _ _ _ hf,
        pairIntegral_swap _ f hf]
    _ ≤ 2 * (2 * incrementMass (Icc a b) u (r / 2) + 2 * incrementMass (Icc a b) u (r / 2)) := by
      gcongr
    _ = _ := by ring

private theorem incrementMass_dyadic (a b D : ℝ) {u : ℝ → ℝ} (hu : Measurable u) (j : ℕ) :
    incrementMass (Icc a b) u D ≤ (8 : ℝ≥0∞) ^ j * incrementMass (Icc a b) u (D / 2 ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := incrementMass_halve a b (D / 2 ^ j) hu
    calc
      _ ≤ _ := ih
      _ ≤ (8 : ℝ≥0∞) ^ j * (8 * incrementMass (Icc a b) u (D / 2 ^ j / 2)) := by gcongr
      _ = _ := by rw [pow_succ, pow_succ, div_div, mul_assoc]

private noncomputable def scaleWeight (D r : ℝ) (j : ℕ) : ℝ :=
  if r ≤ D / 2 ^ j then 8 ^ j else 0

private theorem sum_scaleWeight (D W r : ℝ) (hW : 0 < W) (hr : 0 ≤ r)
    (n : ℕ) (hn : (2 : ℝ) ^ n * W ≤ D) :
    ∑ j ∈ Finset.range (n + 1), scaleWeight D r j ≤ 16 * D ^ 3 / (W + r) ^ 3 := by
  have hwhole (k : ℕ) : ∑ j ∈ Finset.range (k + 1), (8 : ℝ) ^ j ≤ 2 * 8 ^ k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ]
      linarith [pow_pos (by norm_num : (0 : ℝ) < 8) k]
  have hall (k : ℕ) (hk : (2 : ℝ) ^ k * W ≤ D) (h : r ≤ D / 2 ^ k) :
      ∑ j ∈ Finset.range (k + 1), scaleWeight D r j ≤ 16 * D ^ 3 / (W + r) ^ 3 := by
    refine le_trans (Finset.sum_le_sum (g := fun j ↦ (8 : ℝ) ^ j) fun j _ ↦
      ?_) ((hwhole k).trans ?_)
    · unfold scaleWeight
      split
      · exact le_rfl
      · positivity
    · apply (le_div_iff₀ (by positivity)).2
      have h' := (le_div_iff₀ (by positivity)).1 h
      have hh : (2 : ℝ) ^ k * (W + r) ≤ 2 * D := by nlinarith
      have hc := pow_le_pow_left₀ (by positivity) hh 3
      have he : (8 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 3 := by
        rw [← pow_mul, Nat.mul_comm, pow_mul]
        norm_num
      rw [he]; nlinarith [hc]
  induction n with
  | zero =>
    by_cases h : r ≤ D / 2 ^ 0
    · exact hall 0 hn h
    · have hD : 0 < D := lt_of_lt_of_le hW (by simpa using hn)
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, scaleWeight, ite_eq_right h]
      positivity
  | succ n ih =>
    by_cases h : r ≤ D / 2 ^ (n + 1)
    · exact hall _ hn h
    · rw [Finset.sum_range_succ, show scaleWeight D r (n + 1) = 0 by simp [scaleWeight, h],
        add_zero]
      apply ih
      rw [pow_succ] at hn
      nlinarith [mul_pos (pow_pos (by norm_num : (0 : ℝ) < 2) n) hW]

/-- The regularized one-dimensional energy, without the factor W² from the flight kernel. -/
noncomputable def blockEnergy (I : Set ℝ) (W : ℝ) (u : ℝ → ℝ) : ℝ≥0∞ :=
  pairIntegral I fun x y ↦ ENNReal.ofReal ((u x - u y) ^ 2 / (W + |x - y|) ^ 3)

private theorem pair_sum (I : Set ℝ) (n : ℕ) (f : ℕ → ℝ → ℝ → ℝ≥0∞)
    (hf : ∀ j, Measurable (Function.uncurry (f j))) :
    pairIntegral I (fun x y ↦ ∑ j ∈ Finset.range n, f j x y) =
      ∑ j ∈ Finset.range n, pairIntegral I (f j) := by
  induction n with
  | zero => simp [pairIntegral]
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    have hp := pairIntegral_add I (f n) (fun x y ↦ ∑ j ∈ Finset.range n, f j x y) (hf n)
    simpa only [add_comm, ih] using hp

/-- Analytic core of the block inequality, in pairwise variance form.
The constant is uniform in the interval, its length D, and the cutoff W. -/
theorem logarithmic_block (a : ℝ) {D W : ℝ} (hW : 0 < W) (hWD : W ≤ D)
    {u : ℝ → ℝ} (hu : Measurable u) :
    ENNReal.ofReal (Real.log (D / W) / Real.log 2) * incrementMass (Icc a (a + D)) u D ≤
      ENNReal.ofReal (16 * D ^ 3) * blockEnergy (Icc a (a + D)) W u := by
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near ((one_le_div hW).2 hWD) (by norm_num : (1 : ℝ) < 2)
  let I := Icc a (a + D)
  let f := fun j x y ↦ (8 : ℝ≥0∞) ^ j * truncatedSq u (D / 2 ^ j) x y
  have hf (j : ℕ) : Measurable (Function.uncurry (f j)) :=
    measurable_const.mul (truncatedSq_measurable hu _)
  have hlog : Real.log (D / W) / Real.log 2 ≤ (n + 1 : ℕ) := by
    apply (div_le_iff₀ (Real.log_pos (by norm_num))).2
    simpa only [Real.log_pow] using Real.log_le_log (div_pos (hW.trans_le hWD) hW) hn'.le
  calc
    _ ≤ (n + 1 : ℕ) * incrementMass I u D := by
      apply mul_le_mul_left _ _
      simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hlog
    _ = ∑ j ∈ Finset.range (n + 1), incrementMass I u D := by simp
    _ ≤ ∑ j ∈ Finset.range (n + 1), pairIntegral I (f j) := by
      apply Finset.sum_le_sum
      intro j _
      simpa [f, pairIntegral_const_mul _ _ (by finiteness : (8 : ℝ≥0∞) ^ j ≠ ⊤),
        incrementMass] using
        incrementMass_dyadic a (a + D) D hu j
    _ = pairIntegral I (fun x y ↦ ∑ j ∈ Finset.range (n + 1), f j x y) := (pair_sum I _ f hf).symm
    _ ≤ pairIntegral I (fun x y ↦ ENNReal.ofReal (16 * D ^ 3) *
          ENNReal.ofReal ((u x - u y) ^ 2 / (W + |x - y|) ^ 3)) := by
      refine pairIntegral_mono measurableSet_Icc fun x _ y _ ↦ ?_
      let v := (u x - u y) ^ 2
      have hv : 0 ≤ v := sq_nonneg _
      have hw (j : ℕ) : 0 ≤ scaleWeight D |x - y| j := by unfold scaleWeight; split <;> positivity
      have he (j : ℕ) : f j x y = ENNReal.ofReal (scaleWeight D |x - y| j * v) := by
        dsimp [f, truncatedSq, scaleWeight, v]
        split <;> simp [ENNReal.ofReal_mul]
      simp_rw [he]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg (hw j) hv),
        ← ENNReal.ofReal_mul (by have := hW.trans_le hWD; positivity), ← Finset.sum_mul]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (16 * D ^ 3 / (W + |x - y|) ^ 3) * v := by
          exact mul_le_mul_of_nonneg_right (sum_scaleWeight _ _ _ hW (abs_nonneg _) n
            ((le_div_iff₀ hW).1 hn)) hv
        _ = _ := by dsimp [v]; ring
    _ = _ := pairIntegral_const_mul _ _ ENNReal.ofReal_ne_top _

end LambertianBilliards

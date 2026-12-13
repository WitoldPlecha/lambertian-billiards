module

public import LambertianBilliards.RadialTests
public import LambertianBilliards.HarmonicEnergy

/-! The analytic and probabilistic recurrence argument for an abstract two-section bound. -/

@[expose] public section

open Set Filter Real MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace LambertianBilliards

/-- The bound for lines through two openings divided by the product of the half-widths. -/
noncomputable def openingMajorant (g : ℝ → ℝ) (x y : ℝ) : ℝ :=
  2 / max (max (g x) (g y)) |x - y|

theorem openingMajorant_mul {g : ℝ → ℝ} {x y : ℝ} (hx : 0 < g x) (hy : 0 < g y) (hxy : x ≠ y) :
    openingMajorant g x y * (g x * g y) = 2 * min (min (g x) (g y)) (g x * g y / |x - y|) := by
  let d := |x - y|
  have hd : 0 < d := abs_pos.2 (sub_ne_zero.2 hxy)
  have hc (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) :
      2 / max b d * (a * b) = 2 * min a (a * b / d) := by
    by_cases hh : b ≤ d
    · have hh' : a * b / d ≤ a := (div_le_iff₀ hd).2 (by gcongr)
      rw [max_eq_right hh, min_eq_right hh']; ring
    · have hh' : a ≤ a * b / d := (le_div_iff₀ hd).2 (by gcongr; exact le_of_not_ge hh)
      rw [max_eq_left (le_of_not_ge hh), min_eq_left hh']; field_simp
  rcases le_total (g x) (g y) with h | h
  · simpa only [openingMajorant, max_eq_right h, min_eq_left h] using hc (g x) (g y) hx hy h
  · simpa only [openingMajorant, max_eq_left h, min_eq_right h, mul_comm (g y) (g x)]
      using hc (g y) (g x) hy hx h

variable {S : Type*} [MeasurableSpace S]

/-- Small-energy cutoffs from the width integral alone once the geometric flux bound
is available. The two walls need not be symmetric and there is no bound g(x) ≤ x. -/
theorem small_width_cutoffs {J : Measure (S × S)} [SFinite J] (hs : J.map Prod.swap = J)
    {X : S → ℝ} (hX : Measurable X) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {g : ℝ → ℝ} (hm : Measurable g) (hc : ContinuousOn g (Ici a)) (hp : ∀ t ≥ a, 0 < g t)
    (hflux : ∀ s ≥ a, ∀ t ≥ a, s ≠ t → J (crossing X s t) ≤
      ENNReal.ofReal (2 * min (min (g s) (g t)) (g s * g t / |s - t|)))
    (ht : ¬FiniteWidthTest g) {ε : ℝ} (hε : 0 < ε) :
    ∃ R > b, ∃ v : ℝ → ℝ, Measurable v ∧ (∀ x, v x ∈ Icc 0 1) ∧
      (∀ x ≤ b, v x = 1) ∧ (∀ x ≥ R, v x = 0) ∧ flightEnergy J (v ∘ X) < ENNReal.ofReal ε := by
  have hw : ContinuousOn (widthWeight g) (Ici a) := by
    unfold widthWeight
    fun_prop (disch := first | exact fun x hx ↦ (hp x hx).ne' |
      exact fun x hx ↦ (div_pos (ha.trans_le hx) (hp x hx)).ne')
  apply small_flight_tests_of_section_bound J hs hX ha hab hm hp hw (K := openingMajorant g)
  · unfold Function.uncurry openingMajorant; fun_prop
  · intro x hx y hy
    unfold openingMajorant
    exact div_nonneg (by norm_num) ((hp x hx).le.trans ((le_max_left ..).trans (le_max_left ..)))
  · intro x hx y hy
    simp only [openingMajorant, max_comm (g x) (g y), abs_sub_comm x y]
  · intro x hx y hy
    exact div_le_div_of_nonneg_left (by norm_num) ((hp x hx).trans_le (le_max_left ..))
      (max_le_max_right _ (le_max_left ..))
  · intro s hs' t ht' hst
    rw [openingMajorant_mul (hp s hs') (hp t ht') hst]
    exact hflux s hs' t ht' hst
  · exact ht
  · exact hε

/-- Recurrent visits from a family of radial cutoffs of arbitrarily small energy. -/
theorem recurrence_of_radial_cutoffs {μ : Measure S} [SFinite μ] {P : Kernel S S}
    [IsMarkovKernel P] (hs : (μ ⊗ₘ P).map Prod.swap = μ ⊗ₘ P)
    (hcomm : ∀ q : S → ℝ, Measurable q → (∀ᵐ w ∂(μ ⊗ₘ P), q w.1 = q w.2) →
      ∃ c : ℝ, ∀ᵐ x ∂μ, q x = c)
    (hac : ∀ x, P x ≪ μ) {X : S → ℝ} (hX : Measurable X)
    (hfinite : ∀ R : ℝ, μ {x | X x ≤ R} ≠ ⊤)
    {a : ℝ} (hcut : ∀ b ≥ a, ∀ ε > (0 : ℝ), ∃ R > b, ∃ v : ℝ → ℝ,
      Measurable v ∧ (∀ x, v x ∈ Icc 0 1) ∧ (∀ x ≤ b, v x = 1) ∧
      (∀ x ≥ R, v x = 0) ∧ flightEnergy (μ ⊗ₘ P) (v ∘ X) < ENNReal.ofReal ε)
    {B : Set S} (hB : MeasurableSet B) (hpos : 0 < μ B) (z : S) :
    ∀ᵐ ω ∂chainLaw P z, ∀ m, ∃ i ≥ m, ω i ∈ B := by
  have hcuts (n : ℕ) := hcut (a+n)
    (show a ≤ a + n by exact le_add_of_nonneg_right (Nat.cast_nonneg n))
    _ (show 0 < ((n : ℝ) + 1)⁻¹ by positivity)
  choose R hR v hmeas hb hl hr he using hcuts
  apply frequent_hits_of_small_energy hs hcomm hac (fun n ↦ v n ∘ X)
    (fun n ↦ (hmeas n).comp hX) (fun n x ↦ hb n (X x)) _ _ _ hB hpos z
  · intro n
    let C := {x | X x ≤ R n}
    have hC : MeasurableSet C := measurableSet_le hX measurable_const
    have hi : Integrable (C.indicator (fun _ ↦ (1 : ℝ))) μ :=
      (integrable_indicator_iff hC).2 (integrableOn_const (hfinite _))
    apply hi.mono' ((hmeas n).comp hX).aestronglyMeasurable (ae_of_all _ (fun x ↦ ?_))
    rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (hb n (X x)).1]
    by_cases hx : x ∈ C
    · rw [indicator_of_mem hx]; exact (hb n (X x)).2
    · rw [indicator_of_notMem hx, hr n _ (le_of_lt (lt_of_not_ge hx))]
  · intro x
    apply tendsto_const_nhds.congr'
    obtain ⟨k, hk⟩ := exists_nat_gt (X x - a)
    filter_upwards [eventually_ge_atTop k] with n hn
    have hkn : (k : ℝ) ≤ n := by exact_mod_cast hn
    exact (hl n _ (by linarith)).symm
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds _
      (Eventually.of_forall (fun _ ↦ zero_le)) (Eventually.of_forall (fun n ↦ (he n).le))
    have hep : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
    simpa only [ENNReal.ofReal_zero, Function.comp_def, Pi.inv_apply] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hep.inv_tendsto_atTop

/-- Probabilistic conclusion of the general recurrence criterion. The hypotheses on
crossings, communication, and rows are explicit geometric obligations for a billiard. -/
theorem width_recurrence_of_crossing_bound {μ : Measure S} [SFinite μ] {P : Kernel S S}
    [IsMarkovKernel P] (hs : (μ ⊗ₘ P).map Prod.swap = μ ⊗ₘ P)
    (hcomm : ∀ q : S → ℝ, Measurable q → (∀ᵐ w ∂(μ ⊗ₘ P), q w.1 = q w.2) →
      ∃ c : ℝ, ∀ᵐ x ∂μ, q x = c)
    (hac : ∀ x, P x ≪ μ) {X : S → ℝ} (hX : Measurable X)
    (hfinite : ∀ R : ℝ, μ {x | X x ≤ R} ≠ ⊤)
    {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ} (hm : Measurable g) (hc : ContinuousOn g (Ici a))
    (hp : ∀ t ≥ a, 0 < g t)
    (hflux : ∀ s ≥ a, ∀ t ≥ a, s ≠ t → (μ ⊗ₘ P) (crossing X s t) ≤
      ENNReal.ofReal (2 * min (min (g s) (g t)) (g s * g t / |s - t|)))
    (ht : ¬FiniteWidthTest g) {B : Set S} (hB : MeasurableSet B) (hpos : 0 < μ B) (z : S) :
    ∀ᵐ ω ∂chainLaw P z, ∀ m, ∃ i ≥ m, ω i ∈ B := by
  exact recurrence_of_radial_cutoffs hs hcomm hac hX hfinite
    (fun _ hb _ hε ↦ small_width_cutoffs hs hX ha hb hm hc hp hflux ht hε) hB hpos z

end LambertianBilliards

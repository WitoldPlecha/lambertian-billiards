module

public import LambertianBilliards.FlightEnergy
public import LambertianBilliards.HittingLaw
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Testing the avoidance probability against small-energy cutoffs on a reversible chain. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace LambertianBilliards

variable {S : Type*} [MeasurableSpace S]

theorem integrable_cutoff_term {J : Measure (S × S)} {v q : S → ℝ}
    (hv : Measurable v) (hq : Measurable q) (hbound : ∀ x, v x ∈ Icc 0 1)
    (hqi : ∀ x, q x ∈ Icc 0 1) (hC : Integrable (fun p : S × S ↦ v p.1) J) :
    Integrable (fun p : S × S ↦ v p.1 ^ 2 * q p.1 * (q p.1 - q p.2)) J := by
  apply hC.mono' (by fun_prop)
  apply ae_of_all
  intro p
  rw [Real.norm_eq_abs, abs_le]
  have hle : v p.1 ^ 2 * q p.1 ≤ v p.1 := by
    calc
      _ ≤ v p.1 ^ 2 * 1 := mul_le_mul_of_nonneg_left (hqi _).2 (sq_nonneg _)
      _ ≤ v p.1 := by nlinarith [mul_nonneg (hbound p.1).1 (sub_nonneg.mpr (hbound p.1).2)]
  have h₀ : 0 ≤ v p.1 ^ 2 * q p.1 := mul_nonneg (sq_nonneg _) (hqi _).1
  constructor <;> nlinarith [mul_nonneg h₀ (show 0 ≤ 1 + (q p.1 - q p.2) by
    linarith [(hqi p.1).1, (hqi p.2).2]),
    mul_nonneg h₀ (show 0 ≤ 1 - (q p.1 - q p.2) by linarith [(hqi p.1).2, (hqi p.2).1])]

theorem cutoff_product_energy {J : Measure (S × S)} (hsym : J.map Prod.swap = J) {v q : S → ℝ}
    (hv : Measurable v) (hq : Measurable q) (hbound : ∀ x, v x ∈ Icc 0 1)
    (hqi : ∀ x, q x ∈ Icc 0 1) (hC : Integrable (fun p : S × S ↦ v p.1) J)
    (hzero : (∫ p : S × S, v p.1 ^ 2 * q p.1 * (q p.1 - q p.2) ∂J) = 0) :
    flightEnergy J (fun x ↦ v x * q x) ≤ flightEnergy J v := by
  have hs : MeasurePreserving Prod.swap J J := ⟨measurable_swap, hsym⟩
  have hCs : Integrable (fun p : S × S ↦ v p.2) J := hs.integrable_comp_of_integrable hC
  let F := fun p : S × S ↦ v p.1 ^ 2 * q p.1 * (q p.1 - q p.2)
  change (∫ p, F p ∂J) = 0 at hzero
  have hi : Integrable F J := integrable_cutoff_term hv hq hbound hqi hC
  let sqJump := fun (u : S → ℝ) (p : S × S) ↦ (u p.1 - u p.2) ^ 2
  have hj (u : S → ℝ) (hu : Measurable u) (hu₀ : ∀ x, 0 ≤ u x) (huv : ∀ x, u x ≤ v x) :
      Integrable (sqJump u) J := (hC.add hCs).mono' (by unfold sqJump; fun_prop)
        (ae_of_all _ fun p ↦ by
    change ‖(u p.1 - u p.2) ^ 2‖ ≤ v p.1 + v p.2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h₁ := (huv p.1).trans (hbound _).2
    have h₂ := (huv p.2).trans (hbound _).2
    have hc₁ := huv p.1
    have hc₂ := huv p.2
    nlinarith [mul_nonneg (hu₀ p.1) (hu₀ p.2), mul_nonneg (hu₀ p.1) (sub_nonneg.mpr h₁),
      mul_nonneg (hu₀ p.2) (sub_nonneg.mpr h₂)])
  let u := fun x ↦ v x * q x
  have hju := hj u (hv.mul hq) (fun x ↦ mul_nonneg (hbound x).1 (hqi x).1) (fun x ↦ by
    simpa [u] using mul_le_mul_of_nonneg_left (hqi x).2 (hbound x).1)
  have hjv := hj v hv (fun x ↦ (hbound x).1) (fun _ ↦ le_rfl)
  have his := hs.integrable_comp_of_integrable hi
  have hsum := integral_mono (μ := J) hju ((hjv.add hi).add his) (fun p ↦ by
    change (v p.1 * q p.1 - v p.2 * q p.2) ^ 2 ≤ (v p.1 - v p.2) ^ 2 + F p + F p.swap
    have hqq := mul_le_mul (hqi p.1).2 (hqi p.2).2 (hqi p.2).1 zero_le_one
    dsimp [F]; nlinarith [mul_nonneg (sq_nonneg (v p.1 - v p.2)) (show 0 ≤ 1 - q p.1 * q p.2 by
      linarith)])
  simp only [Pi.add_apply] at hsum
  rw [integral_add (f := fun p ↦ sqJump v p + F p) (hjv.add hi) his, integral_add hjv hi, show (∫ a,
    (F ∘ Prod.swap) a ∂J) = _ from hs.integral_comp MeasurableEquiv.prodComm.measurableEmbedding F,
    hzero, add_zero, add_zero] at hsum
  change 2⁻¹ * (∫⁻ p, ENNReal.ofReal (sqJump u p) ∂J) ≤ 2⁻¹ * ∫⁻ p, ENNReal.ofReal (sqJump v p) ∂J
  rw [← ofReal_integral_eq_lintegral_ofReal hju (ae_of_all _ fun p ↦ sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hjv (ae_of_all _ fun p ↦ sq_nonneg _)]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hsum) _

theorem cutoff_avoidTarget_energy {μ : Measure S} [SFinite μ] {P : Kernel S S} [IsMarkovKernel P]
    (hs : (μ ⊗ₘ P).map Prod.swap = μ ⊗ₘ P) {B : Set S} (hB : MeasurableSet B)
    {v : S → ℝ} (hv : Measurable v) (hb : ∀ x, v x ∈ Icc 0 1) (hi : Integrable v μ) :
    flightEnergy (μ ⊗ₘ P) (fun x ↦ v x * avoidTarget P B x) ≤ flightEnergy (μ ⊗ₘ P) v := by
  let q := avoidTarget P B
  have hq := avoidTarget_meas P hB
  have hqi := avoidTarget_bounds P B
  have hfst : MeasurePreserving Prod.fst (μ ⊗ₘ P) μ := ⟨measurable_fst, Measure.fst_compProd _ _⟩
  have hC := hfst.integrable_comp_of_integrable hi
  apply cutoff_product_energy hs hv hq hb hqi hC
  rw [Measure.integral_compProd (integrable_cutoff_term hv hq hb hqi hC)]
  apply integral_eq_zero_of_ae
  filter_upwards with x
  have hir : Integrable q (P x) := (integrable_const (1 : ℝ)).mono' hq.aestronglyMeasurable
    (ae_of_all _ fun w ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hqi _).1]; exact (hqi _).2)
  change (∫ y, v x ^ 2 * q x * (q x - q y) ∂P x) = 0
  rw [integral_const_mul, integral_sub (integrable_const _) hir, integral_const]
  by_cases hx : x ∈ B
  · simp [q, avoidTarget_on P hB hx]
  · simp [q, ← avoidTarget_eq P hB hx]

/-- Fatou's lemma removes the cutoff from the localized avoidance probability. -/
theorem avoidTarget_equal_of_small_energy {μ : Measure S} [SFinite μ] {P : Kernel S S}
    [IsMarkovKernel P] (hs : (μ ⊗ₘ P).map Prod.swap = μ ⊗ₘ P) (v : ℕ → S → ℝ)
    (hm : ∀ n, Measurable (v n)) (hb : ∀ n x, v n x ∈ Icc 0 1)
    (hi : ∀ n, Integrable (v n) μ) (hone : ∀ x, Tendsto (fun n ↦ v n x) atTop (𝓝 1))
    (he : Tendsto (fun n ↦ flightEnergy (μ ⊗ₘ P) (v n)) atTop (𝓝 0))
    {B : Set S} (hB : MeasurableSet B) :
    ∀ᵐ w ∂(μ ⊗ₘ P), avoidTarget P B w.1 = avoidTarget P B w.2 := by
  let q := avoidTarget P B
  let f := fun n x ↦ v n x * q x
  let D := fun (u : S → ℝ) (w : S × S) ↦ ENNReal.ofReal ((u w.1 - u w.2) ^ 2)
  have hq := avoidTarget_meas P hB
  have hmD (u : S → ℝ) (h : Measurable u) : Measurable (D u) := by dsimp [D]; fun_prop
  have hle (n : ℕ) : (∫⁻ w, D (f n) w ∂(μ ⊗ₘ P)) ≤ 2 * flightEnergy (μ ⊗ₘ P) (v n) := by
    have h := mul_le_mul_right (cutoff_avoidTarget_energy hs hB (hm n) (hb n) (hi n)) (2 : ℝ≥0∞)
    simpa only [flightEnergy, f, D, q, ← mul_assoc, ENNReal.mul_inv_cancel
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), one_mul] using h
  have hlim : Tendsto (fun n ↦ ∫⁻ w, D (f n) w ∂(μ ⊗ₘ P)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds _ (Eventually.of_forall
      (fun _ ↦ zero_le)) (Eventually.of_forall hle)
    simpa using ENNReal.Tendsto.const_mul he (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
  have hfat := lintegral_liminf_le (u := atTop) (μ := μ ⊗ₘ P) (fun n ↦ hmD (f n) ((hm n).mul hq))
  have hp (x : S) : Tendsto (fun n ↦ f n x) atTop (𝓝 (q x)) := by
    simpa only [one_mul] using (hone x).mul_const (q x)
  have hpt (w : S × S) : liminf (fun n ↦ D (f n) w) atTop = D q w :=
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (((hp w.1).sub (hp w.2)).pow 2)).liminf_eq
  simp_rw [hpt] at hfat
  rw [hlim.liminf_eq] at hfat
  filter_upwards [(lintegral_eq_zero_iff (hmD q hq)).1 (nonpos_iff_eq_zero.1 hfat)] with w hw
  have h := ENNReal.ofReal_eq_zero.1 hw
  change (q w.1 - q w.2) ^ 2 ≤ 0 at h
  change q w.1 = q w.2
  nlinarith [sq_nonneg (q w.1 - q w.2)]

/-- Vanishing-energy cutoffs, communication of the flight measure, and absolutely
continuous rows give infinitely many hits of each positive-measure target from every start. -/
theorem frequent_hits_of_small_energy {μ : Measure S} [SFinite μ] {P : Kernel S S}
    [IsMarkovKernel P] (hs : (μ ⊗ₘ P).map Prod.swap = μ ⊗ₘ P)
    (hcomm : ∀ q : S → ℝ, Measurable q → (∀ᵐ w ∂(μ ⊗ₘ P), q w.1 = q w.2) →
      ∃ c : ℝ, ∀ᵐ x ∂μ, q x = c)
    (hac : ∀ x, P x ≪ μ) (v : ℕ → S → ℝ) (hm : ∀ n, Measurable (v n))
    (hb : ∀ n x, v n x ∈ Icc 0 1) (hi : ∀ n, Integrable (v n) μ)
    (hone : ∀ x, Tendsto (fun n ↦ v n x) atTop (𝓝 1))
    (he : Tendsto (fun n ↦ flightEnergy (μ ⊗ₘ P) (v n)) atTop (𝓝 0))
    {B : Set S} (hB : MeasurableSet B) (hp : 0 < μ B) (z : S) :
    ∀ᵐ ω ∂chainLaw P z, ∀ m, ∃ i ≥ m, ω i ∈ B := by
  let q := avoidTarget P B
  obtain ⟨c, hc⟩ := hcomm q (avoidTarget_meas P hB)
    (avoidTarget_equal_of_small_energy hs v hm hb hi hone he hB)
  obtain ⟨x, hx, hxc⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hp.ne' (ae_restrict_of_ae hc)
  have hc' : c = 0 := hxc.symm.trans (avoidTarget_on P hB hx)
  rw [hc'] at hc
  apply ae_frequently_visits P B hB _ z
  intro x
  have hx : q x = 0 := by
    by_cases h : x ∈ B
    · exact avoidTarget_on P hB h
    · have hrow : q =ᵐ[P x] 0 := (hac x).ae_le hc
      exact (avoidTarget_eq P hB h).trans (by simpa using integral_congr_ae hrow)
  exact ((ENNReal.toReal_eq_zero_iff _).1 hx).resolve_right (ne_top_of_le_ne_top ENNReal.one_ne_top
    (iInf_le_of_le 0 le_rfl))


end LambertianBilliards

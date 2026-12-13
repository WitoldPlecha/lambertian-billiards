module

public import LambertianBilliards.FlightEnergy
public import LambertianBilliards.Upper

/-! Tonelli's identity for the mass of flights straddling a pair of sections. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace LambertianBilliards

variable {S : Type*} [MeasurableSpace S]

def crossing (X : S → ℝ) (s t : ℝ) : Set (S × S) :=
  {z | X z.1 < min s t ∧ max s t < X z.2}

private noncomputable def onFlight (X : S → ℝ) (H : ℝ → ℝ≥0∞) (z : S × S) (s : ℝ) : ℝ≥0∞ :=
  if X z.1 < s ∧ s < X z.2 then H s else 0

private theorem measurable_onFlight {X : S → ℝ} (hX : Measurable X) {H : ℝ → ℝ≥0∞}
    (hH : Measurable H) : Measurable (Function.uncurry (onFlight X H)) := by
  unfold Function.uncurry onFlight
  apply Measurable.ite ((measurableSet_lt (by fun_prop) measurable_snd).inter
    (measurableSet_lt measurable_snd (by fun_prop))) <;> fun_prop

/-- Squaring the accumulated variation on every rightward flight and interchanging
the integrals counts exactly the flights crossing both sections. -/
theorem two_section_tonelli (J : Measure (S × S)) [SFinite J] {X : S → ℝ} (hX : Measurable X)
    (I : Set ℝ) {H : ℝ → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ z, (∫⁻ s in I, (if X z.1 < s ∧ s < X z.2 then H s else 0)) ^ 2 ∂J) =
      pairIntegral I (fun s t ↦ (H s * H t) * J (crossing X s t)) := by
  let ν := volume.restrict I
  let f := onFlight X H
  let A := fun (z : S × S) (p : ℝ × ℝ) ↦ f z p.1 * f z p.2
  have hf := measurable_onFlight hX hH
  have hm : Measurable (Function.uncurry A) := (hf.comp (measurable_fst.prodMk
    (measurable_fst.comp measurable_snd))).mul (hf.comp (measurable_fst.prodMk
    (measurable_snd.comp measurable_snd)))
  have hs (z : S × S) : (∫⁻ s, f z s ∂ν) ^ 2 = ∫⁻ p, A z p ∂ν.prod ν := by
    rw [pow_two]
    exact (lintegral_prod_mul (hf.of_uncurry_left (x := z)).aemeasurable
      (hf.of_uncurry_left (x := z)).aemeasurable).symm
  have hmass (p : ℝ × ℝ) : (∫⁻ z, A z p ∂J) = (H p.1 * H p.2) * J (crossing X p.1 p.2) := by
    have hset : MeasurableSet (crossing X p.1 p.2) := (measurableSet_lt (hX.comp measurable_fst)
      measurable_const).inter (measurableSet_lt measurable_const (hX.comp measurable_snd))
    rw [← lintegral_indicator_const hset]
    apply lintegral_congr
    intro z
    dsimp only [A, f, onFlight]
    by_cases hs : X z.1 < p.1 ∧ p.1 < X z.2 <;> by_cases ht : X z.1 < p.2 ∧ p.2 < X z.2
    all_goals
      have he : z ∈ crossing X p.1 p.2 ↔ (X z.1 < p.1 ∧ p.1 < X z.2) ∧
        (X z.1 < p.2 ∧ p.2 < X z.2) := by
        simp only [crossing, mem_ofPred_eq, lt_min_iff, max_lt_iff]; tauto
      simp [hs, ht, Set.indicator, he]
  change (∫⁻ z, (∫⁻ s, f z s ∂ν) ^ 2 ∂J) = _
  simp_rw [hs]
  have hm' : Measurable (fun p ↦ ∫⁻ z, A z p ∂J) := (hm.comp measurable_swap).lintegral_prod_right'
  rw [lintegral_lintegral_swap hm.aemeasurable, lintegral_prod _ hm'.aemeasurable]
  exact lintegral_congr (fun s ↦ lintegral_congr (fun t ↦ hmass (s, t)))

/-- Transfer a quadratic-form bound on section crossings to the actual flight measure. -/
theorem upper_flight_energy_of_pair_estimate (J : Measure (S × S)) [SFinite J]
    (hsym : J.map Prod.swap = J)
    {X : S → ℝ} (hX : Measurable X) {a : ℝ} {g H v : ℝ → ℝ} {K : ℝ → ℝ → ℝ}
    (hH : Measurable H)
    {q : ℝ → ℝ}
    (hu : pairIntegral (Ici a) (fun x y ↦ ENNReal.ofReal (K x y * (g x * H x) * (g y * H y))) ≤
      ∫⁻ x in Ici a, ENNReal.ofReal ((g x * H x) ^ 2) * ENNReal.ofReal (q x))
    (hn : ∀ x ≥ a, 0 ≤ H x)
    (hflux : ∀ s ≥ a, ∀ t ≥ a, s ≠ t → J (crossing X s t) ≤ ENNReal.ofReal (K s t * (g s * g t)))
    (hdrop : ∀ b c : ℝ, b < c → ENNReal.ofReal ((v b - v c) ^ 2) ≤
      (∫⁻ s in Ici a, if b < s ∧ s < c then ENNReal.ofReal (H s) else 0) ^ 2) :
    flightEnergy J (v ∘ X) ≤
      ∫⁻ x in Ici a, ENNReal.ofReal ((g x * H x) ^ 2) * ENNReal.ofReal (q x) := by
  let F := fun s ↦ ENNReal.ofReal (H s)
  let M := fun z : S × S ↦ (∫⁻ s in Ici a, onFlight X F z s) ^ 2
  have hM : Measurable M :=
    (measurable_onFlight hX (by dsimp [F]; fun_prop)).lintegral_prod_right'.pow_const 2
  have hswap : (∫⁻ z, M z.swap ∂J) = ∫⁻ z, M z ∂J := by
    rw [← lintegral_map hM measurable_swap, hsym]
  have hpoint (z : S × S) : ENNReal.ofReal ((v (X z.1) - v (X z.2)) ^ 2) ≤ M z + M z.swap := by
    rcases lt_trichotomy (X z.1) (X z.2) with hl | he | hr
    · exact (hdrop _ _ hl).trans (le_self_add ..)
    · simp [he]
    · rw [sub_sq_comm]
      exact (hdrop _ _ hr).trans (le_add_self ..)
  apply le_trans _ hu
  calc
    flightEnergy J (v ∘ X) ≤ 2⁻¹ * ∫⁻ z, M z + M z.swap ∂J :=
      mul_le_mul_right (lintegral_mono hpoint) _
    _ = ∫⁻ z, M z ∂J := by
      rw [lintegral_add_left hM, hswap, ← two_mul, ← mul_assoc,
        ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num), one_mul]
    _ = pairIntegral (Ici a) (fun s t ↦ F s * F t * J (crossing X s t)) :=
      two_section_tonelli J hX _ (by dsimp [F]; fun_prop)
    _ ≤ _ := by
      apply setLIntegral_mono' measurableSet_Ici
      intro s hs
      apply lintegral_mono_ae
      have hne : ∀ᵐ t : ℝ ∂volume, t ≠ s := by simp [ae_iff]
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici,
        ae_restrict_of_ae (μ := volume) hne] with t ht hst
      apply le_trans (mul_le_mul_right (hflux s hs t ht hst.symm) _)
      dsimp only [F]
      rw [← ENNReal.ofReal_mul (hn s hs), ← ENNReal.ofReal_mul (mul_nonneg (hn s hs) (hn t ht))]
      apply le_of_eq
      congr 1
      ring

/-- The Schur estimate for any majorant of the two-section crossing mass. -/
theorem upper_flight_energy_of_section_bound (J : Measure (S × S)) [SFinite J]
    (hsym : J.map Prod.swap = J)
    {X : S → ℝ} (hX : Measurable X) {a : ℝ} (ha : 0 < a) {g H v : ℝ → ℝ} {K : ℝ → ℝ → ℝ}
    (hg : Measurable g) (hH : Measurable H) (hpos : ∀ x ≥ a, 0 < g x)
      (hK : Measurable (Function.uncurry K))
    (hKn : ∀ x ≥ a, ∀ y ≥ a, 0 ≤ K x y) (hKs : ∀ x ≥ a, ∀ y ≥ a, K x y = K y x)
    (hb : ∀ x ≥ a, ∀ y ≥ a, K x y ≤ 2 / max (g x) |x - y|)
    (hn : ∀ x ≥ a, 0 ≤ H x)
    (hflux : ∀ s ≥ a, ∀ t ≥ a, s ≠ t → J (crossing X s t) ≤ ENNReal.ofReal (K s t * (g s * g t)))
    (hdrop : ∀ b c : ℝ, b < c → ENNReal.ofReal ((v b - v c) ^ 2) ≤
      (∫⁻ s in Ici a, if b < s ∧ s < c then ENNReal.ofReal (H s) else 0) ^ 2) :
    flightEnergy J (v ∘ X) ≤ ∫⁻ x in Ici a, ENNReal.ofReal ((g x * H x) ^ 2) * ENNReal.ofReal
      (24 * (1 + max 0 (Real.log (x/g x)))) := by
  apply upper_flight_energy_of_pair_estimate J hsym hX hH _ hn hflux hdrop
  exact section_bound_energy ha hK (hg.mul hH) hpos hKn hKs hb

end LambertianBilliards

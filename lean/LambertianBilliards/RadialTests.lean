module

public import LambertianBilliards.Crossings
public import LambertianBilliards.Cutoff
public import LambertianBilliards.WidthTests

/-! Small-energy radial tests for any symmetric flight law with the two-section flux. -/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal

namespace LambertianBilliards

private theorem tail_drop {f : ℝ → ℝ} {a : ℝ} (hi : Integrable f) (hn : ∀ t, 0 ≤ f t)
    (hsupp : ∀ t < a, f t = 0) {b c : ℝ} (hbc : b < c) :
    ENNReal.ofReal (((∫ t in Ioi b, f t) - (∫ t in Ioi c, f t)) ^ 2) =
      (∫⁻ t in Ici a, if b < t ∧ t < c then ENNReal.ofReal (f t) else 0) ^ 2 := by
  rw [← setIntegral_sdiff measurableSet_Ioi hi.integrableOn (Ioi_subset_Ioi hbc.le),
    Ioi_sdiff_Ioi, integral_Ioc_eq_integral_Ioo, ENNReal.ofReal_pow (integral_nonneg fun t ↦ hn t),
    ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_of_all _ hn)]
  congr 1
  let F := (Ioo b c).indicator (fun t ↦ ENNReal.ofReal (f t))
  have hF (t : ℝ) : (if b < t ∧ t < c then ENNReal.ofReal (f t) else 0) = F t := by
    by_cases h : t ∈ Ioo b c <;> simp only [← Set.mem_Ioo, F, Set.indicator, h, ↓reduceIte]
  simp_rw [hF]
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ici]
  apply lintegral_congr
  intro t
  by_cases ht : a ≤ t
  · simp [F, ht]
  · have hft := hsupp t (lt_of_not_ge ht)
    by_cases hm : t ∈ Ioo b c <;> simp [F, ht, hft, hm]

/-- The normalized cutoff for any fixed outer radius has energy at most 24 divided by
its inverse-weight integral. -/
theorem flight_cutoff_at_radius {S : Type*} [MeasurableSpace S]
    (J : Measure (S × S)) [SFinite J]
    {X : S → ℝ} {a b : ℝ}
    (hb : a ≤ b) {g q : ℝ → ℝ} (hwmeas : Measurable (fun x ↦ g x ^ 2 * q x))
    (hpos : ∀ x ≥ a, 0 < g x) (hq : ∀ x ≥ a, 0 < q x)
    (hw : ContinuousOn (fun x ↦ g x ^ 2 * q x) (Ici a))
    (hbound : ∀ {f v : ℝ → ℝ}, Measurable f → (∀ x ≥ a, 0 ≤ f x) →
      (∀ b c : ℝ, b < c → ENNReal.ofReal ((v b - v c)^2) ≤
        (∫⁻ t in Ici a, if b < t ∧ t < c then ENNReal.ofReal (f t) else 0)^2) →
      flightEnergy J (v ∘ X) ≤ ∫⁻ x in Ici a, ENNReal.ofReal ((g x * f x)^2) *
        ENNReal.ofReal (24 * q x))
    {R : ℝ} (hR : b < R) :
    let w := fun x ↦ g x ^ 2 * q x
    let Z := ∫ x in b..R, (w x)⁻¹
    let f := (Ioo b R).indicator (fun x ↦ (w x)⁻¹ / Z)
    let v := fun x ↦ ∫ t in Ioi x, f t
    Measurable v ∧ (∀ x, v x ∈ Icc 0 1) ∧ (∀ x ≤ b, v x = 1) ∧ (∀ x ≥ R, v x = 0) ∧
      flightEnergy J (v ∘ X) ≤ ENNReal.ofReal (24 / Z) := by
  let w := fun x ↦ g x ^ 2 * q x
  have hwpos {x : ℝ} (hx : a ≤ x) : 0 < w x := by
    have hp := hpos x hx
    exact mul_pos (sq_pos_of_pos hp) (hq x hx)
  have hwb := hw.mono (Ici_subset_Ici.2 hb)
  have hpb : ∀ x ≥ b, 0 < w x := fun _ h ↦ hwpos (hb.trans h)
  let Z := ∫ x in b..R, (w x)⁻¹
  let B := Ioo b R
  let f := B.indicator (fun x ↦ (w x)⁻¹ / Z)
  let v := fun x ↦ ∫ t in Ioi x, f t
  have hcon : ContinuousOn (fun x ↦ (w x)⁻¹) (Icc b R) :=
    (hwb.inv₀ (fun x hx ↦ (hpb x hx).ne')).mono Icc_subset_Ici_self
  have hInt : IntervalIntegrable (fun x ↦ (w x)⁻¹) volume b R := by
    apply ContinuousOn.intervalIntegrable; rwa [uIcc_of_le hR.le]
  have hZ : 0 < Z := intervalIntegral.intervalIntegral_pos_of_pos_on hInt (fun x hx ↦
    inv_pos.2 (hpb x hx.1.le)) hR
  have hZint : (∫ x in B, (w x)⁻¹) = Z := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le]
  have hi : Integrable f := (integrable_indicator_iff measurableSet_Ioo).2
    (((hcon.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self).div_const Z)
  have hf : Measurable f := by
    apply Measurable.indicator _ measurableSet_Ioo
    exact hwmeas.inv.div_const Z
  have hn (x : ℝ) : 0 ≤ f x := by
    by_cases hx : x ∈ B
    · rw [show f x = _ from Set.indicator_of_mem hx _]
      exact div_nonneg (inv_nonneg.2 (hpb _ hx.1.le).le) hZ.le
    · simp [f, hx]
  have hs (t : ℝ) (ht : t < a) : f t = 0 := by
    simp [f, B, show ¬b < t by linarith]
  have hanti : Antitone v := fun x y hxy ↦ setIntegral_mono_set hi.integrableOn (ae_of_all _ hn)
    (Ioi_subset_Ioi hxy).eventuallySubset
  have hleft (x : ℝ) (hx : x ≤ b) : v x = 1 := by
    have he : B ∩ Ioi x = B := inter_eq_left.mpr fun t ht ↦ hx.trans_lt ht.1
    change (∫ t in Ioi x, B.indicator _ t) = 1
    rw [setIntegral_indicator measurableSet_Ioo, inter_comm, he, integral_div, hZint,
      div_self hZ.ne']
  have hright (x : ℝ) (hx : R ≤ x) : v x = 0 := by
    have he : B ∩ Ioi x = ∅ := by
      apply eq_empty_iff_forall_notMem.2; intro t ht
      exact (ht.1.2.trans_le hx).not_gt ht.2
    change (∫ t in Ioi x, B.indicator _ t) = 0
    rw [setIntegral_indicator measurableSet_Ioo, inter_comm, he]; simp
  refine ⟨hanti.measurable,?_,hleft,hright,?_⟩
  · intro x
    refine ⟨integral_nonneg hn, ?_⟩
    rcases le_total x b with hh | hh
    · exact (hleft x hh).le
    · exact (hanti hh).trans_eq (hleft b le_rfl)
  · have hupper := hbound hf (fun t _ ↦ hn t)
        (fun _ _ h ↦ (tail_drop hi hn hs h).le)
    apply hupper.trans
    have he (x : ℝ) (hx : a ≤ x) :
        ENNReal.ofReal ((g x * f x) ^ 2) * ENNReal.ofReal (24 * q x) =
          B.indicator (fun t ↦ ENNReal.ofReal ((24 / Z ^ 2) * (w t)⁻¹)) x := by
      by_cases ht : x ∈ B
      · simp only [f, Set.indicator_of_mem ht, ← ENNReal.ofReal_mul (sq_nonneg _)]
        congr 1
        dsimp [w]
        field_simp [(hpos x hx).ne', (hq x hx).ne']
      · simp [f, ht]
    rw [setLIntegral_congr_fun measurableSet_Ici he, setLIntegral_indicator measurableSet_Ioo]
    have heB : B ∩ Ici a = B := inter_eq_left.mpr fun _ ht ↦ hb.trans ht.1.le
    rw [heB, ← ofReal_integral_eq_lintegral_ofReal
      (((hcon.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self).const_mul
        (24 / Z ^ 2))
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ mul_nonneg (by positivity)
        (inv_nonneg.2 (hpb x hx.1.le).le)),
      integral_const_mul, hZint]
    apply le_of_eq
    change ENNReal.ofReal (24 / Z ^ 2 * Z) = ENNReal.ofReal (24 / Z)
    congr 1
    field_simp [hZ.ne']

/-- Construct radial cutoffs for a general positive energy weight and dual tail integral. -/
theorem small_flight_tests_of_weight_bound {S : Type*} [MeasurableSpace S]
    (J : Measure (S × S)) [SFinite J]
    {X : S → ℝ} {a b : ℝ}
    (hb : a ≤ b) {g q : ℝ → ℝ} (hwmeas : Measurable (fun x ↦ g x ^ 2 * q x))
    (hpos : ∀ x ≥ a, 0 < g x) (hq : ∀ x ≥ a, 0 < q x)
    (hw : ContinuousOn (fun x ↦ g x ^ 2 * q x) (Ici a))
    (hbound : ∀ {f v : ℝ → ℝ}, Measurable f → (∀ x ≥ a, 0 ≤ f x) →
      (∀ b c : ℝ, b < c → ENNReal.ofReal ((v b - v c)^2) ≤
        (∫⁻ t in Ici a, if b < t ∧ t < c then ENNReal.ofReal (f t) else 0)^2) →
      flightEnergy J (v ∘ X) ≤ ∫⁻ x in Ici a, ENNReal.ofReal ((g x * f x)^2) *
        ENNReal.ofReal (24 * q x))
    (hdiv : ¬ IntegrableAtFilter (fun x ↦ (g x ^ 2 * q x)⁻¹) Filter.atTop volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R > b, ∃ v : ℝ → ℝ, Measurable v ∧ (∀ x, v x ∈ Icc 0 1) ∧
      (∀ x ≤ b, v x = 1) ∧ (∀ x ≥ R, v x = 0) ∧
      flightEnergy J (v ∘ X) < ENNReal.ofReal ε := by
  let w := fun x ↦ g x ^ 2 * q x
  have hwb := hw.mono (Ici_subset_Ici.2 hb)
  have hposb (x : ℝ) (hx : b ≤ x) : 0 < w x :=
    mul_pos (sq_pos_of_pos (hpos x (hb.trans hx))) (hq x (hb.trans hx))
  obtain ⟨R, hR, hlarge⟩ := exists_radius_of_divergent_integral hwb hposb hdiv (24 / ε)
  let H := ∫ x in b..R, (w x)⁻¹
  change 24 / ε < H at hlarge
  have hH : 0 < H := (div_pos (by norm_num) hε).trans hlarge
  have hsmall : 24 / H < ε := (div_lt_iff₀ hH).2
    (by simpa [mul_comm] using (div_lt_iff₀ hε).1 hlarge)
  obtain ⟨hm, hrange, hleft, hright, henergy⟩ :=
    flight_cutoff_at_radius J hb hwmeas hpos hq hw hbound hR
  exact ⟨R, hR, _, hm, hrange, hleft, hright,
    henergy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).2 hsmall)⟩

/-- Vanishing-energy cutoffs for a crossing bound, including widths above the linear scale. -/
theorem small_flight_tests_of_section_bound {S : Type*} [MeasurableSpace S]
    (J : Measure (S × S)) [SFinite J]
    (hsym : J.map Prod.swap = J) {X : S → ℝ} (hX : Measurable X) {a b : ℝ}
    (ha : 0 < a) (hb : a ≤ b) {g : ℝ → ℝ} (hg : Measurable g)
    (hpos : ∀ x ≥ a, 0 < g x) (hw : ContinuousOn (widthWeight g) (Ici a))
    {K : ℝ → ℝ → ℝ} (hK : Measurable (Function.uncurry K))
    (hKn : ∀ x ≥ a, ∀ y ≥ a, 0 ≤ K x y) (hKs : ∀ x ≥ a, ∀ y ≥ a, K x y = K y x)
    (hbound : ∀ x ≥ a, ∀ y ≥ a, K x y ≤ 2 / max (g x) |x - y|)
    (hflux : ∀ s ≥ a, ∀ t ≥ a, s ≠ t → J (crossing X s t) ≤ ENNReal.ofReal (K s t * (g s * g t)))
    (hdiv : ¬ FiniteWidthTest g) {ε : ℝ} (hε : 0 < ε) :
    ∃ R > b, ∃ v : ℝ → ℝ, Measurable v ∧ (∀ x, v x ∈ Icc 0 1) ∧
      (∀ x ≤ b, v x = 1) ∧ (∀ x ≥ R, v x = 0) ∧
      flightEnergy J (v ∘ X) < ENNReal.ofReal ε := by
  apply small_flight_tests_of_weight_bound J hb (q := fun x ↦ 1 + max 0 (log (x/g x))) (by fun_prop)
    hpos (fun _ _ ↦ by positivity) hw _ hdiv hε
  intro f v hf hn hdrop
  exact upper_flight_energy_of_section_bound J hsym hX ha hg hf hpos hK hKn hKs
    hbound hn hflux hdrop

end LambertianBilliards

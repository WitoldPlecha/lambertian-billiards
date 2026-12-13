module

public import LambertianBilliards.SubkernelPotential

/-! Positive capacity produces a bounded excessive function with nonzero loss.
Reversible Green occupation then gives transience on every set of finite measure. -/

@[expose] public section
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped ENNReal Topology
namespace LambertianBilliards
noncomputable section
variable {S : Type*} [MeasurableSpace S] {P : Kernel S S} [IsFiniteKernel P]
variable {μ : Measure S} [SFinite μ]

theorem positive_loss_of_capacity (hmass : ∀ x, P x univ ≤ 1)
    (hs : (μ ⊗ₘ P).map Prod.swap = μ ⊗ₘ P) {B : Set S} (hB : MeasurableSet B) (hBf : μ B ≠ ⊤)
    {D : ℕ → Set S} (hD : ∀ n, MeasurableSet (D n)) (hDf : ∀ n, μ (D n) ≠ ⊤)
    (hmono : Monotone D) (hBD : ∀ n, B ⊆ D n) (hex : ∀ x, ∃ n, x ∈ D n)
    {δ K : ℝ≥0∞} (hδ : 0 < δ) (hK : K ≠ ⊤)
    (hfloor : ∀ n, δ ≤ K * flightEnergy (μ ⊗ₘ P) (fun x ↦ (bandPotential P B (D n) x).toReal)) :
    ∃ h e : S → ℝ≥0∞, Measurable e ∧ (∀ x, e x + rowIntegral P h x = h x) ∧
      (∀ x, h x ≤ 1) ∧ 0 < μ {x | 0 < e x} := by
  let v := fun n ↦ bandPotential P B (D n)
  let h := fun x ↦ ⨆ n, v n x
  let e := fun x ↦ h x - rowIntegral P h x
  let f := fun n x ↦ (v n x).toReal
  have vm (n : ℕ) : Measurable (v n) := bandPotential_meas P hB (hD n)
  have hh : Measurable h := Measurable.iSup vm
  have em : Measurable e := hh.sub (hh.lintegral_kernel (κ := P))
  have vb (n : ℕ) (x : S) : v n x ≤ 1 := bandPotential_le P hmass B (D n) x
  have hb (x : S) : h x ≤ 1 := iSup_le fun n ↦ vb n x
  have rowB {w : S → ℝ≥0∞} (hw : ∀ x, w x ≤ 1) (x : S) : rowIntegral P w x ≤ 1 :=
    (lintegral_mono hw).trans (by simpa using hmass x)
  have hone (n : ℕ) (x : S) (hx : x ∈ B) : v n x = 1 := by
    rw [show v n x = _ from bandPotential_eq P hB (hD n) x]; simp [bandStep,hx]
  have hB1 (x : S) (hx : x ∈ B) : h x = 1 := (hb x).antisymm
    ((hone 0 x hx).ge.trans (le_iSup (fun n ↦ v n x) 0))
  have hrow (x : S) : rowIntegral P h x ≤ h x := by
    by_cases hx : x ∈ B
    · rw [hB1 x hx]; exact rowB hb x
    · exact (exhaustion_harmonic P hB hD hmono hex x hx).ge
  refine ⟨h,e,em,fun x ↦ tsub_add_cancel_of_le (hrow x),hb,?_⟩
  by_contra! hzero
  have haz : ∀ᵐ x ∂μ, e x = 0 := by
    have ha := measure_eq_zero_iff_ae_notMem.1 (nonpos_iff_eq_zero.1 hzero)
    exact ha.mono fun x hx ↦ nonpos_iff_eq_zero.1 (not_lt.1 hx)
  have vr (n : ℕ) (x : S) : ∫ y, f n y ∂P x = (rowIntegral P (v n) x).toReal :=
    integral_toReal (vm n).aemeasurable (ae_of_all _ fun y ↦ (lt_of_le_of_lt (vb n y) ENNReal.one_lt_top))
  have fb (n : ℕ) (x : S) : f n x ∈ Icc 0 1 := ⟨ENNReal.toReal_nonneg,by
    simpa [f] using ENNReal.toReal_mono ENNReal.one_ne_top (vb n x)⟩
  have outside (n : ℕ) (x : S) (hx : x ∉ D n) : f n x = 0 := by
    have h := bandPotential_eq P hB (hD n) x
    have hn : x ∉ B := fun hB' ↦ hx (hBD n hB')
    simp [bandStep,hx,hn] at h
    simp [f,v,h]
  have hi (n : ℕ) : Integrable (f n) μ := by
    apply ((integrable_indicator_iff (hD n)).2 (integrableOn_const (hDf n)) :
      Integrable ((D n).indicator (fun _ ↦ (1 : ℝ))) μ).mono' (vm n).ennreal_toReal.aestronglyMeasurable
    apply ae_of_all; intro x
    by_cases hx : x ∈ D n
    · simpa [hx,Real.norm_eq_abs,abs_of_nonneg (fb n x).1] using (fb n x).2
    · change ‖f n x‖ ≤ _; simp [outside n x hx,hx]
  have flux (n : ℕ) := flightEnergy_le_band_flux hmass hs (hf := (vm n).ennreal_toReal)
    (hb := fb n) (hi := hi n) hB (fun x hx ↦ by simp [hone n x hx]) (fun x hx ↦ by
      by_cases hd : x ∈ D n
      · right; rw [vr]; apply congrArg ENNReal.toReal
        simpa [bandStep,hx,hd,v] using bandPotential_eq P hB (hD n) x
      · exact Or.inl (outside n x hd))
  let F := fun n x ↦ 1 - (rowIntegral P (v n) x).toReal
  have FM (n : ℕ) : Measurable (F n) := measurable_const.sub (vm n).lintegral_kernel.ennreal_toReal
  have hlim : Tendsto (fun n ↦ ∫ x in B, F n x ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero (μ := μ.restrict B) (G := ℝ)]
    apply tendsto_integral_of_dominated_convergence (F := F) (fun _ ↦ 1)
      (fun n ↦ (FM n).aestronglyMeasurable) (integrableOn_const hBf)
    · intro n; apply ae_of_all; intro x
      have h₁ : (rowIntegral P (v n) x).toReal ≤ 1 := by
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top (rowB (vb n) x)
      change ‖1 - _‖ ≤ 1; rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.2 h₁)]
      linarith [ENNReal.toReal_nonneg (a := rowIntegral P (v n) x)]
    · filter_upwards [ae_restrict_mem (μ := μ) hB,ae_restrict_of_ae haz] with x hx he
      have hone' : rowIntegral P h x = 1 := by
        apply (rowB hb x).antisymm
        rw [← hB1 x hx]; exact tsub_eq_zero_iff_le.1 he
      have vmn : Monotone v := fun i j hij y ↦ bandPotential_mono P (hmono hij) y
      have lim : Tendsto (fun n ↦ rowIntegral P (v n) x) atTop (𝓝 (rowIntegral P h x)) := by
        have ha := tendsto_atTop_iSup (f := fun n ↦ rowIntegral P (v n) x)
          (fun i j hij ↦ lintegral_mono (vmn hij))
        simpa only [rowIntegral,h,lintegral_iSup vm vmn] using ha
      rw [hone'] at lim
      simpa [F] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp lim)
  have hl : Tendsto (fun n ↦ K * ENNReal.ofReal (∫ x in B, F n x ∂μ)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim)
      (a := K) (by simp [hK])
  apply hδ.not_ge
  apply ge_of_tendsto' hl; intro n
  apply (hfloor n).trans
  apply mul_le_mul_right
  have he := flux n
  change flightEnergy (μ ⊗ₘ P) (f n) ≤ ENNReal.ofReal (∫ x in B, 1 - ∫ y, f n y ∂P x ∂μ) at he
  simpa only [vr,F] using he

end
end LambertianBilliards

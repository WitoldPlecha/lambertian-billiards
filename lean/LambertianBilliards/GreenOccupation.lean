module

public import LambertianBilliards.KilledEnergy
public import LambertianBilliards.HittingLaw

/-! Finite occupation for an irreducible reversible subkernel with positive loss of
a bounded excessive function. All integrals are nonnegative, including in the presence of killing. -/

@[expose] public section
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped ENNReal Topology
namespace LambertianBilliards
noncomputable section
variable {S : Type*} [MeasurableSpace S] (P : Kernel S S)

def rowIntegral (f : S → ℝ≥0∞) (x : S) := ∫⁻ y, f y ∂P x
def greenPotential (f : S → ℝ≥0∞) (x : S) := ∑' n : ℕ, ((rowIntegral P)^[n] f) x

theorem iterate_row_meas [IsSFiniteKernel P] {f : S → ℝ≥0∞} (hf : Measurable f) (n : ℕ) :
    Measurable ((rowIntegral P)^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [iterate_succ_apply']; exact ih.lintegral_kernel

theorem green_meas [IsSFiniteKernel P] {f : S → ℝ≥0∞} (hf : Measurable f) :
    Measurable (greenPotential P f) := Measurable.tsum (iterate_row_meas P hf)

theorem green_eq [IsSFiniteKernel P] {f : S → ℝ≥0∞} (hf : Measurable f) (x : S) :
    greenPotential P f x = f x + rowIntegral P (greenPotential P f) x := by
  unfold greenPotential
  rw [tsum_eq_zero_add' CompleteLattice.summable, rowIntegral,
    lintegral_tsum (fun n ↦ (iterate_row_meas P hf n).aemeasurable)]
  simp only [iterate_succ_apply' (f := rowIntegral P),iterate_zero_apply,rowIntegral]

variable [IsFiniteKernel P] {μ : Measure S} [SFinite μ]

theorem row_reversal (hs : (μ ⊗ₘ P).map Prod.swap = μ ⊗ₘ P) {f g : S → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, f x * rowIntegral P g x ∂μ) = ∫⁻ x, g x * rowIntegral P f x ∂μ := by
  have prodInt (f g : S → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) :
      (∫⁻ x, f x * rowIntegral P g x ∂μ) = ∫⁻ p, f p.1 * g p.2 ∂(μ ⊗ₘ P) := by
    rw [Measure.lintegral_compProd (show Measurable (fun p : S × S ↦ f p.1 * g p.2) from (hf.comp measurable_fst).mul (hg.comp measurable_snd))]
    exact lintegral_congr fun x ↦ (lintegral_const_mul _ hg).symm
  rw [prodInt f g hf hg,prodInt g f hg hf,← hs]
  rw [lintegral_map (show Measurable (fun p : S × S ↦ f p.1 * g p.2) from (hf.comp measurable_fst).mul (hg.comp measurable_snd)) measurable_swap]
  rw [hs]
  exact lintegral_congr fun p ↦ mul_comm _ _

theorem iterate_reversal (hs : (μ ⊗ₘ P).map Prod.swap = μ ⊗ₘ P) {f g : S → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (n : ℕ) :
    (∫⁻ x, f x * ((rowIntegral P)^[n] g) x ∂μ) = ∫⁻ x, g x * ((rowIntegral P)^[n] f) x ∂μ := by
  induction n generalizing f g with
  | zero => exact lintegral_congr fun _ ↦ mul_comm _ _
  | succ n ih =>
    rw [iterate_succ_apply', row_reversal P hs hf (iterate_row_meas P hg n)]
    rw [show (∫⁻ x, ((rowIntegral P)^[n] g) x * rowIntegral P f x ∂μ) =
      ∫⁻ x, rowIntegral P f x * ((rowIntegral P)^[n] g) x ∂μ from lintegral_congr fun _ ↦ mul_comm _ _,
      ih (f := rowIntegral P f) (hf.lintegral_kernel (κ := P)) hg, iterate_succ_apply]

theorem green_pairing (hs : (μ ⊗ₘ P).map Prod.swap = μ ⊗ₘ P) {f g : S → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, f x * greenPotential P g x ∂μ) = ∫⁻ x, g x * greenPotential P f x ∂μ := by
  simp only [greenPotential,← ENNReal.tsum_mul_left]
  rw [lintegral_tsum (f := fun n x ↦ f x * ((rowIntegral P)^[n] g) x)
    fun n ↦ (hf.mul (iterate_row_meas P hg n)).aemeasurable,
    lintegral_tsum (f := fun n x ↦ g x * ((rowIntegral P)^[n] f) x)
    fun n ↦ (hg.mul (iterate_row_meas P hf n)).aemeasurable]
  exact tsum_congr fun n ↦ iterate_reversal P hs hf hg n

theorem green_loss_le {h e : S → ℝ≥0∞} (he : Measurable e)
    (hl : ∀ x, e x + rowIntegral P h x = h x) :
    ∀ x, greenPotential P e x ≤ h x := by
  have finite (n : ℕ) (x : S) : ∑ i ∈ Finset.range n, ((rowIntegral P)^[i] e) x ≤ h x := by
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ',add_comm,iterate_zero_apply]
      rw [← hl x]
      apply add_le_add_right
      calc
        _ = ∫⁻ y, ∑ i ∈ Finset.range n, ((rowIntegral P)^[i] e) y ∂P x := by
          rw [lintegral_finsetSum _ fun i _ ↦ iterate_row_meas P he i]
          apply Finset.sum_congr rfl; intro i _; rw [iterate_succ_apply']; rfl
        _ ≤ _ := lintegral_mono (ih)
  intro x
  exact le_of_tendsto' (ENNReal.tendsto_nat_tsum _) (finite · x)

theorem green_finite_ae (hs : (μ ⊗ₘ P).map Prod.swap = μ ⊗ₘ P)
    (hcomm : ∀ q : S → ℝ, Measurable q → (∀ᵐ p ∂(μ ⊗ₘ P), q p.1 = q p.2) →
      ∃ c, ∀ᵐ x ∂μ, q x = c) {h e : S → ℝ≥0∞} (he : Measurable e)
    (hl : ∀ x, e x + rowIntegral P h x = h x) (hb : ∀ x, h x ≤ 1)
    (hpos : 0 < μ {x | 0 < e x}) {B : Set S} (hB : MeasurableSet B) (hfin : μ B < ⊤) :
    ∀ᵐ x ∂μ, greenPotential P (B.indicator (fun _ ↦ 1)) x < ⊤ := by
  let b := B.indicator (fun _ ↦ (1 : ℝ≥0∞))
  let F := greenPotential P b
  let E := {x | F x = ⊤}
  have bm : Measurable b := measurable_const.indicator hB
  have fm : Measurable F := green_meas P bm
  have em : MeasurableSet E := measurableSet_eq_fun fm measurable_const
  have hbnd (x : S) := (green_loss_le P he hl x).trans (hb x)
  have hI : (∫⁻ x, e x * F x ∂μ) < ⊤ := by
    rw [show (∫⁻ x, e x * F x ∂μ) = ∫⁻ x, b x * greenPotential P e x ∂μ from green_pairing P hs he bm]
    refine lt_of_le_of_lt (lintegral_mono fun x ↦ (mul_le_mul_right (hbnd x) (b x)).trans_eq (mul_one _)) ?_
    simpa [b,lintegral_indicator hB] using hfin
  have noCross (x : S) (hx : x ∉ E) : ∀ᵐ y ∂P x, y ∉ E := by
    have hx' : F x < ⊤ := lt_top_iff_ne_top.2 hx
    have hrow : rowIntegral P F x < ⊤ := lt_of_le_of_lt
      ((le_add_self).trans_eq (green_eq P bm x).symm) hx'
    exact (ae_lt_top' fm.aemeasurable hrow.ne).mono fun y hy ↦ hy.ne
  have hforward : ∀ᵐ p : S × S ∂(μ ⊗ₘ P), p.1 ∉ E → p.2 ∉ E := by
    apply (Measure.ae_compProd_iff (by
      simp only [imp_iff_not_or,not_not]
      exact (measurable_fst em).union (measurable_snd em.compl))).2
    apply ae_of_all; intro x
    by_cases hx : x ∈ E
    · exact ae_of_all _ fun _ h ↦ (h hx).elim
    · exact (noCross x hx).mono fun _ h _ ↦ h
  have hback : ∀ᵐ p : S × S ∂(μ ⊗ₘ P), p.2 ∉ E → p.1 ∉ E := by
    have hm : MeasurePreserving Prod.swap (μ ⊗ₘ P) (μ ⊗ₘ P) := ⟨measurable_swap,hs⟩
    exact hm.quasiMeasurePreserving.ae hforward
  let q := E.indicator (fun _ ↦ (1 : ℝ))
  obtain ⟨c,hc⟩ := hcomm q (measurable_const.indicator em) (by
    filter_upwards [hforward,hback] with p hf hr
    by_cases h₁ : p.1 ∈ E <;> by_cases h₂ : p.2 ∈ E <;> simp_all [q])
  have hfinite := ae_lt_top' (he.mul fm).aemeasurable hI.ne
  have hc0 : c = 0 := by
    by_contra hn
    have ha : ∀ᵐ x ∂μ, ¬0 < e x := by
      filter_upwards [hc,hfinite] with x hq hx hp
      by_cases hxE : x ∈ E
      · have ht : F x = ⊤ := hxE
        simp [ht,ENNReal.mul_top hp.ne'] at hx
      · simp [q,hxE] at hq; exact hn hq.symm
    exact hpos.ne' (measure_eq_zero_iff_ae_notMem.2 ha)
  filter_upwards [hc] with x hx
  apply lt_top_iff_ne_top.2; intro he'
  have hxE : x ∈ E := he'
  simp [q,hxE,hc0] at hx

end
end LambertianBilliards

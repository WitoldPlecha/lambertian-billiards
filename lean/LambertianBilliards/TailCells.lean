module

public import LambertianBilliards.WidthTests
public import Mathlib.Analysis.SumIntegralComparisons

/-! The adaptive cells for the escape estimate in a channel of arbitrary tail shape. -/

@[expose] public section

open Set Real Filter MeasureTheory Function
open scoped Topology NNReal

namespace LambertianBilliards

noncomputable def tailSection (a δ : ℝ) (g : ℝ → ℝ) : ℕ → ℝ
  | 0 => a
  | n + 1 => tailSection a δ g n + δ * g (tailSection a δ g n)

theorem tailSection_ge {a δ : ℝ} {g : ℝ → ℝ} (hd : 0 < δ) (hg : ∀ x ≥ a, 0 < g x) (n : ℕ) :
    a ≤ tailSection a δ g n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (le_add_of_nonneg_right (mul_pos hd (hg _ ih)).le)

theorem tailSection_strictMono {a δ : ℝ} {g : ℝ → ℝ} (hd : 0 < δ) (hg : ∀ x ≥ a, 0 < g x) :
    StrictMono (tailSection a δ g) :=
  strictMono_nat_of_lt_succ (fun n ↦ lt_add_of_pos_right _
    (mul_pos hd (hg _ (tailSection_ge hd hg n))))

theorem tailSection_tendsto {a δ : ℝ} {g : ℝ → ℝ} (hd : 0 < δ) (hg : ∀ x ≥ a, 0 < g x)
    (hc : ContinuousOn g (Ici a)) : Tendsto (tailSection a δ g) atTop atTop := by
  let x := tailSection a δ g
  have hm := (tailSection_strictMono hd hg).monotone
  apply (tendsto_atTop.2 ?_)
  intro b
  by_cases h : ∃ n, b ≤ x n
  · obtain ⟨k, hk⟩ := h
    exact (eventually_ge_atTop k).mono fun n hn ↦ hk.trans (hm hn)
  · have hb : BddAbove (range x) := ⟨b, fun t ⟨n, e⟩ ↦ e ▸ le_of_not_ge (fun hn ↦ h ⟨n, hn⟩)⟩
    let L := ⨆ n, x n
    have ht : Tendsto x atTop (𝓝 L) := tendsto_atTop_ciSup hm hb
    have hL : a ≤ L := (tailSection_ge hd hg 0).trans (le_ciSup hb 0)
    have hxt : Tendsto x atTop (𝓝[Ici a] L) := tendsto_nhdsWithin_iff.2
      ⟨ht, Eventually.of_forall (tailSection_ge hd hg)⟩
    have hnext := ht.comp (tendsto_add_atTop_nat 1)
    have hadd := ht.add (((hc L hL).tendsto.comp hxt).const_mul δ)
    have he : L = L + δ * g L := tendsto_nhds_unique hnext hadd
    linarith [mul_pos hd (hg L hL)]

/-- On a cell the half-width is comparable with its value at the left endpoint. -/
theorem tailSection_width {a δ : ℝ} {g : ℝ → ℝ} {M : ℝ≥0} (hd : 0 < δ)
    (hg : ∀ x ≥ a, 0 < g x) (hl : LipschitzOnWith M g (Ici a)) (n : ℕ)
    {t : ℝ} (ht : t ∈ Icc (tailSection a δ g n) (tailSection a δ g (n + 1))) :
    |g t - g (tailSection a δ g n)| ≤ M * δ * g (tailSection a δ g n) := by
  let s := tailSection a δ g n
  have hs : a ≤ s := tailSection_ge hd hg n
  have hh := hl.dist_le_mul t (hs.trans ht.1) s hs
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.1)] at hh
  have hright : t ≤ s + δ * g s := ht.2
  have he : t - s ≤ δ * g s := by linarith
  exact hh.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left he M.coe_nonneg)

/-- Finite inverse-square integral gives summable discrete resistances on the adaptive chain.
Only integrability on this tail is used. -/
theorem summable_tailSection_resistances {a δ : ℝ} {g : ℝ → ℝ} {M : ℝ≥0}
    (hd : 0 < δ) (hg : ∀ x ≥ a, 0 < g x) (hl : LipschitzOnWith M g (Ici a))
    (hsmall : (M : ℝ) * δ ≤ 1) (hf : IntegrableOn (fun x ↦ (g x ^ 2)⁻¹) (Ici a)) :
    Summable (fun n ↦ (g (tailSection a δ g n))⁻¹) := by
  let x := tailSection a δ g
  let U := fun n ↦ Ioc (x n) (x (n + 1))
  have hm := tailSection_strictMono hd hg
  have hU (n) : U n ⊆ Ici a := fun _ ht ↦ (tailSection_ge hd hg n).trans ht.1.le
  have hdis : Pairwise (Disjoint on U) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hh | hh
    · exact Ioc_disjoint_Ioc_of_le (hm.monotone (Nat.succ_le_of_lt hh))
    · exact (Ioc_disjoint_Ioc_of_le (hm.monotone (Nat.succ_le_of_lt hh))).symm
  let F := fun x ↦ (g x ^ 2)⁻¹
  have hsum := (hasSum_integral_iUnion (fun n ↦ (measurableSet_Ioc : MeasurableSet (U n)))
    hdis (hf.mono_set (iUnion_subset hU))).summable
  apply Summable.of_nonneg_of_le (fun n ↦ (inv_pos.2 (hg _ (tailSection_ge hd hg n))).le)
    _ (hsum.mul_left (4 / δ))
  intro n
  let w := g (x n)
  have hw : 0 < w := hg _ (tailSection_ge hd hg n)
  have hc : IntegrableOn (fun _ : ℝ ↦ (4 * w ^ 2)⁻¹) (U n) :=
    integrableOn_const (by simp [U, Real.volume_Ioc])
  have hbound := setIntegral_mono_on hc (hf.mono_set (hU n)) measurableSet_Ioc (fun t ht ↦ by
    have hh := tailSection_width hd hg hl n ⟨ht.1.le, ht.2⟩
    have hmass := (le_abs_self (g t - w)).trans hh
    have hnear : g t ≤ 2 * w := by nlinarith [mul_le_mul_of_nonneg_right hsmall hw.le]
    have hpos := hg t (hU n ht)
    have hsquare := pow_le_pow_left₀ hpos.le hnear 2
    exact inv_anti₀ (pow_pos hpos 2) (by linarith only [hsquare]))
  rw [setIntegral_const, Real.volume_real_Ioc_of_le (hm.monotone (Nat.le_succ n)),
    smul_eq_mul] at hbound
  change (x n + δ * w - x n) * (4 * w ^ 2)⁻¹ ≤ ∫ t in U n, F t at hbound
  calc
    w⁻¹ = (4 / δ) * ((x n + δ * w - x n) * (4 * w ^ 2)⁻¹) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound (by positivity)

end LambertianBilliards

module

public import LambertianBilliards.AdjacentMeans

/-! Finite overlap of dyadic blocks. -/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal

namespace LambertianBilliards

def dyadicBlock (N k : ℕ) : Set ℝ := Icc (2 ^ (N + k)) (4 * 2 ^ (N + k))

open Classical in
private theorem overlap (N n : ℕ) (x : ℝ) :
    ((Finset.range n).filter (fun k ↦ x ∈ dyadicBlock N k)).card ≤ 3 := by
  let s := (Finset.range n).filter (fun k ↦ x ∈ dyadicBlock N k)
  by_cases h : s.Nonempty
  · let k := s.min' h
    have hk : k ∈ s := s.min'_mem h
    have hxb : x ∈ dyadicBlock N k := (Finset.mem_filter.mp (show k ∈ (Finset.range n).filter
      (fun j ↦ x ∈ dyadicBlock N j) from hk)).2
    have hsub : s ⊆ Finset.Ico k (k + 3) := by
      intro j hj
      refine Finset.mem_Ico.2 ⟨s.min'_le _ hj, ?_⟩
      have hxl : x ∈ dyadicBlock N j := (Finset.mem_filter.mp (show j ∈ (Finset.range n).filter
        (fun i ↦ x ∈ dyadicBlock N i) from hj)).2
      by_contra! hn
      have he : (2 : ℝ) ^ (N + k + 3) ≤ 2 ^ (N + j) := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [pow_add] at he
      nlinarith [hxb.2, hxl.1, pow_pos (by norm_num : (0 : ℝ) < 2) (N + k)]
    simpa using Finset.card_le_card hsub
  · change s.card ≤ 3
    simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- Closed blocks are convenient for variance; their endpoints give overlap at most three. -/
theorem sum_dyadic_blocks (N n : ℕ) (I : Set ℝ) (hsub : ∀ k, dyadicBlock N k ⊆ I)
    {F : ℝ → ℝ → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    (∑ k ∈ Finset.range n, pairIntegral (dyadicBlock N k) F) ≤ 3 * pairIntegral I F := by
  classical
  let H := fun x ↦ ∫⁻ y in I, F x y
  have hH : Measurable H := hF.lintegral_prod_right'
  have hk (k : ℕ) : pairIntegral (dyadicBlock N k) F ≤ ∫⁻ x in I,
    (dyadicBlock N k).indicator H x := by
    rw [lintegral_indicator (show MeasurableSet (dyadicBlock N k) from measurableSet_Icc)]
    rw [Measure.restrict_restrict (show MeasurableSet (dyadicBlock N k) from measurableSet_Icc),
      inter_eq_left.mpr (hsub k)]
    exact lintegral_mono fun x ↦ lintegral_mono' (Measure.restrict_mono_set _ (hsub k)) le_rfl
  calc
    _ ≤ ∑ k ∈ Finset.range n, ∫⁻ x in I, (dyadicBlock N k).indicator H x :=
      Finset.sum_le_sum fun k _ ↦ hk k
    _ = ∫⁻ x in I, ∑ k ∈ Finset.range n, (dyadicBlock N k).indicator H x :=
      (lintegral_finsetSum _ (fun _ _ ↦ hH.indicator measurableSet_Icc)).symm
    _ ≤ ∫⁻ x in I, 3 * H x := by
      refine lintegral_mono fun x ↦ ?_
      simp only [Set.indicator, ← Finset.sum_filter]
      simpa using mul_le_mul_left (show (↑(((Finset.range n).filter (fun k ↦
        x ∈ dyadicBlock N k)).card) : ℝ≥0∞) ≤ 3
        by exact_mod_cast overlap N n x) (H x)
    _ = _ := by simp [H, pairIntegral, lintegral_const_mul' _ _ (by norm_num : (3 : ℝ≥0∞) ≠ ⊤)]

end LambertianBilliards

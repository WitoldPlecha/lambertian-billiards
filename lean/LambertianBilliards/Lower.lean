module

public import LambertianBilliards.DyadicCover
public import LambertianBilliards.Resistance
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! Positive energy on the tail when the integral test is finite. -/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal

namespace LambertianBilliards

noncomputable def dyadicMean (u : ℝ → ℝ) (N k : ℕ) :=
  cellMean u (2 ^ (N + k)) (2 * 2 ^ (N + k))

/-- Sum the costs of transitions between dyadic block means. Each point is in at
most three closed blocks, and the inverse conductances form the series resistance. -/
theorem dyadic_floor_of_steps {N : ℕ} {C : ℕ → ℝ} {K : ℝ} (hC : ∀ k, 0 < C k)
    (hs : Summable (fun k ↦ (C k)⁻¹)) (hK : 0 < K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (m : ℕ → ℝ) (F : ℝ → ℝ → ℝ≥0∞), Measurable (Function.uncurry F) →
      (∀ k, ENNReal.ofReal (C k * (m (k+1)-m k)^2 / K) ≤ pairIntegral (dyadicBlock N k) F) →
      m 0 = 1 → ∀ n, m n = 0 →
      ENNReal.ofReal δ ≤ 3 * pairIntegral (Ici ((2:ℝ)^N)) F := by
  let R := ∑' k, (C k)⁻¹
  have hR : 0 < R := (inv_pos.mpr (hC 0)).trans_le (hs.le_tsum 0 (fun k _ ↦
    (inv_pos.mpr (hC k)).le))
  refine ⟨R⁻¹ / K, div_pos (inv_pos.mpr hR) hK, ?_⟩
  intro m F hF hstep hone n hzero
  have hchain := uniform_chain_bound hC hs m n hone hzero
  have hbound : R⁻¹ ≤ chainEnergy C m n :=
    (inv_le_iff_one_le_mul₀ hR).2 (by simpa only [R, mul_comm (chainEnergy C m n)] using hchain)
  let I := Ici ((2:ℝ)^N)
  have hsets (k : ℕ) : dyadicBlock N k ⊆ I := fun _ hx ↦
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_add_right N k)).trans hx.1
  calc
    _ ≤ ENNReal.ofReal (chainEnergy C m n / K) := ENNReal.ofReal_le_ofReal (by gcongr)
    _ = ∑ k ∈ Finset.range n, ENNReal.ofReal (C k * (m (k + 1) - m k) ^ 2 / K) := by
      rw [chainEnergy, Finset.sum_div, ENNReal.ofReal_sum_of_nonneg]
      exact fun k _ ↦ div_nonneg (mul_nonneg (hC k).le (sq_nonneg _)) hK.le
    _ ≤ _ := (Finset.sum_le_sum (fun k _ ↦ hstep k)).trans (sum_dyadic_blocks N n I hsets hF)

end LambertianBilliards

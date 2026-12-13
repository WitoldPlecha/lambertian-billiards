module

public import LambertianBilliards.WidthTests
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Tactic

/-! Dyadic resistance and the telescoping step in the positive-capacity argument. -/

@[expose] public section

open Filter MeasureTheory Set Finset

namespace LambertianBilliards

/-- Cauchy condensation for a nonnegative tail density on the real half-line. -/
theorem integrableAtTop_iff_summable_dyadic {a : ℝ} {f : ℝ → ℝ}
    (anti : AntitoneOn f (Ici a)) (hp : ∀ x ≥ a, 0 ≤ f x) :
    IntegrableAtFilter f atTop volume ↔ Summable (fun k : ℕ ↦ (2:ℝ)^k * f (2^k)) := by
  obtain ⟨N, hN⟩ := exists_nat_ge a
  have hposN : ∀ᶠ n : ℕ in atTop, 0 ≤ f n := by
    filter_upwards [eventually_ge_atTop N] with n hn
    exact hp _ (hN.trans (by exact_mod_cast hn))
  have hantiN : ∀ᶠ n : ℕ in atTop, f (n + 1 : ℕ) ≤ f n := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have hx : a ≤ (n:ℝ) := hN.trans (by exact_mod_cast hn)
    have hle : (n:ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.le_succ n
    exact anti hx (hx.trans hle) hle
  have hcond := summable_condensed_iff_of_eventually_nonneg hposN hantiN
  have hdisc : IntegrableAtFilter f atTop volume ↔ Summable (fun n : ℕ ↦ f n) := by
    constructor
    · intro h
      obtain ⟨b, hb⟩ := integrableAtFilter_atTop_iff.mp h
      obtain ⟨M, hM⟩ := exists_nat_ge (max a b)
      have haM := (le_max_left a b).trans hM
      have hbM := (le_max_right a b).trans hM
      apply (anti.mono (Ici_subset_Ici.mpr haM)).summable_of_integrableOn_Ioi
      · exact hb.mono_set (fun x hx ↦ hbM.trans hx.le)
      · exact fun x hx ↦ hp _ (haM.trans hx.le)
    · intro h
      refine ⟨Ioi (N:ℝ), Ioi_mem_atTop _, ?_⟩
      exact (anti.mono (Ici_subset_Ici.mpr hN)).integrableOn_Ioi_of_summable_comp_add
        ((summable_nat_add_iff N).2 h) (fun x hx ↦ hp _ (hN.trans hx.le))
  simpa using hdisc.trans hcond.symm

/-- The log-plus test condenses for any nondecreasing positive half-width on the tail. -/
theorem finiteWidthTest_iff_summable_dyadic {g : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hg : ∀ x ≥ a, 0 < g x) (hm : MonotoneOn g (Ici a)) :
    FiniteWidthTest g ↔ Summable (fun k : ℕ ↦ (2:ℝ)^k / widthWeight g (2^k)) := by
  let f := fun x ↦ (widthWeight g x)⁻¹
  have hp (x : ℝ) (hx : a ≤ x) : 0 < widthWeight g x := by
    have hh := hg x hx; unfold widthWeight; positivity
  have anti : AntitoneOn f (Ici a) := by
    intro x hx y hy hxy
    apply inv_anti₀ (hp _ hx)
    have h₁ := widthWeight_mono (g := g) (h := fun _ ↦ g y) (ha.trans_le hx) (hg x hx)
      (hm hx hy hxy)
    apply h₁.trans
    unfold widthWeight
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply add_le_add le_rfl
    apply max_le_max le_rfl
    exact Real.log_le_log (div_pos (ha.trans_le hx) (hg y hy))
      (div_le_div_of_nonneg_right hxy (hg y hy).le)
  simpa only [FiniteWidthTest,f,div_eq_mul_inv] using integrableAtTop_iff_summable_dyadic anti
    (fun x hx ↦ inv_nonneg.2 (hp x hx).le)

/-- Energy of consecutive block means. The index 0 can represent any initial dyadic block. -/
def chainEnergy (C m : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range n, C k * (m (k + 1) - m k) ^ 2

noncomputable def resistance (C : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ range n, (C k)⁻¹

theorem resistance_bound {C : ℕ → ℝ} (hC : ∀ k, 0 < C k) (m : ℕ → ℝ) (n : ℕ) :
    (m n - m 0) ^ 2 ≤ resistance C n * chainEnergy C m n := by
  have h := sq_sum_div_le_sum_sq_div (range n) (fun k ↦ m (k + 1) - m k)
    (g := fun k ↦ (C k)⁻¹) (fun k _ ↦ inv_pos.mpr (hC k))
  rw [sum_range_sub] at h
  cases n with
  | zero => simp [resistance, chainEnergy]
  | succ n =>
    have hr : 0 < resistance C (n + 1) :=
      sum_pos (fun k _ ↦ inv_pos.mpr (hC k)) (nonempty_range_iff.mpr (by omega))
    have h' := (div_le_iff₀ hr).1 h
    simpa [chainEnergy, div_inv_eq_mul, mul_comm] using h'

/-- Every compactly supported test whose first block has mean one has a uniform energy floor
when the resistances are summable. -/
theorem uniform_chain_bound {C : ℕ → ℝ} (hC : ∀ k, 0 < C k)
    (hs : Summable fun k ↦ (C k)⁻¹) (m : ℕ → ℝ) (n : ℕ) (h₀ : m 0 = 1) (hn : m n = 0) :
    1 ≤ (∑' k, (C k)⁻¹) * chainEnergy C m n := by
  have he := resistance_bound hC m n
  rw [h₀, hn] at he
  have hr : resistance C n ≤ ∑' k, (C k)⁻¹ := hs.sum_le_tsum _ fun k _ ↦ (inv_pos.mpr (hC k)).le
  have hpos : 0 ≤ chainEnergy C m n := sum_nonneg fun k _ ↦ mul_nonneg (hC k).le (sq_nonneg _)
  exact le_trans (by simpa using he) (mul_le_mul_of_nonneg_right hr hpos)

end LambertianBilliards

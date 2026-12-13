module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Data.EReal.Basic
public import Mathlib.Tactic

/-! Pathwise passage from collisions to unit-speed physical time. -/

@[expose] public section

open Filter Set MeasureTheory
open scoped ENNReal

namespace LambertianBilliards

noncomputable def collisionTime (z : ℕ → ℝ × ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, Real.sqrt (((z (k + 1)).1 - (z k).1) ^ 2 + ((z (k + 1)).2 - (z k).2) ^ 2)

/-- The Euclidean chord length added to the clock equals the duration of a unit-speed flight. -/
theorem unitSpeed_flight_length {T vx vy : ℝ} (hT : 0 ≤ T) (hv : vx ^ 2 + vy ^ 2 = 1) :
    Real.sqrt ((T * vx) ^ 2 + (T * vy) ^ 2) = T := by
  rw [show (T * vx) ^ 2 + (T * vy) ^ 2 = T ^ 2 by
    nlinarith only [congrArg (fun a : ℝ ↦ T ^ 2 * a) hv], Real.sqrt_sq hT]

theorem displacement_le_time (z : ℕ → ℝ × ℝ) (n : ℕ) :
    |(z n).1 - (z 0).1| ≤ collisionTime z n := by
  induction n with
  | zero => simp [collisionTime]
  | succ n ih =>
    rw [collisionTime, Finset.sum_range_succ]
    have hx : |(z (n + 1)).1 - (z n).1| ≤ Real.sqrt (((z (n + 1)).1 - (z n).1) ^ 2 +
      ((z (n + 1)).2 - (z n).2) ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; apply Real.sqrt_le_sqrt; linarith [sq_nonneg ((z (n + 1)).2 -
        (z n).2)]
    have htri := abs_sub_le (z (n + 1)).1 (z n).1 (z 0).1
    change _ ≤ collisionTime z n + _
    linarith

theorem collisionTime_tendsto (z : ℕ → ℝ × ℝ) (h : ∀ R : ℝ, ∃ n, R ≤ (z n).1) :
    Tendsto (collisionTime z) atTop atTop := by
  have hm : Monotone (collisionTime z) := monotone_nat_of_le_succ fun n ↦ by
    simp [collisionTime, Finset.sum_range_succ, Real.sqrt_nonneg]
  apply hm.tendsto_atTop_atTop_iff.2
  intro R
  obtain ⟨n, hn⟩ := h (R + (z 0).1)
  exact ⟨n, le_trans (by linarith [le_abs_self ((z n).1 - (z 0).1)]) (displacement_le_time z n)⟩

theorem interpolate_between (x y : ℝ) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    min x y ≤ (1 - s) * x + s * y ∧ (1 - s) * x + s * y ≤ max x y := by
  rcases le_total x y with h | h
  · simp only [min_eq_left h, max_eq_right h]
    constructor <;> nlinarith [mul_nonneg hs (sub_nonneg.mpr h),
      mul_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr h)]
  · simp only [min_eq_right h, max_eq_left h]
    constructor <;> nlinarith [mul_nonneg hs (sub_nonneg.mpr h),
      mul_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr h)]

/-- The recurrent conclusion as visits at arbitrarily late times to every
neighborhood of the cap and beyond every horizontal level. -/
def OscillatesFrom {ι : Type*} [Preorder ι] (A : ℝ) (x : ι → ℝ) : Prop :=
  (∀ᶠ i in atTop, A ≤ x i) ∧ (∀ ε > 0, ∃ᶠ i in atTop, x i < A + ε) ∧
    ∀ R : ℝ, ∃ᶠ i in atTop, R ≤ x i

theorem OscillatesFrom.limits {ι : Type*} [Preorder ι] {A : ℝ} {x : ι → ℝ}
    (h : OscillatesFrom A x) :
    liminf (fun i ↦ (x i : EReal)) atTop = A ∧ limsup (fun i ↦ (x i : EReal)) atTop = ⊤ := by
  constructor
  · apply le_antisymm _ (le_liminf_of_le (by isBoundedDefault) (h.1.mono fun _ h ↦
      EReal.coe_le_coe h))
    by_contra! hlt
    obtain ⟨r, hr, hlim⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
    have hA := EReal.coe_lt_coe_iff.1 hr
    have hf := (h.2.1 (r - A) (sub_pos.2 hA)).mono (fun i hi ↦
      EReal.coe_le_coe (show x i ≤ r by linarith))
    exact (not_lt_of_ge (liminf_le_of_frequently_le' hf)) hlim
  · apply (EReal.eq_top_iff_forall_lt _).2
    intro r
    have hh := (h.2.2 (r + 1)).mono (fun i hi ↦ EReal.coe_le_coe hi)
    exact lt_of_lt_of_le (EReal.coe_lt_coe (by linarith : r < r + 1))
      (le_limsup_of_frequently_le' hh)

private theorem eventually_lower_in_flight {x T : ℕ → ℝ} {Y : ℝ → ℝ} {b : ℝ}
    (ht : Tendsto T atTop atTop)
    (hmin : ∀ n t, T n ≤ t → t < T (n + 1) → min (x n) (x (n + 1)) ≤ Y t)
    (h : ∀ᶠ n in atTop, b ≤ x n) : ∀ᶠ t in atTop, b ≤ Y t := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (T N)] with t htN
  obtain ⟨k, hk, hl, hr⟩ := ht.exists_le_lt_succ htN
  exact (le_min (hN k hk) (hN (k + 1) (by omega))).trans (hmin k t hl hr)

theorem escape_in_physical_time {x T : ℕ → ℝ} {Y : ℝ → ℝ} (ht : Tendsto T atTop atTop)
    (hmin : ∀ n t, T n ≤ t → t < T (n + 1) → min (x n) (x (n + 1)) ≤ Y t)
    (hx : Tendsto x atTop atTop) : Tendsto Y atTop atTop :=
  tendsto_atTop.2 fun b ↦ eventually_lower_in_flight ht hmin (hx.eventually_ge_atTop b)

theorem oscillation_in_physical_time {x T : ℕ → ℝ} {Y : ℝ → ℝ} {A : ℝ}
    (ht : Tendsto T atTop atTop) (hhit : ∀ n, Y (T n) = x n)
    (hmin : ∀ n t, T n ≤ t → t < T (n + 1) → min (x n) (x (n + 1)) ≤ Y t)
    (hx : OscillatesFrom A x) : OscillatesFrom A Y := by
  have hf (P : ℝ → Prop) (h : ∃ᶠ n in atTop, P (x n)) : ∃ᶠ t in atTop, P (Y t) := by
    intro hn
    exact h (by simpa only [hhit] using ht.eventually hn)
  exact ⟨eventually_lower_in_flight ht hmin hx.1, fun ε hε ↦ hf (fun y ↦ y < A + ε) (hx.2.1 ε hε),
    fun R ↦ hf (fun y ↦ R ≤ y) (hx.2.2 R)⟩

end LambertianBilliards

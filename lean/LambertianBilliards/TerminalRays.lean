module

public import LambertianBilliards.FiniteFlights

/-! Geometry of infinite flights between independent finite graph walls. -/

@[expose] public section

open Real Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace LambertianBilliards

private theorem slope_nonneg_of_affine_pos {a b : ℝ} (h : ∀ t > 0, 0 < a + t * b) : 0 ≤ b := by
  by_contra! hb
  let t := (|a|+1) / (-b)
  have ht : 0 < t := div_pos (by positivity) (neg_pos.2 hb)
  have he : t * b = -(|a|+1) := by dsimp [t]; field_simp [hb.ne]
  have hh := h t ht
  rw [he] at hh
  linarith [le_abs_self a]

/-- A terminal flight in a graph channel with a finite left endpoint must go right. -/
theorem terminalRay_right {A : ℝ} {l u : ℝ → ℝ} {p v : Plane}
    (hv : v ≠ 0) (h : exitLength (graphChannel A l u) (p, v) = ⊤) : 0 < v.1 := by
  have hi := exitLength_eq_top_iff.1 h
  have hx : 0 ≤ v.1 := slope_nonneg_of_affine_pos (a := p.1 - A) (fun t ht ↦ by
    have hh := (hi t ht).1; change A < p.1 + t * v.1 at hh; linarith)
  refine hx.lt_of_ne' (fun hz ↦ hv ?_)
  have low (t : ℝ) (ht : 0 < t) := (hi t ht).2.1
  have high (t : ℝ) (ht : 0 < t) := (hi t ht).2.2
  dsimp [ray] at low high
  simp only [hz, mul_zero, add_zero] at low high
  have hy : 0 ≤ v.2 := slope_nonneg_of_affine_pos (a := p.2 - l p.1)
    (fun t ht ↦ by linarith [low t ht])
  have hy' : 0 ≤ -v.2 := slope_nonneg_of_affine_pos (a := u p.1 - p.2)
    (fun t ht ↦ by linarith [high t ht])
  exact Prod.ext hz (by change v.2 = 0; linarith)

private theorem terminalRay_section {A x : ℝ} {l u : ℝ → ℝ} {p v : Plane}
    (hv : v ≠ 0) (h : exitLength (graphChannel A l u) (p, v) = ⊤) (hx : p.1 < x) :
    p.2 + (x - p.1) * (v.2 / v.1) ∈ Ioo (l x) (u x) := by
  have hv₁ := terminalRay_right hv h
  have hh := (exitLength_eq_top_iff.1 h _ (div_pos (sub_pos.2 hx) hv₁)).2
  change l (p.1 + (x - p.1) / v.1 * v.1) < p.2 + (x - p.1) / v.1 * v.2 ∧
    p.2 + (x - p.1) / v.1 * v.2 < u (p.1 + (x - p.1) / v.1 * v.1) at hh
  simpa only [mem_Ioo, div_mul_cancel₀ _ hv₁.ne', add_sub_cancel, div_mul_eq_mul_div,
    mul_div_assoc] using hh

/-- Two different terminal slopes would consume a linearly increasing vertical separation. -/
theorem terminalRay_slope_bound {A x : ℝ} {l u : ℝ → ℝ} {p v w : Plane}
    (hv : v ≠ 0) (hw : w ≠ 0) (hv' : exitLength (graphChannel A l u) (p, v) = ⊤)
    (hw' : exitLength (graphChannel A l u) (p, w) = ⊤) (hx : p.1 < x) :
    |v.2 / v.1 - w.2 / w.1| * (x - p.1) ≤ 2 * halfWidth l u x := by
  have h₁ := terminalRay_section hv hv' hx
  have h₂ := terminalRay_section hw hw' hx
  rcases h₁ with ⟨h₁, h₂'⟩
  rcases h₂ with ⟨h₃, h₄⟩
  unfold halfWidth
  cases abs_cases (v.2 / v.1 - w.2 / w.1) with
  | inl h => rw [h.1]; nlinarith
  | inr h => rw [h.1]; nlinarith

/-- A single sequence of sublinear sections suffices to determine the direction of any
terminal ray from a given source. No monotonicity or smoothness is used. -/
theorem terminalRay_slope_unique {A : ℝ} {l u : ℝ → ℝ} {p v w : Plane} {s : ℕ → ℝ}
    (hs : Tendsto s atTop atTop)
    (hg : Tendsto (fun n ↦ halfWidth l u (s n) / s n) atTop (𝓝 0))
    (hv : v ≠ 0) (hw : w ≠ 0) (hv' : exitLength (graphChannel A l u) (p, v) = ⊤)
    (hw' : exitLength (graphChannel A l u) (p, w) = ⊤) : v.2 / v.1 = w.2 / w.1 := by
  let d := |v.2 / v.1 - w.2 / w.1|
  have h₁ := (tendsto_const_nhds (x := p.1)).div_atTop hs
  have hleft := ((tendsto_const_nhds (x := (1 : ℝ))).sub h₁).const_mul d
  have hright := hg.const_mul 2
  have hle : d * (1 - 0) ≤ 2 * 0 := le_of_tendsto_of_tendsto hleft hright (by
    filter_upwards [hs.eventually_gt_atTop p.1, hs.eventually_gt_atTop 0] with n hn hn'
    have hb := (div_le_div_iff_of_pos_right hn').2 (terminalRay_slope_bound hv hw hv' hw' hn)
    change d * (1 - p.1 / s n) ≤ 2 * (halfWidth l u (s n) / s n)
    change d * (s n - p.1) / s n ≤ 2 * halfWidth l u (s n) / s n at hb
    convert hb using 1 <;> field_simp)
  simp only [sub_zero, mul_one, mul_zero] at hle
  exact sub_eq_zero.mp (abs_nonpos_iff.1 hle)

noncomputable def angleVector (φ : ℝ) : Plane := (cos φ, sin φ)

theorem angleVector_ne_zero (φ : ℝ) : angleVector φ ≠ 0 := by
  intro h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  change cos φ = 0 at hx
  change sin φ = 0 at hy
  have := sin_sq_add_cos_sq φ
  simp [hx, hy] at this

/-- From a fixed source all the terminal angles coincide modulo π. In particular even
a real-valued angle drawn before reduction modulo 2π has only countably many exceptions. -/
theorem countable_terminalAngles {A : ℝ} {l u : ℝ → ℝ} {s : ℕ → ℝ}
    (hs : Tendsto s atTop atTop)
    (hg : Tendsto (fun n ↦ halfWidth l u (s n) / s n) atTop (𝓝 0)) (p : Plane) (α : ℝ) :
    {θ | exitLength (graphChannel A l u) (p, angleVector (α + θ)) = ⊤}.Countable := by
  let E := {θ | exitLength (graphChannel A l u) (p, angleVector (α + θ)) = ⊤}
  change E.Countable
  rcases E.eq_empty_or_nonempty with he | ⟨θ₀, h₀⟩
  · simp [he]
  apply (countable_range (fun n : ℤ ↦ θ₀ + n * π)).mono
  intro θ hθ
  have h := terminalRay_slope_unique hs hg (angleVector_ne_zero _) (angleVector_ne_zero _) hθ h₀
  have hv := terminalRay_right (angleVector_ne_zero _) hθ
  have hw := terminalRay_right (angleVector_ne_zero _) h₀
  change 0 < cos (α + θ) at hv
  change 0 < cos (α + θ₀) at hw
  change sin (α + θ) / cos (α + θ) = sin (α + θ₀) / cos (α + θ₀) at h
  have hz : sin ((α + θ) - (α + θ₀)) = 0 := by
    rw [sin_sub]
    linarith [(div_eq_div_iff hv.ne' hw.ne').1 h]
  obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 hz
  exact ⟨n, by dsimp; linarith⟩

theorem ae_flightLength_ne_top_of_subsequence {A : ℝ} {l u : ℝ → ℝ} {s : ℕ → ℝ}
    (hs : Tendsto s atTop atTop)
    (hg : Tendsto (fun n ↦ halfWidth l u (s n) / s n) atTop (𝓝 0))
    (p : Plane) (α : ℝ) (μ : Measure ℝ) [NullSingletonClass μ] :
    ∀ᵐ θ ∂μ, exitLength (graphChannel A l u) (p, angleVector (α + θ)) ≠ ⊤ := by
  exact ae_iff.2 (by simpa using (countable_terminalAngles hs hg p α).measure_zero μ)


end LambertianBilliards

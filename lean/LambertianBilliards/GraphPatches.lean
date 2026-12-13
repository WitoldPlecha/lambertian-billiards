module

public import LambertianBilliards.GraphGeometry
public import LambertianBilliards.PatchFlux

/-! The differentiable pieces of two independent walls are reflecting patches. -/

@[expose] public section

open Set Real Filter MeasureTheory
open scoped Topology ENNReal

namespace LambertianBilliards

/-- The domain keeps only regular points. No global differentiability of the wall is assumed. -/
noncomputable def graphArc (A : ℝ) (f : ℝ → ℝ) (hf : Measurable f) : FlightArc where
  domain := Ioi A ∩ {x | DifferentiableAt ℝ f x}
  domainMeas := measurableSet_Ioi.inter (measurableSet_of_differentiableAt ℝ f)
  point x := (x, f x)
  pointMeas := measurable_id.prodMk hf
  tangent x := (1, deriv f x)
  tangentMeas := measurable_const.prodMk (measurable_deriv f)
  dx x _ := hasDerivAt_id x
  dy _ hx := hx.2.hasDerivAt
  regular x _ := by positivity
  injective _ _ _ _ he := congrArg Prod.fst he

private theorem graph_change_deriv {f : ℝ → ℝ} {x dx : ℝ} (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun r : ℝ ↦ f (x + r * dx)) (deriv f x * dx) 0 := by
  have hx : HasDerivAt (fun r : ℝ ↦ x + r * dx) dx 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const dx).const_add x)
  have h := (by simpa using hf.hasDerivAt : HasDerivAt f (deriv f x) (x + 0 * dx))
  exact h.comp 0 hx

private theorem right_deriv_nonneg {f : ℝ → ℝ} {k : ℝ} (hf : HasDerivAt f k 0)
    (hp : ∀ᶠ r in 𝓝[>] 0, f 0 ≤ f r) : 0 ≤ k := by
  apply ge_of_tendsto hf.tendsto_slope_zero_right
  filter_upwards [hp, self_mem_nhdsWithin] with r hr hr'
  simpa only [zero_add, smul_eq_mul] using
    mul_nonneg (inv_nonneg.2 (le_of_lt hr')) (sub_nonneg.2 hr)

private theorem right_gap_pos {f : ℝ → ℝ} {k : ℝ} (hf : HasDerivAt f k 0) (hk : 0 < k) :
    ∀ᶠ r in 𝓝[>] 0, f 0 < f r := by
  filter_upwards [hf.tendsto_slope_zero_right.eventually (lt_mem_nhds hk), self_mem_nhdsWithin]
    with r hr hr'
  simp only [zero_add, smul_eq_mul] at hr
  exact sub_pos.1 (pos_of_mul_pos_right hr (inv_pos.2 hr').le)

private theorem upper_clearance {A x : ℝ} {l u : ℝ → ℝ} {w : Plane}
    (hu : DifferentiableAt ℝ u x) (hv : clearChord (graphChannel A l u) (x, u x) w) :
    0 ≤ crossProd (w - (x, u x)) (1, deriv u x) := by
  let d := w - (x, u x)
  let f := fun r : ℝ ↦ u (x + r * d.1) - (u x + r * d.2)
  have hf : HasDerivAt f (deriv u x * d.1 - d.2) 0 := by
    apply (graph_change_deriv hu).sub
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const d.2).const_add (u x))
  have h := right_deriv_nonneg hf (by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with r hr hr'
    have hh := (hv.2 ⟨hr, hr'⟩).2.2
    change u x + r * d.2 < u (x + r * d.1) at hh
    simp [f]; linarith)
  change 0 ≤ d.1 * deriv u x - d.2 * 1
  linarith

private theorem lower_clearance {A x : ℝ} {l u : ℝ → ℝ} {w : Plane}
    (hl : DifferentiableAt ℝ l x) (hv : clearChord (graphChannel A l u) (x, l x) w) :
    0 ≤ -(crossProd (w - (x, l x)) (1, deriv l x)) := by
  let d := w - (x, l x)
  let f := fun r : ℝ ↦ (l x + r * d.2) - l (x + r * d.1)
  have hf : HasDerivAt f (d.2 - deriv l x * d.1) 0 := by
    apply HasDerivAt.sub _ (graph_change_deriv hl)
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const d.2).const_add (l x))
  have h := right_deriv_nonneg hf (by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with r hr hr'
    have hh := (hv.2 ⟨hr, hr'⟩).2.1
    change l (x + r * d.1) < l x + r * d.2 at hh
    simp [f]; linarith)
  change 0 ≤ -(d.1 * deriv l x - d.2 * 1)
  linarith

noncomputable def upperGraphPatch (A : ℝ) (l u : ℝ → ℝ) (hu : Measurable u) :
    ReflectingPatch (graphChannel A l u) where
  toFlightArc := graphArc A u hu
  sign := 1
  sign_sq := by norm_num
  outside x _ h := lt_irrefl _ h.2.2
  inward x hx w h := by
    change 0 ≤ 1 * crossProd (w - (x, u x)) (1, deriv u x)
    simpa only [one_mul] using upper_clearance (A := A) (l := l) (u := u) hx.2 h

noncomputable def lowerGraphPatch (A : ℝ) (l u : ℝ → ℝ) (hl : Measurable l) :
    ReflectingPatch (graphChannel A l u) where
  toFlightArc := graphArc A l hl
  sign := -1
  sign_sq := by norm_num
  outside x _ h := lt_irrefl _ h.2.1
  inward x hx w h := by
    change 0 ≤ (-1) * crossProd (w - (x, l x)) (1, deriv l x)
    simpa only [neg_one_mul] using lower_clearance (A := A) (l := l) (u := u) hx.2 h

/-- At a differentiable upper-wall point, strict incidence gives an actual positive first flight. -/
theorem upperGraph_inward_flight {A x : ℝ} {l u : ℝ → ℝ} {v : Plane}
    (hx : A < x) (hg : l x < u x) (hl : ContinuousAt l x) (hu : DifferentiableAt ℝ u x)
    (hin : v.2 < deriv u x * v.1) : 0 < exitLength (graphChannel A l u) ((x, u x), v) := by
  let f := fun r : ℝ ↦ u (x + r * v.1) - (u x + r * v.2)
  have hf : HasDerivAt f (deriv u x * v.1 - v.2) 0 := by
    apply (graph_change_deriv hu).sub
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add (u x))
  have hleft : ∀ᶠ r in 𝓝 (0 : ℝ), A < x + r * v.1 := by
    apply ContinuousAt.eventually_lt continuousAt_const (by fun_prop); simpa
  have hlo : ∀ᶠ r in 𝓝 (0 : ℝ), l (x + r * v.1) < u x + r * v.2 := by
    apply ContinuousAt.eventually_lt (ContinuousAt.comp (g := l) (by simpa using hl) (by fun_prop))
      (by fun_prop); simpa
  have hall : ∀ᶠ r in 𝓝[>] (0 : ℝ), ray ((x, u x), v) r ∈ graphChannel A l u := by
    filter_upwards [hleft.filter_mono nhdsWithin_le_nhds, hlo.filter_mono nhdsWithin_le_nhds,
      right_gap_pos hf (sub_pos.2 hin)] with r hr hr' hh
    simp only [f, zero_mul, add_zero, sub_self] at hh
    exact ⟨hr, hr', sub_pos.1 hh⟩
  obtain ⟨r, hr, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hall
  exact exitLength_pos_of_inward hr hs

/-- At a differentiable lower-wall point, strict incidence gives an actual positive first flight. -/
theorem lowerGraph_inward_flight {A x : ℝ} {l u : ℝ → ℝ} {v : Plane}
    (hx : A < x) (hg : l x < u x) (hu : ContinuousAt u x) (hl : DifferentiableAt ℝ l x)
    (hin : deriv l x * v.1 < v.2) : 0 < exitLength (graphChannel A l u) ((x, l x), v) := by
  let f := fun r : ℝ ↦ (l x + r * v.2) - l (x + r * v.1)
  have hf : HasDerivAt f (v.2 - deriv l x * v.1) 0 := by
    apply HasDerivAt.sub _ (graph_change_deriv hl)
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add (l x))
  have hleft : ∀ᶠ r in 𝓝 (0 : ℝ), A < x + r * v.1 := by
    apply ContinuousAt.eventually_lt continuousAt_const (by fun_prop); simpa
  have hup : ∀ᶠ r in 𝓝 (0 : ℝ), l x + r * v.2 < u (x + r * v.1) := by
    apply ContinuousAt.eventually_lt (by fun_prop)
      (ContinuousAt.comp (g := u) (by simpa using hu) (by fun_prop)); simpa
  have hall : ∀ᶠ r in 𝓝[>] (0 : ℝ), ray ((x, l x), v) r ∈ graphChannel A l u := by
    filter_upwards [hleft.filter_mono nhdsWithin_le_nhds, hup.filter_mono nhdsWithin_le_nhds,
      right_gap_pos hf (sub_pos.2 hin)] with r hr hr' hh
    simp only [f, zero_mul, add_zero, sub_self] at hh
    exact ⟨hr, sub_pos.1 hh, hr'⟩
  obtain ⟨r, hr, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hall
  exact exitLength_pos_of_inward hr hs

end LambertianBilliards

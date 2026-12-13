module

public import LambertianBilliards.FinitePatchFlux
public import LambertianBilliards.GraphPatches
public import LambertianBilliards.TerminalRays

/-! The finite-collision cosine kernel for a channel with independent graph walls. -/

@[expose] public section

open Set Real Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace LambertianBilliards

/-- Upper and lower walls have distinct inward frames. On the vertical face the
inward normal is horizontal. A separate law specifies an admissible corner launch. -/
noncomputable def graphDirection (A : ℝ) (l u : ℝ → ℝ) (p : Boundary (graphChannel A l u) × ℝ) :
    Plane :=
  let z := p.1.val
  if z.1 = A then frameDir (0, 1) 1 p.2
  else if z.2 = u z.1 then frameDir (1, deriv u z.1) 1 p.2
  else frameDir (1, deriv l z.1) (-1) p.2

theorem measurable_graphDirection {A : ℝ} {l u : ℝ → ℝ} (hu : Measurable u) :
    Measurable (graphDirection A l u) := by
  have hx : Measurable (fun p : Boundary (graphChannel A l u) × ℝ ↦ p.1.val.1) :=
    measurable_fst.comp (measurable_subtypeVal.comp measurable_fst)
  have hy : Measurable (fun p : Boundary (graphChannel A l u) × ℝ ↦ p.1.val.2) :=
    measurable_snd.comp (measurable_subtypeVal.comp measurable_fst)
  unfold graphDirection
  refine Measurable.ite (measurableSet_eq_fun hx measurable_const) ?_ ?_
  · unfold frameDir vecLen; fun_prop
  · apply Measurable.ite (measurableSet_eq_fun hy (hu.comp hx))
    all_goals unfold frameDir vecLen; fun_prop

noncomputable def graphFiniteKernel {A : ℝ} {l u : ℝ → ℝ} (hD : IsOpen (graphChannel A l u))
    (hu : Measurable u) : Kernel (Boundary (graphChannel A l u)) (Boundary (graphChannel A l u)) :=
  finiteFlightKernel hD (measurable_graphDirection hu) (Kernel.const _ lambertAngleLaw)

instance {A : ℝ} {l u : ℝ → ℝ} (hD : IsOpen (graphChannel A l u)) (hu : Measurable u) :
    IsFiniteKernel (graphFiniteKernel hD hu) := by
  unfold graphFiniteKernel
  infer_instance


/-- Link between the finite boundary kernel and the regular-patch formula. The target
may contain the launch point, including on a wall which can see itself. -/
theorem graphFiniteKernel_patch {A : ℝ} {l u : ℝ → ℝ} (hD : IsOpen (graphChannel A l u))
    (hu : Measurable u) (a : ReflectingPatch (graphChannel A l u)) {x : ℝ}
    {z : Boundary (graphChannel A l u)} (hz : z.val = a.point x)
    (hframe : ∀ θ, graphDirection A l u (z, θ) = frameDir (a.tangent x) a.sign θ)
    {C : Set Plane} (hC : MeasurableSet C) :
    graphFiniteKernel hD hu z (Subtype.val ⁻¹' C) = finitePatchMass a x C := by
  let dir := graphDirection A l u
  have hm : Measurable (fun θ ↦ boundaryStep hD dir (z, θ)) :=
    (measurable_boundaryStep hD (measurable_graphDirection hu)).comp measurable_prodMk_left
  rw [graphFiniteKernel, finiteFlightKernel_row, Measure.map_apply hm (measurable_subtypeVal hC),
    Measure.restrict_apply (hm (measurable_subtypeVal hC)), Kernel.const_apply]
  apply congrArg lambertAngleLaw
  ext θ
  change (rayEndpoint _ (z.val, dir (z, θ)) ∈ C ∧ exitLength _ (z.val, dir (z, θ)) ∈ Ioo 0 ⊤) ↔ _
  simp only [dir, hframe θ, hz, ReflectingPatch.emit, mem_ofPred_eq]
  exact and_comm

theorem graphDirection_at_upper {A x : ℝ} {l u : ℝ → ℝ} (hu : Measurable u)
    (hx : A < x) {z : Boundary (graphChannel A l u)} (hz : z.val = (x, u x)) (θ : ℝ) :
    graphDirection A l u (z, θ) = frameDir ((upperGraphPatch A l u hu).tangent x) 1 θ := by
  simp [graphDirection, hz, hx.ne', upperGraphPatch, graphArc]

theorem graphDirection_at_lower {A x : ℝ} {l u : ℝ → ℝ} (hl : Measurable l)
    (hx : A < x) (hg : l x < u x) {z : Boundary (graphChannel A l u)}
      (hz : z.val = (x, l x)) (θ : ℝ) :
    graphDirection A l u (z, θ) = frameDir ((lowerGraphPatch A l u hl).tangent x) (-1) θ := by
  simp [graphDirection, hz, hx.ne', hg.ne, lowerGraphPatch, graphArc]

/-- Almost every Lambertian launch from a differentiable side point enters the open channel,
even if that same launch later becomes a terminal ray. -/
theorem ae_graph_upper_flight_pos {A x : ℝ} {l u : ℝ → ℝ} (hx : A < x) (hg : l x < u x)
    (hl : ContinuousAt l x) (hu : DifferentiableAt ℝ u x) :
    ∀ᵐ θ ∂lambertAngleLaw, 0 < exitLength (graphChannel A l u)
      ((x, u x), frameDir (1, deriv u x) 1 θ) := by
  filter_upwards [ae_lambert_inward] with θ hθ
  apply upperGraph_inward_flight hx hg hl hu
  have hc := cos_pos_of_mem_Ioo hθ
  have hn : 0 < vecLen (1, deriv u x) := vecLen_pos (by simp)
  unfold frameDir
  dsimp only
  rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hn]
  nlinarith [mul_nonneg (sq_nonneg (deriv u x)) hc.le]

theorem ae_graph_lower_flight_pos {A x : ℝ} {l u : ℝ → ℝ} (hx : A < x) (hg : l x < u x)
    (hu : ContinuousAt u x) (hl : DifferentiableAt ℝ l x) :
    ∀ᵐ θ ∂lambertAngleLaw, 0 < exitLength (graphChannel A l u)
      ((x, l x), frameDir (1, deriv l x) (-1) θ) := by
  filter_upwards [ae_lambert_inward] with θ hθ
  apply lowerGraph_inward_flight hx hg hu hl
  have hc := cos_pos_of_mem_Ioo hθ
  have hn : 0 < vecLen (1, deriv l x) := vecLen_pos (by simp)
  unfold frameDir
  dsimp only
  rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hn]
  nlinarith [mul_nonneg (sq_nonneg (deriv l x)) hc.le]

/-- A sublinear sequence of sections allows at most one terminal unit vector from a
given source, even before specifying how its inward frame represents angles. -/
theorem terminal_unit_direction_unique {A : ℝ} {l u : ℝ → ℝ} {s : ℕ → ℝ} {p v w : Plane}
    (hs : Tendsto s atTop atTop) (hg : Tendsto (fun n ↦ halfWidth l u (s n) / s n) atTop (𝓝 0))
    (hv : v.1 ^ 2 + v.2 ^ 2 = 1) (hw : w.1 ^ 2 + w.2 ^ 2 = 1)
    (hv' : exitLength (graphChannel A l u) (p, v) = ⊤)
    (hw' : exitLength (graphChannel A l u) (p, w) = ⊤) : v = w := by
  have hv0 : v ≠ 0 := fun he ↦ by simp [he] at hv
  have hw0 : w ≠ 0 := fun he ↦ by simp [he] at hw
  have hvx := terminalRay_right hv0 hv'
  have hwx := terminalRay_right hw0 hw'
  let k := v.2 / v.1
  have hkv : v.2 = k * v.1 := by dsimp [k]; field_simp
  have hkw : w.2 = k * w.1 :=
    (div_eq_iff hwx.ne').1 (terminalRay_slope_unique hs hg hv0 hw0 hv' hw').symm
  rw [hkv] at hv
  rw [hkw] at hw
  have he : v.1 ^ 2 * (1 + k ^ 2) = w.1 ^ 2 * (1 + k ^ 2) := by nlinarith only [hv, hw]
  have hx := (sq_eq_sq₀ hvx.le hwx.le).1 ((mul_right_cancel₀ (by positivity : 1 + k ^ 2 ≠ 0)) he)
  exact Prod.ext hx (by rw [hkv, hkw, hx])

theorem ae_no_terminal_from_frame {A : ℝ} {l u : ℝ → ℝ} {s : ℕ → ℝ}
    (hs : Tendsto s atTop atTop) (hg : Tendsto (fun n ↦ halfWidth l u (s n) / s n) atTop (𝓝 0))
    (p v : Plane) {k : ℝ} (hk : k ^ 2 = 1) (hv : 0 < vecLen v) :
    ∀ᵐ θ ∂lambertAngleLaw, exitLength (graphChannel A l u) (p, frameDir v k θ) ≠ ⊤ := by
  let E := {θ | θ ∈ Ioo (-(π / 2)) (π / 2) ∧
    exitLength (graphChannel A l u) (p, frameDir v k θ) = ⊤}
  have hsub : E.Subsingleton := by
    intro θ hθ φ hφ
    have he := terminal_unit_direction_unique hs hg (frameDir_sq hk hv θ)
      (frameDir_sq hk hv φ) hθ.2 hφ.2
    have hh := frame_projection hk hv zero_lt_one
      (show θ ∈ Icc (-(π / 2)) (π / 2) from ⟨hθ.1.1.le, hθ.1.2.le⟩)
    rw [he] at hh
    exact hh.symm.trans (frame_projection hk hv zero_lt_one ⟨hφ.1.1.le, hφ.1.2.le⟩)
  have ha : ∀ᵐ θ ∂lambertAngleLaw, θ ∉ E := lambert_ac.ae_le (ae_iff.2 (by
    simpa using hsub.countable.measure_zero (volume : Measure ℝ)))
  filter_upwards [ae_lambert_inward, ha] with θ hθ hn
  exact fun ht ↦ hn ⟨hθ, ht⟩


end LambertianBilliards

module

public import LambertianBilliards.Basic
public import LambertianBilliards.FirstHit
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! Independent graph walls, visible chords, and the incidence factors on a convex tail. -/

@[expose] public section

open Set Filter Real
open scoped Topology

namespace LambertianBilliards

def graphChannel (A : ℝ) (l u : ℝ → ℝ) : Set Plane :=
  {z | A < z.1 ∧ l z.1 < z.2 ∧ z.2 < u z.1}

noncomputable def halfWidth (l u : ℝ → ℝ) (x : ℝ) : ℝ := (u x - l x) / 2

theorem graphChannel_symmetric (A : ℝ) (g : ℝ → ℝ) :
    graphChannel A (-g) g = {z : Plane | A < z.1 ∧ |z.2| < g z.1} := by
  ext z
  simp [graphChannel, abs_lt]

@[simp] theorem halfWidth_symmetric (g : ℝ → ℝ) : halfWidth (-g) g = g := by
  funext x
  simp only [halfWidth, Pi.neg_apply]
  ring

theorem isOpen_graphChannel {A : ℝ} {l u : ℝ → ℝ}
    (hl : ∀ x > A, ContinuousAt l x) (hu : ∀ x > A, ContinuousAt u x) :
    IsOpen (graphChannel A l u) := by
  apply isOpen_iff_mem_nhds.2
  intro z hz
  exact (continuousAt_const.eventually_lt continuousAt_fst hz.1).and
    ((((hl _ hz.1).comp continuousAt_fst).eventually_lt continuousAt_snd hz.2.1).and
    (continuousAt_snd.eventually_lt ((hu _ hz.1).comp continuousAt_fst) hz.2.2))

/-- Convexity is used only between the two endpoints of this chord. -/
theorem graphChannel_opposite_chord {A s t r : ℝ} {l u : ℝ → ℝ} {I : Set ℝ}
    (hl : ConvexOn ℝ I l) (hu : ConcaveOn ℝ I u)
    (hs : s ∈ I) (ht : t ∈ I) (hAs : A < s) (hAt : A < t)
    (hgs : l s < u s) (hgt : l t < u t) (hr : r ∈ Ioo 0 1) :
    ((1 - r) * s + r * t, (1 - r) * u s + r * l t) ∈ graphChannel A l u := by
  have hp := sub_pos.mpr hr.2
  have low := hl.2 hs ht hp.le hr.1.le (by ring : 1 - r + r = 1)
  have high := hu.2 hs ht hp.le hr.1.le (by ring : 1 - r + r = 1)
  simp only [smul_eq_mul] at low high
  refine ⟨?_, low.trans_lt ?_, lt_of_lt_of_le ?_ high⟩
  · nlinarith [mul_pos hp (sub_pos.mpr hAs), mul_pos hr.1 (sub_pos.mpr hAt)]
  · linarith [mul_lt_mul_of_pos_left hgs hp]
  · linarith [mul_lt_mul_of_pos_left hgt hr.1]

/-- The tangent line to the concave wall at x is above the graph. -/
theorem le_wall_tangent {g : ℝ → ℝ} {I : Set ℝ} (hc : ConcaveOn ℝ I g)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hd : DifferentiableAt ℝ g x) :
    g y ≤ g x + (y - x) * deriv g x := by
  rcases lt_trichotomy x y with hl | rfl | hl
  · have hs := hc.slope_le_deriv hx hy hl hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hl)] at hs
    linarith
  · simp
  · have hs := hc.deriv_le_slope hy hx hl hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hl)] at hs
    linarith

/-- Numerators of the two inward cosines in horizontal coordinates. -/
theorem graphChannel_tangent_gaps {l u : ℝ → ℝ} {I : Set ℝ} {s t : ℝ}
    (hl : ConvexOn ℝ I l) (hu : ConcaveOn ℝ I u) (hs : s ∈ I) (ht : t ∈ I)
    (hu' : DifferentiableAt ℝ u s) (hl' : DifferentiableAt ℝ l t) :
    2 * halfWidth l u t ≤ u s - l t + (t - s) * deriv u s ∧
    2 * halfWidth l u s ≤ u s - l t + (t - s) * deriv l t := by
  have h₁ := le_wall_tangent hu hs ht hu'
  have h₂ := le_wall_tangent hl.neg ht hs hl'.neg
  simp only [Pi.neg_apply, deriv.neg] at h₂
  unfold halfWidth
  constructor <;> linarith

/-- The candidate chord density with respect to the two horizontal coordinates.
Its interpretation as the finite-flight measure requires visibility and the area formula. -/
noncomputable def oppositeChordDensity (l u : ℝ → ℝ) (s t : ℝ) : ℝ :=
  let H := u s - l t
  let d := t - s
  (H + d * deriv u s) * (H + d * deriv l t) / (2 * (√(d ^ 2 + H ^ 2)) ^ 3)

end LambertianBilliards

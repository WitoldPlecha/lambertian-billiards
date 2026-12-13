module

public import LambertianBilliards.GraphPatches
public import LambertianBilliards.ConvexGraphTail

/-! Visibility and the actual finite first-hit density between regular graph patches. -/

@[expose] public section

open Set Filter Real MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace LambertianBilliards

theorem clearChord_convex_graphs {A s t : ℝ} {l u : ℝ → ℝ} {I : Set ℝ}
    (hl : ConvexOn ℝ I l) (hu : ConcaveOn ℝ I u) (hs : s ∈ I) (ht : t ∈ I)
    (hAs : A < s) (hAt : A < t) (hgs : l s < u s) (hgt : l t < u t) :
    clearChord (graphChannel A l u) (s, u s) (t, l t) := by
  refine ⟨fun he ↦ ?_, ?_⟩
  · have he' := congrArg Prod.fst he
    change t = s at he'
    subst t
    exact hgs.ne (congrArg Prod.snd he)
  · intro r hr
    convert graphChannel_opposite_chord hl hu hs ht hAs hAt hgs hgt hr using 1
    ext <;> dsimp [ray] <;> ring

/-- Over a convex interval of abscissae, a vertical gap larger than M times the
horizontal displacement makes an opposite-wall chord visible, even for nonconvex walls. -/
theorem clearChord_lipschitz_graphs {A s t : ℝ} {l u : ℝ → ℝ} {I : Set ℝ} {M : ℝ≥0}
    (hI : Convex ℝ I) (hl : LipschitzOnWith M l I) (hu : LipschitzOnWith M u I)
    (hs : s ∈ I) (ht : t ∈ I) (hAs : A < s) (hAt : A < t)
    (hgap : (M : ℝ) * |t - s| < u s - l t) :
    clearChord (graphChannel A l u) (s, u s) (t, l t) := by
  have hp : l t < u s := by linarith [mul_nonneg M.coe_nonneg (abs_nonneg (t - s))]
  refine ⟨fun e ↦ hp.ne (congrArg Prod.snd e), ?_⟩
  intro r hr
  have hr' : 0 < 1 - r := sub_pos.2 hr.2
  let q := s + r * (t - s)
  have he : q = (1 - r) * s + r * t := by dsimp [q]; ring
  have hq : q ∈ I := by
    rw [he]; exact hI hs ht hr'.le hr.1.le (by ring)
  have hh := hu.dist_le_mul s hs q hq
  have hh' := hl.dist_le_mul q hq t ht
  rw [Real.dist_eq, Real.dist_eq, abs_sub_comm s q, show q - s = r * (t - s) by dsimp [q]; ring,
    abs_mul, abs_of_pos hr.1] at hh
  rw [Real.dist_eq, Real.dist_eq, abs_sub_comm q t,
    show t - q = (1 - r) * (t - s) by dsimp [q]; ring,
    abs_mul, abs_of_pos hr'] at hh'
  change A < q ∧ l q < u s + r * (l t - u s) ∧ u s + r * (l t - u s) < u q
  refine ⟨?_, ?_, ?_⟩
  · rw [he]
    nlinarith [mul_pos hr' (sub_pos.2 hAs), mul_pos hr.1 (sub_pos.2 hAt)]
  · nlinarith [(le_abs_self (l q - l t)).trans hh', mul_lt_mul_of_pos_left hgap hr']
  · nlinarith [(le_abs_self (u s - u q)).trans hh, mul_lt_mul_of_pos_left hgap hr.1]

theorem opposite_patchInteraction {A s t : ℝ} {l u : ℝ → ℝ} (hl : Measurable l)
    (hu : Measurable u) (hvis : clearChord (graphChannel A l u) (s, u s) (t, l t))
    (h₁ : 0 ≤ u s - l t + (t - s) * deriv u s) (h₂ : 0 ≤ u s - l t + (t - s) * deriv l t) :
    patchInteraction (upperGraphPatch A l u hu) (lowerGraphPatch A l u hl) s t =
      ENNReal.ofReal (oppositeChordDensity l u s t) := by
  classical
  unfold patchInteraction
  change (if clearChord (graphChannel A l u) (s, u s) (t, l t) then _ else _) = _
  rw [ite_eq_left hvis]
  congr 1
  change chordWeight (1, deriv u s) (1, deriv l t) ((t, l t) - (s, u s)) = _
  unfold chordWeight crossProd vecLen oppositeChordDensity
  simp only [Prod.fst_sub, Prod.snd_sub, one_mul]
  rw [show l t - u s - (deriv u s) * (t - s) = -(u s - l t + (t - s) * deriv u s) by ring,
    show l t - u s - (deriv l t) * (t - s) = -(u s - l t + (t - s) * deriv l t) by ring,
    neg_mul_neg, abs_of_nonneg (mul_nonneg h₁ h₂), sub_sq_comm (l t) (u s)]

end LambertianBilliards

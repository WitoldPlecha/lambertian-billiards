module

public import LambertianBilliards.GraphGeometry

/-! Quantitative opposite-wall estimates on a convex tail of an asymmetric channel. -/

@[expose] public section

open Set Real MeasureTheory
open scoped ENNReal NNReal

namespace LambertianBilliards

theorem concaveOn_halfWidth {I : Set ℝ} {l u : ℝ → ℝ} (hl : ConvexOn ℝ I l)
    (hu : ConcaveOn ℝ I u) : ConcaveOn ℝ I (halfWidth l u) := by
  convert (ConcaveOn.smul (by norm_num : (0 : ℝ) ≤ 1 / 2) (hu.sub hl)) using 1
  funext x
  simp [halfWidth, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- A positive concave width on an unbounded right half-line cannot decrease. -/
theorem monotoneOn_of_concave_positive_tail {a : ℝ} {g : ℝ → ℝ}
    (hc : ConcaveOn ℝ (Ici a) g) (hp : ∀ t ∈ Ici a, 0 < g t) : MonotoneOn g (Ici a) := by
  intro x hx y hy hxy
  by_contra! h
  have hlt : x < y := lt_of_le_of_ne hxy (fun e ↦ h.ne (congrArg g e.symm))
  let k := (g x - g y) / (y - x)
  have hk : 0 < k := div_pos (sub_pos.2 h) (sub_pos.2 hlt)
  let z := y + (g y + 1) / k
  have hyz : y < z := lt_add_of_pos_right _ (div_pos (by linarith [hp y hy]) hk)
  have hz : z ∈ Ici a := hy.trans hyz.le
  have hh := (div_le_iff₀ (sub_pos.2 hyz)).1 (hc.slope_anti_adjacent hx hz hlt hyz)
  have he : (g y - g x) / (y - x) * (z - y) = -(g y + 1) := by
    have hneg : (g y - g x) / (y - x) = -k := by dsimp [k]; ring
    rw [hneg]; dsimp [z]; field_simp; ring
  rw [he] at hh
  linarith [hp z hz]

theorem concave_tail_block_width {a L t : ℝ} {g : ℝ → ℝ}
    (hc : ConcaveOn ℝ (Ici a) g) (hp : ∀ x ∈ Ici a, 0 < g x) (ha : 0 < a)
    (hL : 2 * a ≤ L) (ht : t ∈ Icc L (4 * L)) : g L ≤ g t ∧ g t ≤ 7 * g L := by
  have hla : a < L := by linarith
  have hm := monotoneOn_of_concave_positive_tail hc hp
  refine ⟨hm hla.le (hla.le.trans ht.1) ht.1, ?_⟩
  have hlt : L < 4 * L := by linarith
  have hh := hc.slope_anti_adjacent (x := a) (show a ∈ Ici a from le_rfl)
    (show 4 * L ∈ Ici a by change a ≤ 4 * L; linarith) hla hlt
  have h₁ : (g L - g a) / (L - a) ≤ (2 * g L) / L := by
    apply (div_le_div_iff₀ (sub_pos.2 hla) (ha.trans hla)).2
    nlinarith [mul_nonneg (hp L hla.le).le (sub_nonneg.2 hL), mul_pos (hp a le_rfl) (ha.trans hla)]
  have h₂ := (div_le_div_iff₀ (sub_pos.2 hlt) (ha.trans hla)).1 (hh.trans h₁)
  have h₃ : g (4 * L) ≤ 7 * g L := by
    apply (mul_le_mul_iff_left₀ (ha.trans hla)).1
    nlinarith
  exact (hm (hla.le.trans ht.1) (hla.le.trans hlt.le) ht.2).trans h₃

/-- Density on a block where the half-width is between W and 7W. Only upper-wall
Lipschitz control is used to bound the chord length. Differentiability is needed
at the two endpoints only. -/
theorem oppositeChordDensity_lower {l u : ℝ → ℝ} {I : Set ℝ} {s t W : ℝ} {M : ℝ≥0}
    (hl : ConvexOn ℝ I l) (hu : ConcaveOn ℝ I u) (hLip : LipschitzOnWith M u I)
    (hs : s ∈ I) (ht : t ∈ I) (hu' : DifferentiableAt ℝ u s) (hl' : DifferentiableAt ℝ l t)
    (hW : 0 < W) (hgs : W ≤ halfWidth l u s) (hgt : W ≤ halfWidth l u t)
    (hgt' : halfWidth l u t ≤ 7 * W) :
    W ^ 2 / (((M : ℝ) + 14) ^ 3 * (W + |s - t|) ^ 3) ≤ oppositeChordDensity l u s t := by
  let H := u s - l t
  let d := t - s
  let r := √(d ^ 2 + H ^ 2)
  have hM := M.coe_nonneg
  have ⟨h₁, h₂⟩ := graphChannel_tangent_gaps hl hu hs ht hu' hl'
  change 2 * halfWidth l u t ≤ H + d * deriv u s at h₁
  change 2 * halfWidth l u s ≤ H + d * deriv l t at h₂
  have h₁' : 2 * W ≤ H + d * deriv u s := by linarith
  have h₂' : 2 * W ≤ H + d * deriv l t := by linarith
  have hn := mul_le_mul h₁' h₂' (by positivity : 0 ≤ 2 * W) (by linarith : 0 ≤ H + d * deriv u s)
  have hdu := hLip.dist_le_mul s hs t ht
  rw [Real.dist_eq, Real.dist_eq, abs_sub_comm s t] at hdu
  have hH : |H| ≤ 14 * W + M * |d| := by
    have e : H = (u s - u t) + 2 * halfWidth l u t := by dsimp [H, halfWidth]; ring
    rw [e]
    refine (abs_add_le ..).trans ?_
    rw [abs_of_nonneg (by linarith : 0 ≤ 2 * halfWidth l u t)]
    dsimp [d]; linarith
  have hr : 0 < r := by
    apply Real.sqrt_pos.2
    rcases eq_or_ne t s with rfl | h
    · have hH' : 0 < H := by dsimp [H, halfWidth] at *; linarith
      positivity
    · have hd : d ≠ 0 := sub_ne_zero.2 h
      positivity
  have hr' : r ≤ (M + 14) * (W + |d|) := by
    have hlen : r ≤ |d|+|H| := by
      apply (sqrt_le_iff).2
      refine ⟨by positivity, ?_⟩
      nlinarith [sq_abs d, sq_abs H, mul_nonneg (abs_nonneg d) (abs_nonneg H)]
    apply hlen.trans
    nlinarith [mul_nonneg hM hW.le, abs_nonneg d]
  rw [abs_sub_comm s t]
  change W ^ 2 / (((M : ℝ) + 14) ^ 3 * (W + |d|) ^ 3) ≤
    (H + d * deriv u s) * (H + d * deriv l t) / (2 * r ^ 3)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  calc
    _ ≤ W ^ 2 * (2 * (((M : ℝ) + 14) * (W + |d|)) ^ 3) := by gcongr
    _ = (2 * W ^ 2) * (((M : ℝ) + 14) ^ 3 * (W + |d|) ^ 3) := by ring
    _ ≤ (2 * W) * (2 * W) * (((M : ℝ) + 14) ^ 3 * (W + |d|) ^ 3) :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg W]) (by positivity)
    _ ≤ _ := by gcongr

end LambertianBilliards

module

public import LambertianBilliards.GraphChordFlux
public import LambertianBilliards.TailCells

/-! The short opposite-wall flights used for the general (nonconvex) escape bound. -/

@[expose] public section

open Set Filter Real MeasureTheory
open scoped NNReal ENNReal Topology

namespace LambertianBilliards

theorem halfWidth_lipschitzOn {I : Set ℝ} {l u : ℝ → ℝ} {M : ℝ≥0}
    (hl : LipschitzOnWith M l I) (hu : LipschitzOnWith M u I)
      : LipschitzOnWith M (halfWidth l u) I := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have h₁ := hl.dist_le_mul x hx y hy
  have h₂ := hu.dist_le_mul x hx y hy
  simp only [Real.dist_eq] at h₁ h₂ ⊢
  unfold halfWidth
  apply abs_le.2
  have h₃ := abs_le.1 h₁
  have h₄ := abs_le.1 h₂
  constructor <;> linarith

/-- The length of two consecutive width-adapted cells is at most three first-cell steps. -/
theorem two_tailSection_span {a δ : ℝ} {g : ℝ → ℝ} {M : ℝ≥0} (hd : 0 < δ)
    (hg : ∀ x ≥ a, 0 < g x) (hl : LipschitzOnWith M g (Ici a))
    (hsmall : (M : ℝ) * δ ≤ 1) (n : ℕ) :
    tailSection a δ g (n + 2) - tailSection a δ g n ≤ 3 * δ * g (tailSection a δ g n) := by
  let x := tailSection a δ g
  have hm := tailSection_strictMono hd hg
  have h := tailSection_width hd hg hl n (right_mem_Icc.2 (hm.monotone (Nat.le_succ n)))
  have hw := hg (x n) (tailSection_ge hd hg n)
  have hs : g (x (n + 1)) ≤ 2 * g (x n) := by
    nlinarith [(le_abs_self _).trans h, mul_le_mul_of_nonneg_right hsmall hw.le]
  change x n + δ * g (x n) + δ * g (x (n + 1)) - x n ≤ 3 * δ * g (x n)
  linarith [mul_le_mul_of_nonneg_left hs hd.le]

/-- The local kernel estimate on a pair of adjacent cells. The differentiability
set is needed to identify the resulting expression with the first-hit density. -/
theorem adjacent_cell_chords {A a δ : ℝ} {l u : ℝ → ℝ} {M : ℝ≥0}
    (hAa : A < a) (hl : LipschitzOnWith M l (Ici a)) (hu : LipschitzOnWith M u (Ici a))
    (hp : ∀ x ≥ a, l x < u x) (hd : 0 < δ) (hd' : δ ≤ 1 / 16) (hM : (M : ℝ) * δ ≤ 1 / 16)
    (n : ℕ) {s t : ℝ}
    (hs : s ∈ Ioo (tailSection a δ (halfWidth l u) n) (tailSection a δ (halfWidth l u) (n + 2)))
    (ht : t ∈ Ioo (tailSection a δ (halfWidth l u) n) (tailSection a δ (halfWidth l u) (n + 2))) :
    let W := halfWidth l u (tailSection a δ (halfWidth l u) n)
    clearChord (graphChannel A l u) (s, u s) (t, l t) ∧
      (1 / (128 * W) ≤ oppositeChordDensity l u s t) := by
  let g := halfWidth l u
  let x := tailSection a δ g n
  let W := g x
  let H := u s - l t
  let d := t - s
  have hg (y : ℝ) (hy : a ≤ y) : 0 < g y := half_pos (sub_pos.2 (hp y hy))
  have hx : a ≤ x := tailSection_ge hd hg n
  have hW : 0 < W := hg _ hx
  have hspan := two_tailSection_span hd hg (halfWidth_lipschitzOn hl hu) (by linarith) n
  change tailSection a δ g (n + 2) - x ≤ 3 * δ * W at hspan
  change x < s ∧ s < tailSection a δ g (n + 2) at hs
  change x < t ∧ t < tailSection a δ g (n + 2) at ht
  have hsa : a < s := hx.trans_lt hs.1
  have hta : a < t := hx.trans_lt ht.1
  have hdm : |d| ≤ 3 * δ * W := abs_le.2 (by dsimp [d]; constructor <;> linarith)
  have hdis : |d| ≤ W := by nlinarith [mul_le_mul_of_nonneg_right hd' hW.le]
  have hMd : (M : ℝ) * |d| ≤ 3 / 16 * W := by
    nlinarith [mul_le_mul_of_nonneg_left hdm M.coe_nonneg, mul_le_mul_of_nonneg_right hM hW.le]
  have huls := hu.dist_le_mul s hsa.le x hx
  have hllt := hl.dist_le_mul t hta.le x hx
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hs.1.le)] at huls
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.1.le)] at hllt
  have hMM : (M : ℝ) * (3 * δ * W) ≤ 3 / 16 * W :=
    by nlinarith [mul_le_mul_of_nonneg_right hM hW.le]
  have h₁ := huls.trans
    ((mul_le_mul_of_nonneg_left (show s - x ≤ 3 * δ * W by linarith) M.coe_nonneg).trans hMM)
  have h₂ := hllt.trans
    ((mul_le_mul_of_nonneg_left (show t - x ≤ 3 * δ * W by linarith) M.coe_nonneg).trans hMM)
  have hgt : u x - l x = 2 * W := by dsimp [W, g, halfWidth]; ring
  have hlo : W ≤ H - (M : ℝ) * |d| := by
    dsimp [H]; linarith [(abs_le.1 h₁).1, (abs_le.1 h₂).2]
  have hhi : H ≤ 3 * W := by dsimp [H]; linarith [(abs_le.1 h₁).2, (abs_le.1 h₂).1]
  have hH : 0 < H := by linarith [mul_nonneg M.coe_nonneg (abs_nonneg d)]
  have hu' : |deriv u s| ≤ M := by
    simpa only [Real.norm_eq_abs] using (norm_deriv_le_of_lipschitzOn (Ici_mem_nhds hsa) hu)
  have hl' : |deriv l t| ≤ M := by
    simpa only [Real.norm_eq_abs] using (norm_deriv_le_of_lipschitzOn (Ici_mem_nhds hta) hl)
  have hgap {m : ℝ} (hm : |m| ≤ M) : W ≤ H + d * m := by
    have h := mul_le_mul_of_nonneg_left hm (abs_nonneg d)
    rw [← abs_mul] at h
    linarith [(abs_le.1 h).1, mul_comm (M : ℝ) |d|]
  have hn₁ := hgap hu'
  have hn₂ := hgap hl'
  have hnum := mul_le_mul hn₁ hn₂ hW.le (hW.le.trans hn₁)
  have hlen : √(d ^ 2 + H ^ 2) ≤ 4 * W := by
    apply (sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    have hd2 := pow_le_pow_left₀ (abs_nonneg d) hdis 2
    rw [sq_abs] at hd2
    nlinarith [pow_le_pow_left₀ hH.le hhi 2, sq_nonneg W]
  refine ⟨clearChord_lipschitz_graphs (convex_Ici a) hl hu hsa.le hta.le
    (hAa.trans hsa) (hAa.trans hta) (by change (M : ℝ) * |d| < H; linarith), ?_⟩
  have hr : 0 < √(d ^ 2 + H ^ 2) := sqrt_pos.2
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hH _))
  change 1 / (128 * W) ≤ (H + d * deriv u s) * (H + d * deriv l t) / (2*√(d ^ 2 + H ^ 2) ^ 3)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith only [pow_le_pow_left₀ hr.le hlen 3, mul_le_mul_of_nonneg_right hnum hW.le]

end LambertianBilliards

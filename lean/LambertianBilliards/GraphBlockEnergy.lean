module

public import LambertianBilliards.GraphChordFlux
public import LambertianBilliards.Lower
public import Mathlib.Analysis.Calculus.Rademacher

/-! The logarithmic block estimate for two independent locally nonsmooth convex-tail walls. -/

@[expose] public section

open Set Real Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace LambertianBilliards

/-- Average both orientations in the horizontal variables. For independent walls their
two densities can differ even though the underlying boundary flight measure is reversible. -/
noncomputable def graphPairEnergy (l u upper lower : ℝ → ℝ) (x y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((oppositeChordDensity l u x y * (upper x - lower y) ^ 2 +
    oppositeChordDensity l u y x * (lower x - upper y) ^ 2) / 2)

private theorem ae_graph_deriv {a L : ℝ} {f : ℝ → ℝ} {M : ℝ≥0}
    (hf : LipschitzOnWith M f (Ici a)) (hL : a < L) :
    ∀ᵐ x ∂volume.restrict (Icc L (4 * L)), DifferentiableAt ℝ f x := by
  have he := hf.ae_differentiableWithinAt (μ := volume) measurableSet_Ici
  apply (ae_restrict_iff' measurableSet_Icc).2
  filter_upwards [(ae_restrict_iff' measurableSet_Ici).1 he] with x hx
  intro h
  exact (hx (hL.le.trans h.1)).differentiableAt (Ici_mem_nhds (hL.trans_le h.1))

theorem graph_opposite_controls_block {l u : ℝ → ℝ} {a L : ℝ} {M : ℝ≥0}
    (hl : ConvexOn ℝ (Ici a) l) (hu : ConcaveOn ℝ (Ici a) u)
    (hLipL : LipschitzOnWith M l (Ici a)) (hLipU : LipschitzOnWith M u (Ici a))
    (hp : ∀ x ∈ Ici a, l x < u x) (ha : 0 < a) (hL : 2 * a ≤ L) (upper lower : ℝ → ℝ) :
    let W := halfWidth l u L
    ENNReal.ofReal (W ^ 2 / ((M : ℝ) + 14) ^ 3) * blockEnergy (Icc L (4 * L)) W
      (fun x ↦ (upper x + lower x) / 2) ≤
        pairIntegral (Icc L (4 * L)) (graphPairEnergy l u upper lower) := by
  let g := halfWidth l u
  let W := g L
  have hla : a < L := by linarith
  have hg (x : ℝ) (hx : x ∈ Ici a) : 0 < g x := half_pos (sub_pos.2 (hp x hx))
  have hW : 0 < W := hg _ hla.le
  have hwidth {t : ℝ} (ht : t ∈ Icc L (4 * L)) :=
    concave_tail_block_width (concaveOn_halfWidth hl hu) hg ha hL ht
  have hd (x y : ℝ) (hx : x ∈ Icc L (4 * L)) (hy : y ∈ Icc L (4 * L))
      (hx' : DifferentiableAt ℝ u x) (hy' : DifferentiableAt ℝ l y) :=
    oppositeChordDensity_lower hl hu hLipU (hla.le.trans hx.1) (hla.le.trans hy.1)
      hx' hy' hW (hwidth hx).1 (hwidth hy).1 (hwidth hy).2
  dsimp only
  unfold blockEnergy
  rw [← pairIntegral_const_mul _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc, ae_graph_deriv hLipL hla,
    ae_graph_deriv hLipU hla] with x hx hxL hxU
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc, ae_graph_deriv hLipL hla,
    ae_graph_deriv hLipU hla] with y hy hyL hyU
  let c := W ^ 2 / (((M : ℝ) + 14) ^ 3 * (W + |x - y|) ^ 3)
  have h₁ : c ≤ oppositeChordDensity l u x y := hd x y hx hy hxU hyL
  have h₂ : c ≤ oppositeChordDensity l u y x := by
    simpa only [c, abs_sub_comm y x] using hd y x hy hx hyU hxL
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hj : ((upper x + lower x) / 2 - (upper y + lower y) / 2) ^ 2 ≤
    ((upper x - lower y) ^ 2 + (lower x - upper y) ^ 2) / 2 := by
    nlinarith [sq_nonneg ((upper x - lower y) - (lower x - upper y))]
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change W ^ 2 / ((M : ℝ) + 14) ^ 3 * (_/(W + |x - y|) ^ 3) ≤ _
  calc
    _ = c * ((upper x + lower x) / 2 - (upper y + lower y) / 2) ^ 2 := by
      simp only [c, div_eq_mul_inv, mul_inv_rev]; ring
    _ ≤ c * (((upper x - lower y) ^ 2 + (lower x - upper y) ^ 2) / 2) :=
      mul_le_mul_of_nonneg_left hj hc
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (upper x - lower y)),
      mul_le_mul_of_nonneg_right h₂ (sq_nonneg (lower x - upper y))]

theorem graph_adjacent_means_energy {l u : ℝ → ℝ} {a L : ℝ} {M : ℝ≥0}
    (hl : ConvexOn ℝ (Ici a) l) (hu : ConcaveOn ℝ (Ici a) u)
    (hLipL : LipschitzOnWith M l (Ici a)) (hLipU : LipschitzOnWith M u (Ici a))
    (hp : ∀ x ∈ Ici a, l x < u x) (ha : 0 < a) (hL' : 2 * a ≤ L)
    (hsmall : halfWidth l u L ≤ L) (upper lower : ℝ → ℝ)
    (hm : Measurable (fun x ↦ (upper x + lower x) / 2))
    (h₂ : MemLp (fun x ↦ (upper x + lower x) / 2) 2 (volume.restrict (Icc L (4 * L)))) :
    let g := halfWidth l u
    let f := fun x ↦ (upper x + lower x) / 2
    ENNReal.ofReal ((weight g L / L) / (108 * ((M : ℝ) + 14) ^ 3 * log 2) *
      (cellMean f L (2 * L) - cellMean f (2 * L) (4 * L)) ^ 2) ≤
      pairIntegral (Icc L (4 * L)) (graphPairEnergy l u upper lower) := by
  let g := halfWidth l u
  let f := fun x ↦ (upper x + lower x) / 2
  let Δ := cellMean f L (2 * L) - cellMean f (2 * L) (4 * L)
  have hL : 0 < L := by linarith
  have hW : 0 < g L := half_pos (sub_pos.2 (hp L (show a ≤ L by linarith)))
  have he : L + 3 * L = 4 * L := by ring
  have hv := block_variance L hW (show g L ≤ 3 * L by change g L ≤ L at hsmall; linarith)
    hm (by simpa only [he] using h₂)
  rw [he] at hv
  apply le_trans _ ((mul_le_mul_right hv (ENNReal.ofReal ((g L) ^ 2 / ((M : ℝ) + 14) ^ 3))).trans
    (graph_opposite_controls_block hl hu hLipL hLipU hp ha hL' upper lower))
  have hlog : logFactor g L ≤ log (3 * L / g L) := by
    rw [logFactor, mul_div_assoc, log_mul (by norm_num) (div_pos hL hW).ne']
    have h3 : 1 ≤ log 3 := (Real.le_log_iff_exp_le (by norm_num)).2 Real.exp_one_lt_three.le
    linarith
  have hpos := one_le_logFactor hW hsmall
  have hlog' : 0 ≤ log (3 * L / g L) := by linarith
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hvar := adjacent_means hL h₂ (cellMean f L (4 * L))
  change ENNReal.ofReal (_*Δ ^ 2) ≤ ENNReal.ofReal _ * (ENNReal.ofReal _ * ENNReal.ofReal _)
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ log (3 * L / g L) / (8 * log 2 * (3 * L) ^ 2)),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (g L) ^ 2 / ((M : ℝ) + 14) ^ 3)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = (g L) ^ 2 / ((M : ℝ) + 14) ^ 3 * (logFactor g L / (8 * log 2 * (3 * L) ^ 2) *
      ((2 * L / 3) * Δ ^ 2)) := by
      unfold weight; field_simp; ring
    _ ≤ _ := by
      gcongr
      exact hvar


/-- Uniform positive energy of the asymmetric opposite-wall pairs when the sharp width
integral converges on a sublinear convex tail. The bound holds for every test with
prescribed first and last block averages. -/
theorem convex_graph_positive_tail_energy {l u : ℝ → ℝ} {a : ℝ} {M : ℝ≥0}
    (hl : ConvexOn ℝ (Ici a) l) (hu : ConcaveOn ℝ (Ici a) u)
    (hLipL : LipschitzOnWith M l (Ici a)) (hLipU : LipschitzOnWith M u (Ici a))
    (hml : Measurable l) (hmu : Measurable u) (hp : ∀ x ∈ Ici a, l x < u x) (ha : 0 < a)
    (N : ℕ) (hstart : 2 * a ≤ (2 : ℝ) ^ N) (hnarrow : ∀ x ≥ (2 : ℝ) ^ N, halfWidth l u x ≤ x)
    (ht : FiniteWidthTest (halfWidth l u)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (upper lower : ℝ → ℝ), Measurable upper → Measurable lower →
      let f := fun x ↦ (upper x + lower x) / 2
      (∀ k, MemLp f 2 (volume.restrict (dyadicBlock N k))) →
      dyadicMean f N 0 = 1 → ∀ n, dyadicMean f N n = 0 →
      ENNReal.ofReal δ ≤ 3 * pairIntegral (Ici ((2 : ℝ) ^ N))
        (graphPairEnergy l u upper lower) := by
  let g := halfWidth l u
  let L := fun k : ℕ ↦ (2 : ℝ) ^ (N + k)
  let C := fun k ↦ widthWeight g (L k) / L k
  let K := 108 * ((M : ℝ) + 14) ^ 3 * log 2
  have hK : 0 < K := by dsimp [K]; positivity
  have hL (k : ℕ) : 0 < L k := pow_pos (by norm_num) _
  have hN (k : ℕ) : (2 : ℝ) ^ N ≤ L k := pow_le_pow_right₀ (by norm_num) (Nat.le_add_right ..)
  have hg (x : ℝ) (hx : x ∈ Ici a) : 0 < g x := half_pos (sub_pos.2 (hp x hx))
  have hW (k : ℕ) := hg _ (show a ≤ L k by linarith [hN k])
  have hC (k : ℕ) : 0 < C k := by
    dsimp [C, widthWeight]; have hh := hW k; positivity
  have hm := monotoneOn_of_concave_positive_tail (concaveOn_halfWidth hl hu) hg
  have hseries := (finiteWidthTest_iff_summable_dyadic ha hg hm).1 ht
  have hs : Summable (fun k ↦ (C k)⁻¹) := by
    simpa [C, L, Nat.add_comm N, inv_div] using (summable_nat_add_iff N).2 hseries
  obtain ⟨δ, hδ, hfloor⟩ := dyadic_floor_of_steps (N := N) hC hs hK
  refine ⟨δ, hδ, ?_⟩
  intro upper lower hup hlo f hmem hone n hzero
  have hF : Measurable (Function.uncurry (graphPairEnergy l u upper lower)) := by
    unfold Function.uncurry graphPairEnergy oppositeChordDensity; fun_prop
  apply hfloor (dyadicMean f N) _ hF _ hone n hzero
  intro k
  have hk := graph_adjacent_means_energy hl hu hLipL hLipU hp ha (hstart.trans (hN k))
    (hnarrow _ (hN k)) upper lower ((hup.add hlo).div_const 2) (hmem k)
  have hd : L (k + 1) = 2 * L k := by simp [L, ← Nat.add_assoc, pow_succ, mul_comm]
  change ENNReal.ofReal ((widthWeight g (L k) / L k) *
    (cellMean f (L (k + 1)) (2 * L (k + 1)) - cellMean f (L k) (2 * L k)) ^ 2 / K) ≤ _
  rw [widthWeight_eq_weight (hW k) (hnarrow _ (hN k)), hd, show 2 * (2 * L k) = 4 * L k by ring,
    sub_sq_comm, mul_div_right_comm]
  exact hk


end LambertianBilliards

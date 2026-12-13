module

public import LambertianBilliards.LocalGraphDensity
public import LambertianBilliards.GraphBlockEnergy

/-! Adjacent-cell costs and a test-independent energy floor for a nonconvex tail. -/

@[expose] public section

open Set Real Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace LambertianBilliards

private theorem cell_mean_cost {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} (c : ℝ)
    (hf : MemLp f 2 (volume.restrict (Icc a b))) :
    ENNReal.ofReal ((b - a) * (c - cellMean f a b) ^ 2) ≤
      ∫⁻ x in Ioo a b, ENNReal.ofReal ((c - f x) ^ 2) := by
  have hi := ((memLp_const c (μ := volume.restrict (Icc a b)) (p := 2)).sub hf).integrable_sq
  change Integrable (fun x ↦ (c - f x) ^ 2) (volume.restrict (Icc a b)) at hi
  have hh := ENNReal.ofReal_le_ofReal (mean_lower hab c hf)
  rw [intervalIntegral.integral_of_le hab.le, Measure.restrict_congr_set Ioc_ae_eq_Icc] at hh
  rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc.trans Ioc_ae_eq_Icc),
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun x ↦ sq_nonneg (c - f x)))]
  simpa only [sub_sq_comm (f _) c] using hh

theorem rectangle_mean_cost {a b c d : ℝ} (hab : a < b) (hcd : c < d) {f h : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Icc a b))) (hh : MemLp h 2 (volume.restrict (Icc c d))) :
    ENNReal.ofReal ((b - a) * (d - c) * (cellMean f a b - cellMean h c d) ^ 2) ≤
      ∫⁻ x in Ioo a b, ∫⁻ y in Ioo c d, ENNReal.ofReal ((f x - h y) ^ 2) := by
  have h₁ := cell_mean_cost hab (cellMean h c d) hf
  have h₂ (x : ℝ) := cell_mean_cost hcd (f x) hh
  calc
    _ = ENNReal.ofReal (d - c) *
      ENNReal.ofReal ((b - a) * (cellMean h c d - cellMean f a b) ^ 2) := by
      rw [← ENNReal.ofReal_mul (sub_nonneg.2 hcd.le), sub_sq_comm]; congr 1; ring
    _ ≤ _ := (mul_le_mul_right h₁ (ENNReal.ofReal (d - c))).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro x
  dsimp only
  rw [← ENNReal.ofReal_mul (sub_nonneg.2 hcd.le), sub_sq_comm (cellMean h c d) (f x)]
  exact h₂ x

/-- Sum of the costs of the two opposite-side pairings between consecutive open cells.
Every such pair is visible under the hypotheses of the energy bound below. -/
noncomputable def adjacentCellEnergy (x : ℕ → ℝ) (l u upper lower : ℝ → ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ s in Ioo (x n) (x (n + 1)), ∫⁻ t in Ioo (x (n + 1)) (x (n + 2)),
    graphPairEnergy l u upper lower s t

theorem adjacent_cell_mean_floor {A a δ : ℝ} {l u : ℝ → ℝ} {M : ℝ≥0}
    (hAa : A < a) (hl : LipschitzOnWith M l (Ici a)) (hu : LipschitzOnWith M u (Ici a))
    (hp : ∀ x ≥ a, l x < u x) (hd : 0 < δ) (hd' : δ ≤ 1 / 16) (hM : (M : ℝ) * δ ≤ 1 / 16)
    (upper lower : ℝ → ℝ) (n : ℕ) :
    let g := halfWidth l u
    let x := tailSection a δ g
    let f := fun s ↦ (upper s + lower s) / 2
    let m := fun i ↦ cellMean f (x i) (x (i + 1))
    MemLp f 2 (volume.restrict (Icc (x n) (x (n + 1)))) →
    MemLp f 2 (volume.restrict (Icc (x (n + 1)) (x (n + 2)))) →
    ENNReal.ofReal ((δ ^ 2 / 256) * g (x n) * (m (n + 1) - m n) ^ 2) ≤
      adjacentCellEnergy x l u upper lower n := by
  intro g x f m h₁ h₂
  let W := g (x n)
  let W' := g (x (n + 1))
  have hgp (t : ℝ) (ht : a ≤ t) : 0 < g t := half_pos (sub_pos.2 (hp t ht))
  have hm := tailSection_strictMono hd hgp
  have hW : 0 < W := hgp _ (tailSection_ge hd hgp n)
  have hW' : 0 < W' := hgp _ (tailSection_ge hd hgp (n + 1))
  have hgap := tailSection_width hd hgp (halfWidth_lipschitzOn hl hu) n
    (right_mem_Icc.2 (hm.monotone (Nat.le_succ n)))
  change |W' - W| ≤ M * δ * W at hgap
  have hcmp : W / 2 ≤ W' := by
    nlinarith [(abs_le.1 hgap).1, mul_le_mul_of_nonneg_right hM hW.le]
  have hx1 : x (n + 1) - x n = δ * W := by change x n + δ * W - x n = _; ring
  have hx2 : x (n + 2) - x (n + 1) = δ * W' := by change x (n + 1) + δ * W' - x (n + 1) = _; ring
  have hrow := rectangle_mean_cost (hm (Nat.lt_succ_self n)) (hm (Nat.lt_succ_self (n + 1))) h₁ h₂
  let K := 1 / (128 * W)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  calc
    _ ≤ ENNReal.ofReal K * ENNReal.ofReal
      ((x (n + 1) - x n) * (x (n + 2) - x (n + 1)) * (m n - m (n + 1)) ^ 2) := by
      rw [← ENNReal.ofReal_mul hK, hx1, hx2, sub_sq_comm (m n) (m _)]
      apply ENNReal.ofReal_le_ofReal
      have he : K * (δ * W * (δ * W') * (m (n + 1) - m n) ^ 2) =
        δ ^ 2 / 128 * W' * (m (n + 1) - m n) ^ 2 := by
        unfold K; field_simp
      rw [he]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_left hcmp (sq_nonneg δ)]
    _ ≤ _ := (mul_le_mul_right hrow (ENNReal.ofReal K)).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' measurableSet_Ioo
  intro s hs
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' measurableSet_Ioo
  intro t ht
  have hs' : s ∈ Ioo (x n) (x (n + 2)) := ⟨hs.1, hs.2.trans (hm (Nat.lt_succ_self _))⟩
  have ht' : t ∈ Ioo (x n) (x (n + 2)) := ⟨(hm (Nat.lt_succ_self _)).trans ht.1, ht.2⟩
  have hst := (adjacent_cell_chords hAa hl hu hp hd hd' hM n hs' ht').2
  have hts := (adjacent_cell_chords hAa hl hu hp hd hd' hM n ht' hs').2
  rw [← ENNReal.ofReal_mul hK]
  apply ENNReal.ofReal_le_ofReal
  have hmean : (f s - f t) ^ 2 ≤ ((upper s - lower t) ^ 2 + (lower s - upper t) ^ 2) / 2 := by
    dsimp [f]; nlinarith [sq_nonneg ((upper s - lower t) - (lower s - upper t))]
  change K * (f s - f t) ^ 2 ≤ _
  calc
    _ ≤ K * (((upper s - lower t) ^ 2 + (lower s - upper t) ^ 2) / 2) :=
      mul_le_mul_of_nonneg_left hmean hK
    _ ≤ _ := by
      change _ ≤ (oppositeChordDensity l u s t * (upper s - lower t) ^ 2 +
        oppositeChordDensity l u t s * (lower s - upper t) ^ 2) / 2
      change K ≤ _ at hst hts
      nlinarith [mul_le_mul_of_nonneg_right hst (sq_nonneg (upper s - lower t)),
        mul_le_mul_of_nonneg_right hts (sq_nonneg (lower s - upper t))]

/-- Finite inverse-square integral forces a uniform positive energy cost across adjacent
cells. The left endpoint is chosen on the common Lipschitz tail, without any sublinearity
or convexity assumption. -/
theorem positive_energy_with_cell_spacing {A a₀ : ℝ} {l u : ℝ → ℝ} {M : ℝ≥0}
    (hl : LipschitzOnWith M l (Ici a₀)) (hu : LipschitzOnWith M u (Ici a₀))
    (hp : ∀ t ≥ a₀, l t < u t) (ht : FiniteWidthResistance (halfWidth l u)) :
    ∃ a δ η : ℝ, A < a ∧ a₀ ≤ a ∧ 0 < δ ∧ δ ≤ 1 / 16 ∧ (M : ℝ) * δ ≤ 1 / 16 ∧ 0 < η ∧
      let x := tailSection a δ (halfWidth l u)
      Tendsto x atTop atTop ∧ ∀ (upper lower : ℝ → ℝ),
        let f := fun s ↦ (upper s + lower s) / 2
        let m := fun n ↦ cellMean f (x n) (x (n + 1))
        (∀ n, MemLp f 2 (volume.restrict (Icc (x n) (x (n + 1))))) →
        m 0 = 1 → ∀ n, m n = 0 →
        ENNReal.ofReal η ≤ ∑' i, adjacentCellEnergy x l u upper lower i := by
  let g := halfWidth l u
  obtain ⟨b, hb⟩ := integrableAtFilter_atTop_iff.mp ht
  let a := max (A + 1) (max a₀ b)
  have ha : A < a := (lt_add_of_pos_right _ zero_lt_one).trans_le (le_max_left ..)
  have ha₀ : a₀ ≤ a := (le_max_left a₀ b).trans (le_max_right ..)
  have hab : b ≤ a := (le_max_right a₀ b).trans (le_max_right ..)
  have hlu := hl.mono (Ici_subset_Ici.2 ha₀)
  have huu := hu.mono (Ici_subset_Ici.2 ha₀)
  have hg (t : ℝ) (ht : a ≤ t) : 0 < g t := half_pos (sub_pos.2 (hp t (ha₀.trans ht)))
  let δ := 1 / (16 * (1 + (M : ℝ)))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hm := M.coe_nonneg
  have hd : δ ≤ 1 / 16 := by
    dsimp [δ]
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
    linarith
  have hM : (M : ℝ) * δ ≤ 1 / 16 := by
    dsimp [δ]; rw [mul_one_div]; apply (div_le_div_iff₀ (by positivity) (by norm_num)).2; linarith
  let x := tailSection a δ g
  let C := fun i ↦ g (x i)
  have hC (i : ℕ) : 0 < C i := hg _ (tailSection_ge hδ hg i)
  have hsum := summable_tailSection_resistances hδ hg (halfWidth_lipschitzOn hlu huu)
    (show (M : ℝ) * δ ≤ 1 by linarith) (hb.mono_set (Ici_subset_Ici.2 hab))
  let R := ∑' i, (C i)⁻¹
  have hR : 0 < R := (inv_pos.2 (hC 0)).trans_le (hsum.le_tsum 0 (fun k _ ↦ (inv_pos.2 (hC k)).le))
  let k := δ ^ 2 / 256
  have hk : 0 < k := by dsimp [k]; positivity
  refine ⟨a, δ, k * R⁻¹, ha, ha₀, hδ, hd, hM, mul_pos hk (inv_pos.2 hR), tailSection_tendsto hδ hg
    (halfWidth_lipschitzOn hlu huu).continuousOn, ?_⟩
  intro upper lower f m hmem hone n hzero
  have hchain := uniform_chain_bound hC hsum m n hone hzero
  have hfloor : R⁻¹ ≤ chainEnergy C m n :=
    (inv_le_iff_one_le_mul₀ hR).2 (by simpa only [R, mul_comm (chainEnergy C m n)] using hchain)
  calc
    _ ≤ ENNReal.ofReal (k * chainEnergy C m n) := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hfloor hk.le)
    _ = ∑ i ∈ Finset.range n, ENNReal.ofReal (k * C i * (m (i + 1) - m i) ^ 2) := by
      simp only [chainEnergy, Finset.mul_sum, mul_assoc]
      apply ENNReal.ofReal_sum_of_nonneg
      intro i _; positivity [hC i]
    _ ≤ ∑ i ∈ Finset.range n, adjacentCellEnergy x l u upper lower i := by
      apply Finset.sum_le_sum
      intro i _
      exact adjacent_cell_mean_floor ha hlu huu (fun t ht ↦ hp _ (ha₀.trans ht)) hδ hd hM
        upper lower i (hmem i) (hmem (i + 1))
    _ ≤ _ := sum_le_tsum _

end LambertianBilliards

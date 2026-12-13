module

public import LambertianBilliards.GraphTransience
public import LambertianBilliards.GraphBlockEnergy

/-! Physical logarithmic escape capacity for a convex tail with two independent walls. -/

@[expose] public section
open Set Real Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
namespace LambertianBilliards.TwoWallChannel
noncomputable section
variable (C : TwoWallChannel)

/-- The block estimate for a convex tail with zero limiting width-to-position ratio. -/
theorem convex_capacity_of_sublinear (ht : FiniteWidthTest C.width) {a₀ : ℝ}
    (hl₀ : ConvexOn ℝ (Ici a₀) C.lower) (hu₀ : ConcaveOn ℝ (Ici a₀) C.upper)
    (hzero : Tendsto (fun x ↦ C.width x / x) atTop (𝓝 0)) : C.HasEscapeCapacity := by
  obtain ⟨r,hr,M,hlip,hulip⟩ := C.geometry.tail
  let a := max 1 (max a₀ r)
  have h₀ : a₀ ≤ a := (le_max_left ..).trans (le_max_right ..)
  have hr' : r ≤ a := (le_max_right ..).trans (le_max_right ..)
  have ha : 0 < a := zero_lt_one.trans_le (le_max_left ..)
  have hA := hr.trans_le hr'
  have hl := hl₀.subset (Ici_subset_Ici.2 h₀) (convex_Ici _)
  have hu := hu₀.subset (Ici_subset_Ici.2 h₀) (convex_Ici _)
  have hp (x : ℝ) (hx : a ≤ x) := C.geometry.ordered x (hA.trans_le hx)
  have hthin : ∀ᶠ x : ℝ in atTop, C.width x ≤ x := by
    filter_upwards [hzero.eventually (gt_mem_nhds zero_lt_one), eventually_gt_atTop (0 : ℝ)]
      with x hx hxpos
    exact ((div_lt_one hxpos).1 hx).le
  obtain ⟨b, hbound⟩ := eventually_atTop.1 hthin
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (max (2*a) b) (by norm_num : (1 : ℝ) < 2)
  let W := (2 : ℝ)^N
  have hstart : 2*a ≤ W := (le_max_left ..).trans hN.le
  have haW : a < W := by linarith
  have htail (x : ℝ) (hx : W ≤ x) : C.width x ≤ x :=
    hbound x ((le_max_right ..).trans (hN.le.trans hx))
  obtain ⟨η,hη,hfloor⟩ := convex_graph_positive_tail_energy hl hu
    (hlip.mono (Ici_subset_Ici.2 hr')) (hulip.mono (Ici_subset_Ici.2 hr'))
    C.lowerMeas C.upperMeas hp ha N hstart htail ht
  refine ⟨2*W,ENNReal.ofReal η,12,ENNReal.ofReal_pos.2 hη,by norm_num,?_⟩
  intro f hf hb hone hz
  have hW : 0 < W := by dsimp [W]; positivity
  have wh (k : ℕ) : W ≤ (2:ℝ)^(N+k) := pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨R,hR⟩ := hz
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt R (by norm_num : (1:ℝ)<2)
  have hs₁ : dyadicMean (C.sideMean f) N 0 = 1 := by
    simpa [dyadicMean,W] using C.sideMean_constant (f := f) (hA.trans haW)
      (show W < 2*W by linarith) 1 (fun z hz ↦ hone z hz.2)
  have hs₀ : dyadicMean (C.sideMean f) N k = 0 := by
    apply C.sideMean_constant ((hA.trans haW).trans_le (wh k)) (by linarith [wh k]) 0
    intro z hz; apply hR; exact hk.le.trans ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (by omega : k ≤ N+k)).trans hz.1)
  have bound := hfloor (f ∘ C.node .upper) (f ∘ C.node .lower)
    (hf.comp (C.node_meas .upper)) (hf.comp (C.node_meas .lower))
    (fun i ↦ C.sideMean_memLp hf hb _ _) hs₁ k hs₀
  have hv (s : ℝ) (hs : W ≤ s) (t : ℝ) (ht : W ≤ t) := clearChord_convex_graphs
    (A := C.A) hl hu (haW.le.trans hs) (haW.le.trans ht) ((hA.trans haW).trans_le hs)
    ((hA.trans haW).trans_le ht) (hp _ (haW.le.trans hs)) (hp _ (haW.le.trans ht))
  have hc := C.rectangle_cost (f := f) measurableSet_Ici measurableSet_Ici
    (fun y (hy : W ≤ y) ↦ (hA.trans haW).trans_le hy)
    (fun y (hy : W ≤ y) ↦ (hA.trans haW).trans_le hy)
    (fun s hs t ht ↦ ⟨hv s hs t ht,hv t ht s hs⟩)
  have hle := hc.trans ((lintegral_mono fun s ↦ setLIntegral_le_lintegral _ _).trans
    ((setLIntegral_le_lintegral _ _).trans (C.oppositeCost_le_energy hf)))
  exact bound.trans ((mul_le_mul_right hle 3).trans_eq (by rw [← mul_assoc]; norm_num))

end
end LambertianBilliards.TwoWallChannel

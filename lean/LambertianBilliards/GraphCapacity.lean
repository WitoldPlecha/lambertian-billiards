module

public import LambertianBilliards.GraphBalance
public import LambertianBilliards.AdjacentCellEnergy
public import LambertianBilliards.FlightEnergy

/-! Comparison of the two analytic lower bounds with the energy of the full physical kernel. -/

@[expose] public section
open Set Real Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace LambertianBilliards.TwoWallChannel
noncomputable section
variable (C : TwoWallChannel)

def faceCost (f : C.State → ℝ) (i j : Face) (s t : ℝ) : ℝ≥0∞ :=
  ((C.patch i).domain ×ˢ (C.patch j).domain).indicator (fun p : Plane ↦
    patchInteraction (C.patch i) (C.patch j) p.1 p.2 *
      ENNReal.ofReal ((f (C.node i p.1) - f (C.node j p.2))^2)) (s,t)

theorem faceCost_meas {f : C.State → ℝ} (hf : Measurable f) (i j : Face) :
    Measurable (Function.uncurry (C.faceCost f i j)) := by
  apply Measurable.indicator _ ((C.patch i).domainMeas.prod (C.patch j).domainMeas)
  exact (measurable_patchInteraction C.geometry.open_channel _ _).mul
    ((((hf.comp (C.node_meas i)).comp measurable_fst).sub
      ((hf.comp (C.node_meas j)).comp measurable_snd)).pow_const 2).ennreal_ofReal

theorem faceCost_le_full {f : C.State → ℝ} (hf : Measurable f) (i j : Face) :
    (∫⁻ s, ∫⁻ t, C.faceCost f i j s t) ≤ ∫⁻ p, ENNReal.ofReal ((f p.1-f p.2)^2) ∂C.J := by
  have hm : Measurable (fun p : C.State × C.State ↦ ENNReal.ofReal ((f p.1-f p.2)^2)) :=
    (((hf.comp measurable_fst).sub (hf.comp measurable_snd)).pow_const 2).ennreal_ofReal
  rw [C.flight_integral hm]
  apply le_trans _ (le_tsum (f := fun k : Face ↦ ∑' j : Face,
    ∫⁻ s in (C.patch k).domain, ∫⁻ t in (C.patch j).domain, patchInteraction _ _ s t *
      ENNReal.ofReal ((f (C.node k s)-f (C.node j t))^2)) i)
  apply le_trans _ (le_tsum (f := fun j : Face ↦ ∫⁻ s in (C.patch i).domain,
    ∫⁻ t in (C.patch j).domain, patchInteraction _ _ s t *
      ENNReal.ofReal ((f (C.node i s)-f (C.node j t))^2)) j)
  rw [← lintegral_indicator (C.patch i).domainMeas]
  apply le_of_eq; apply lintegral_congr; intro s
  by_cases hs : s ∈ (C.patch i).domain
  · rw [indicator_of_mem hs, ← lintegral_indicator (C.patch j).domainMeas]
    apply lintegral_congr; intro t
    by_cases ht : t ∈ (C.patch j).domain <;> simp [faceCost,hs,ht]
  · simp [faceCost,hs]

def oppositeCost (f : C.State → ℝ) (s t : ℝ) :=
  C.faceCost f .upper .lower s t + C.faceCost f .lower .upper s t

theorem oppositeCost_le_energy {f : C.State → ℝ} (hf : Measurable f) :
    (∫⁻ s, ∫⁻ t, C.oppositeCost f s t) ≤ 4 * flightEnergy C.J f := by
  have hm := C.faceCost_meas hf .upper .lower
  simp only [oppositeCost, lintegral_add_left (hm.of_uncurry_left)]
  rw [lintegral_add_left (show Measurable (fun s ↦ ∫⁻ t, C.faceCost f .upper .lower s t) from
    hm.lintegral_prod_right')]
  have h := add_le_add (C.faceCost_le_full hf .upper .lower) (C.faceCost_le_full hf .lower .upper)
  apply h.trans_eq
  rw [← two_mul,flightEnergy,← mul_assoc]
  congr 1
  rw [show (4 : ℝ≥0∞) = 2*2 by norm_num, mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]

theorem cost_on_visible {f : C.State → ℝ} {s t : ℝ}
    (hs : s ∈ (C.patch .upper).domain) (ht : t ∈ (C.patch .lower).domain)
    (hv : clearChord C.D (s,C.upper s) (t,C.lower t)) :
    C.faceCost f .upper .lower s t =
      ENNReal.ofReal (oppositeChordDensity C.lower C.upper s t *
        (f (C.node .upper s)-f (C.node .lower t))^2) := by
  have h₁ := (C.patch .upper).inward s hs _ hv
  have h₂ := (C.patch .lower).inward t ht _ (clearChord_symm hv)
  change 0 ≤ 1*((t-s)*deriv C.upper s-(C.lower t-C.upper s)*1) at h₁
  change 0 ≤ (-1)*((s-t)*deriv C.lower t-(C.upper s-C.lower t)*1) at h₂
  unfold faceCost
  rw [indicator_of_mem (show (s,t) ∈ (C.patch .upper).domain ×ˢ (C.patch .lower).domain from ⟨hs,ht⟩)]
  change patchInteraction (upperGraphPatch _ _ _ C.upperMeas) (lowerGraphPatch _ _ _ C.lowerMeas) s t * _ = _
  rw [opposite_patchInteraction C.lowerMeas C.upperMeas hv (by linarith) (by linarith)]
  rw [mul_comm,← ENNReal.ofReal_mul (sq_nonneg _),mul_comm]

theorem rectangle_cost {f : C.State → ℝ} {I K : Set ℝ} (hI : MeasurableSet I)
    (hK : MeasurableSet K) (hi : I ⊆ Ioi C.A) (hk : K ⊆ Ioi C.A)
    (hv : ∀ s ∈ I, ∀ t ∈ K, clearChord C.D (s,C.upper s) (t,C.lower t) ∧
      clearChord C.D (t,C.upper t) (s,C.lower s)) :
    (∫⁻ s in I, ∫⁻ t in K, graphPairEnergy C.lower C.upper (f ∘ C.node .upper)
      (f ∘ C.node .lower) s t) ≤ ∫⁻ s in I, ∫⁻ t in K, C.oppositeCost f s t := by
  have hreg := (ae_differentiable_on_graph_tail C.geometry.variationUpper).and
    (ae_differentiable_on_graph_tail C.geometry.variationLower)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := volume) hI,ae_restrict_of_ae hreg] with s hs hs'
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := volume) hK,ae_restrict_of_ae hreg] with t ht ht'
  obtain ⟨v,w⟩ := hv s hs t ht
  have su : s ∈ (C.patch .upper).domain := ⟨hi hs,hs'.1 (hi hs)⟩
  have sl : s ∈ (C.patch .lower).domain := ⟨hi hs,hs'.2 (hi hs)⟩
  have tu : t ∈ (C.patch .upper).domain := ⟨hk ht,ht'.1 (hk ht)⟩
  have tl : t ∈ (C.patch .lower).domain := ⟨hk ht,ht'.2 (hk ht)⟩
  have hswap : C.faceCost f .lower .upper s t = C.faceCost f .upper .lower t s := by
    simp only [faceCost, indicator_of_mem (show (s,t) ∈ _ ×ˢ _ from ⟨sl,tu⟩),
      indicator_of_mem (show (t,s) ∈ _ ×ˢ _ from ⟨tu,sl⟩)]
    rw [patchInteraction_swap,sub_sq_comm]
  rw [oppositeCost,hswap,C.cost_on_visible su tl v,C.cost_on_visible tu sl w]
  unfold graphPairEnergy
  simp only [Function.comp_apply, sub_sq_comm (f (C.node .lower s)) (f (C.node .upper t))]
  by_cases h : 0 ≤ oppositeChordDensity C.lower C.upper s t *
      (f (C.node .upper s)-f (C.node .lower t))^2 +
      oppositeChordDensity C.lower C.upper t s * (f (C.node .upper t)-f (C.node .lower s))^2
  · exact (ENNReal.ofReal_le_ofReal (show _ / 2 ≤ _ by linarith only [h])).trans (ENNReal.ofReal_add_le ..)
  · rw [ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (by norm_num))]
    exact zero_le

end
end LambertianBilliards.TwoWallChannel

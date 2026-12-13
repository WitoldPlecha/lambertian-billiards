module

public import LambertianBilliards.DoubleLogCurvature
public import LambertianBilliards.WidthSharpness

/-! Two channels with exactly the same double-logarithmic width and opposite path behavior. -/

@[expose] public section
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped Topology ENNReal
namespace LambertianBilliards.TwoWallChannel
noncomputable section

private theorem centered_doubleLog {c β : ℝ} (hc : 0 < c) :
    ∃ C : TwoWallChannel, C.lower = -(sqrtDoubleLog c β) ∧ C.upper = sqrtDoubleLog c β ∧
      C.width = sqrtDoubleLog c β ∧ ConcaveOn ℝ (Ici C.A) C.upper := by
  let g := sqrtDoubleLog c β
  obtain ⟨a,hpos,hlip⟩ := sqrtDoubleLog_lipschitz_tail (β := β) hc
  obtain ⟨b,hconc⟩ := sqrtDoubleLog_concave_tail (β := β) hc
  let A := max a b
  have lip : LipschitzOnWith 1 g (Ici A) := hlip.mono (Ici_subset_Ici.2 (le_max_left ..))
  have hm : Measurable g := by unfold g sqrtDoubleLog; fun_prop
  let C := centeredLipschitz A g hm (fun x hx ↦ hpos x ((le_max_left ..).trans hx.le)) lip
  exact ⟨C, rfl, rfl, halfWidth_symmetric g,
    hconc.subset (Ici_subset_Ici.2 (le_max_right ..)) (convex_Ici _)⟩

/-- Above the critical beta the centered model escapes through infinitely many collisions.
A displaced channel with the same endpoint and exactly the same width is recurrent. -/
theorem doubleLog_opposite_realizations {c β : ℝ} (hc : 0 < c) (hβ : 1 / 2 < β) :
    ∃ C E : TwoWallChannel, C.lower = -(sqrtDoubleLog c β) ∧ C.upper = sqrtDoubleLog c β ∧
      E.A = C.A ∧ C.width = sqrtDoubleLog c β ∧ E.width = C.width ∧
      (∀ (z : C.State) (ν : Measure ℝ) [IsProbabilityMeasure ν], ν ≪ volume →
        (∀ᵐ θ ∂ν, 0 < exitLength C.D (z.val,angleVector θ)) →
        ∀ᵐ ω ∂C.physicalLaw z ν, C.InfiniteCollisionEscape ω ∧ Tendsto (C.stoppedX ω) atTop atTop) ∧
      (∀ (z : E.State) (ν : Measure ℝ) [IsProbabilityMeasure ν], ν ≪ volume →
        (∀ᵐ θ ∂ν, 0 < exitLength E.D (z.val,angleVector θ)) →
        ∀ᵐ ω ∂E.physicalLaw z ν, E.RecurrentPath ω) := by
  obtain ⟨C,hl,hu,hw,hconc⟩ := centered_doubleLog (β := β) hc
  have bounds : ∀ᶠ x in atTop, sqrtDoubleLog c β x ≤ C.width x ∧ C.width x ≤ sqrtDoubleLog c β x :=
    hw ▸ Eventually.of_forall fun _ ↦ ⟨le_rfl,le_rfl⟩
  have hm : Measurable C.width := (C.upperMeas.sub C.lowerMeas).div_const 2
  obtain ⟨E,hA,hg,hr⟩ := C.exists_recurrent_realization
    (widthTests_doubleLog_of_bounds hc hc hm bounds).2
  have cv : ConvexOn ℝ (Ici C.A) C.lower := by rw [hl,← hu]; exact hconc.neg
  refine ⟨C,E,hl,hu,hA,hw,hg,?_,fun z ν _ hac hin ↦ (hr z ν hac hin).1⟩
  intro z ν _ hac hin
  exact (C.doubleLog_classification hc hc cv hconc bounds z hac hin).mono fun _ h ↦ h.2 hβ

end
end LambertianBilliards.TwoWallChannel

module

public import LambertianBilliards.GraphRecurrence

/-! First finite landing under a prescribed angular density at an arbitrary boundary point. -/

@[expose] public section
open Set Real Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace LambertianBilliards.TwoWallChannel
noncomputable section
variable (C : TwoWallChannel)

def firstLanding (z : C.State) (θ : ℝ) : C.State :=
  ⟨rayEndpoint C.D (z.val,angleVector θ),rayEndpoint_boundary C.geometry.open_channel z.property _⟩

theorem first_finite (ht : ¬FiniteWidthTest C.width) (z : C.State) {ν : Measure ℝ}
    (hac : ν ≪ volume) (hin : ∀ᵐ θ ∂ν, 0 < exitLength C.D (z.val,angleVector θ)) :
    ∀ᵐ θ ∂ν, exitLength C.D (z.val,angleVector θ) ∈ Ioo 0 ⊤ := by
  have hm : Measurable C.width := (C.upperMeas.sub C.lowerMeas).div_const 2
  have hp : ∀ᶠ x in atTop, 0 < C.width x := (eventually_gt_atTop C.A).mono fun x hx ↦
    half_pos (sub_pos.2 (C.geometry.ordered x hx))
  have hn := hac.ae_le (ae_no_terminal_of_width_divergence (A := C.A) hm hp ht z.val 0 volume)
  filter_upwards [hin,hn] with θ h hθ
  exact ⟨h, lt_top_iff_ne_top.2 (by simpa using hθ)⟩

end
end LambertianBilliards.TwoWallChannel

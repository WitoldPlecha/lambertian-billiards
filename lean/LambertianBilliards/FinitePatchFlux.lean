module

public import LambertianBilliards.FiniteFlights
public import LambertianBilliards.PatchFlux

/-! Area formula for finite first hits on regular patches, including channels with terminal rays. -/

@[expose] public section

open Set Filter Real MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace LambertianBilliards

theorem finite_length_of_endpoint_ne {D : Set Plane} {p v : Plane}
    (h : rayEndpoint D (p, v) ≠ p) : exitLength D (p, v) ∈ Ioo 0 ⊤ := by
  constructor
  · apply pos_iff_ne_zero.2
    intro he
    exact h (by simp [rayEndpoint, he, ray])
  · apply lt_top_iff_ne_top.2
    intro he
    exact h (by simp [rayEndpoint, he, ray])

noncomputable def finitePatchMass {D : Set Plane} (a : ReflectingPatch D) (x : ℝ) (C : Set Plane) :=
  lambertAngleLaw {θ | exitLength D (a.point x, frameDir (a.tangent x) a.sign θ) ∈ Ioo 0 ⊤ ∧
    a.emit x θ ∈ C}

/-- The complete patch-to-patch finite-flight formula needs no assumption that other
launches terminate. Tangencies at the target have zero Jacobian. -/
theorem finite_patch_row {D : Set Plane} (hD : IsOpen D) (a b : ReflectingPatch D)
    {x : ℝ} (hx : x ∈ a.domain) {B : Set ℝ} (hB : MeasurableSet B) (hdom : B ⊆ b.domain) :
    ENNReal.ofReal (a.speed x) * finitePatchMass a x (b.point '' B) =
      ∫⁻ y in B, patchInteraction a b x y := by
  let z := a.point x
  let v := a.tangent x
  let E := {y | y ∈ B ∧ clearChord D z (b.point y)}
  let T := fun y ↦ arcsin (chordSine v (b.point y - z))
  have hr : finitePatchMass a x (b.point '' B) = lambertAngleLaw (T '' E) := by
    apply measure_congr
    filter_upwards [ae_lambert_inward] with θ hθ
    constructor
    · rintro ⟨hθfin, y, hy, hend⟩
      let e := frameDir v a.sign θ
      let t := (exitLength D (z, e)).toReal
      change b.point y = ray (z, e) t at hend
      have hp := first_exit_spec hD hθfin.1 hθfin.2.ne
      have hclear := clearChord_of_proper (D := D) hp.1 (frameDir_sq a.sign_sq
        (a.speed_pos hx) θ) hp.2.2
      refine ⟨y, ⟨hy, hend ▸ hclear⟩, ?_⟩
      have hdiff : b.point y - z = t • e := by rw [hend]; ext <;> dsimp [ray] <;> ring
      dsimp only [T]; rw [hdiff]
      exact frame_projection a.sign_sq (a.speed_pos hx) hp.1 ⟨hθ.1.le, hθ.2.le⟩
    · rintro ⟨y, hy, rfl⟩
      have hend := endpoint_of_visible hD a.sign_sq (a.speed_pos hx) hy.2 (b.outside _
        (hdom hy.1)) (a.inward x hx _ hy.2)
      refine ⟨finite_length_of_endpoint_ne (hend ▸ hy.2.1), y, hy.1, hend.symm⟩
  rw [hr]
  exact patch_window hD a b hx hB hdom

end LambertianBilliards

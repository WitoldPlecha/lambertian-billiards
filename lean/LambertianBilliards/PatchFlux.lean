module

public import LambertianBilliards.VisibleFlights

/-! Reciprocity between visible boundary patches and the flux estimate for an opening. -/
@[expose] public section
open Set Real MeasureTheory Filter
open scoped ENNReal Topology
namespace LambertianBilliards
noncomputable section

/-- The sign fixes the inward choice of normal for the oriented parameter tangent. -/
structure ReflectingPatch (D : Set Plane) extends FlightArc where
  sign : ℝ
  sign_sq : sign^2=1
  outside : ∀ x ∈ domain, point x ∉ D
  inward : ∀ x ∈ domain, ∀ w, clearChord D (point x) w → 0 ≤ sign*crossProd (w-point x) (tangent x)

def ReflectingPatch.emit {D : Set Plane} (a : ReflectingPatch D) (x θ : ℝ) :=
  rayEndpoint D (a.point x,frameDir (a.tangent x) a.sign θ)

theorem measurable_emit {D : Set Plane} (hD : IsOpen D) (a : ReflectingPatch D) :
    Measurable (Function.uncurry a.emit) := by
  have ht := a.tangentMeas.comp (show Measurable (Prod.fst : Plane → ℝ) from measurable_fst)
  have hp := a.pointMeas.comp (show Measurable (Prod.fst : Plane → ℝ) from measurable_fst)
  apply (measurable_rayEndpoint hD).comp
  apply hp.prodMk
  unfold frameDir vecLen
  fun_prop

open Classical in
def patchInteraction {D : Set Plane} (a b : ReflectingPatch D) (x y : ℝ) : ℝ≥0∞ :=
  if clearChord D (a.point x) (b.point y) then
    ENNReal.ofReal (chordWeight (a.tangent x) (b.tangent y) (b.point y-a.point x)) else 0

theorem patchInteraction_swap {D : Set Plane} (a b : ReflectingPatch D) (x y : ℝ) :
    patchInteraction a b x y = patchInteraction b a y x := by
  classical
  by_cases h : clearChord D (a.point x) (b.point y)
  · simp only [patchInteraction,ite_eq_left h,ite_eq_left (clearChord_symm h)]
    rw [← neg_sub (b.point y) (a.point x),chordWeight_swap]
  · simp only [patchInteraction,ite_eq_right h,ite_eq_right (mt clearChord_symm h)]

theorem measurable_patchInteraction {D : Set Plane} (hD : IsOpen D) (a b : ReflectingPatch D) :
    Measurable (Function.uncurry (patchInteraction a b)) := by
  have ha := a.pointMeas.comp (show Measurable (Prod.fst : Plane → ℝ) from measurable_fst)
  have hb := b.pointMeas.comp (show Measurable (Prod.snd : Plane → ℝ) from measurable_snd)
  have h1 := a.tangentMeas.comp (show Measurable (Prod.fst : Plane → ℝ) from measurable_fst)
  have h2 := b.tangentMeas.comp (show Measurable (Prod.snd : Plane → ℝ) from measurable_snd)
  apply Measurable.ite ((ha.prodMk hb) (measurableSet_clearChord hD)) _ measurable_const
  unfold chordWeight crossProd vecLen
  fun_prop

theorem patch_window {D : Set Plane} (hD : IsOpen D) (a b : ReflectingPatch D) {x : ℝ}
    (hx : x ∈ a.domain)
    {B : Set ℝ} (hB : MeasurableSet B) (hdom : B ⊆ b.domain) :
    ENNReal.ofReal (a.speed x) * lambertAngleLaw ((fun y ↦ arcsin (chordSine (a.tangent x)
      (b.point y-a.point x))) '' (B ∩ {y | clearChord D (a.point x) (b.point y)})) = ∫⁻ y in B,
      patchInteraction a b x y := by
  let z := a.point x
  let v := a.tangent x
  let E := {y | y ∈ B ∧ clearChord D z (b.point y)}
  let T := fun y ↦ arcsin (chordSine v (b.point y-z))
  have hE : MeasurableSet E := hB.inter ((measurable_const.prodMk b.pointMeas)
    (measurableSet_clearChord hD))
  have hsub : E ⊆ visibleParams D z b.toFlightArc := fun y hy ↦ ⟨hdom hy.1,hy.2⟩
  have hmass := visible_angular_mass hD b.toFlightArc v z a.sign_sq (a.speed_pos hx) hE hsub
    (fun y hy ↦ b.outside y (hdom hy.1)) (fun y hy ↦ a.inward x hx _ hy.2)
  refine hmass.trans ?_
  let V := {y | clearChord D z (b.point y)}
  have hV : MeasurableSet V := (measurable_const.prodMk b.pointMeas) (measurableSet_clearChord hD)
  change (∫⁻ y in B ∩ V, _) = _
  rw [inter_comm,← Measure.restrict_restrict hV,← lintegral_indicator hV]
  apply setLIntegral_congr_fun hB
  intro y hy
  by_cases h : y ∈ V
  · rw [indicator_of_mem h, patchInteraction, ite_eq_left (show clearChord D (a.point x)
      (b.point y) from h)]
  · rw [indicator_of_notMem h, patchInteraction, ite_eq_right (show ¬ clearChord D (a.point x)
      (b.point y) from h)]
/-- Flux between two sets of parameters of a symmetric visible-pair density. -/
def patchFlux {D : Set Plane} (a b : ReflectingPatch D) (I J : Set ℝ) :=
  ∫⁻ x in I, ∫⁻ y in J, patchInteraction a b x y

theorem patchFlux_swap {D : Set Plane} (hD : IsOpen D) (a b : ReflectingPatch D) (I J : Set ℝ) :
    patchFlux a b I J = patchFlux b a J I := by
  unfold patchFlux
  rw [lintegral_lintegral_swap (measurable_patchInteraction hD a b).aemeasurable]
  exact lintegral_congr fun y ↦ lintegral_congr fun x ↦ patchInteraction_swap a b x y

def ReflectingPatch.clip {D D' : Set Plane} (a : ReflectingPatch D) (h : D' ⊆ D) :
    ReflectingPatch D' where
  toFlightArc := a.toFlightArc
  sign := a.sign
  sign_sq := a.sign_sq
  outside := fun x hx hi ↦ a.outside x hx (h hi)
  inward := fun x hx w hw ↦ a.inward x hx w ⟨hw.1,fun _ ht ↦ h (hw.2 ht)⟩

end
end LambertianBilliards

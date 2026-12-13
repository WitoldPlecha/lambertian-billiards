module

public import LambertianBilliards.FiniteFlights
public import LambertianBilliards.CollisionLaw

/-! The full chain, retaining a terminal ray's launch point and direction. -/

@[expose] public section

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace LambertianBilliards

/-- The left summand records a zero-length launch. A positive infinite flight stores
the point and direction, so its position in physical time remains available. -/
abbrev FlightStop := Unit ⊕ (Plane × Plane)
abbrev FlightState (D : Set Plane) := Boundary D ⊕ FlightStop

open Classical in
noncomputable def flightSample {D : Set Plane} (hD : IsOpen D) (dir : Boundary D × ℝ → Plane)
    (p : Boundary D × ℝ) : FlightState D :=
  if flightLength dir p = ⊤ then .inr (.inr (p.1.val, dir p))
  else if 0 < flightLength dir p then .inl (boundaryStep hD dir p)
  else .inr (.inl ())

theorem measurable_flightSample {D : Set Plane} (hD : IsOpen D)
    {dir : Boundary D × ℝ → Plane} (hd : Measurable dir) : Measurable (flightSample hD dir) := by
  unfold flightSample
  refine Measurable.ite (measurableSet_eq_fun (measurable_flightLength hD hd) measurable_const)
    ?_ ?_
  · exact measurable_inr.comp (measurable_inr.comp
    ((measurable_subtypeVal.comp measurable_fst).prodMk hd))
  · exact Measurable.ite (measurableSet_lt measurable_const (measurable_flightLength hD hd))
      (measurable_inl.comp (measurable_boundaryStep hD hd)) measurable_const

noncomputable def launchKernel {D : Set Plane} (hD : IsOpen D) (dir : Boundary D × ℝ → Plane)
    (law : Kernel (Boundary D) ℝ) : Kernel (Boundary D) (FlightState D) :=
  ((Kernel.deterministic id measurable_id).prod law).map (flightSample hD dir)

theorem launchKernel_row {D : Set Plane} (hD : IsOpen D) {dir : Boundary D × ℝ → Plane}
    (hd : Measurable dir) (law : Kernel (Boundary D) ℝ) [IsMarkovKernel law] (z : Boundary D) :
    launchKernel hD dir law z = (law z).map (fun θ ↦ flightSample hD dir (z, θ)) := by
  rw [launchKernel, Kernel.map_apply _ (measurable_flightSample hD hd), Kernel.prod_apply,
    Kernel.deterministic_apply, id_eq, Measure.dirac_prod,
      Measure.map_map (measurable_flightSample hD hd)
      measurable_prodMk_left]
  rfl

/-- Each terminal record is absorbing. Until then this chain follows
the actual sampled first hits. -/
noncomputable def stoppedFlightKernel {D : Set Plane} (hD : IsOpen D)
    (dir : Boundary D × ℝ → Plane) (law : Kernel (Boundary D) ℝ)
      : Kernel (FlightState D) (FlightState D) where
  toFun := Sum.elim (launchKernel hD dir law) (fun r ↦ Measure.dirac (.inr r))
  measurable' := (launchKernel hD dir law).measurable.sumElim
    (Measure.measurable_dirac.comp measurable_inr)

@[simp] theorem stoppedFlightKernel_stop {D : Set Plane} (hD : IsOpen D)
    (dir : Boundary D × ℝ → Plane)
    (law : Kernel (Boundary D) ℝ) (r : FlightStop) :
    stoppedFlightKernel hD dir law (.inr r) = Measure.dirac (.inr r) := rfl

theorem stoppedFlightKernel_markov {D : Set Plane} (hD : IsOpen D) {dir : Boundary D × ℝ → Plane}
    (hd : Measurable dir) (law : Kernel (Boundary D) ℝ) [IsMarkovKernel law] :
    IsMarkovKernel (stoppedFlightKernel hD dir law) := by
  have : IsMarkovKernel (launchKernel hD dir law) :=
    Kernel.IsMarkovKernel.map _ (measurable_flightSample hD hd)
  constructor
  rintro (z|r)
  · change IsProbabilityMeasure (launchKernel hD dir law z); infer_instance
  · change IsProbabilityMeasure (Measure.dirac (Sum.inr r : FlightState D)); infer_instance

/-- On the live states the stopped trajectory has precisely the finite-hit row. -/
theorem stoppedFlightKernel_live {D : Set Plane} (hD : IsOpen D) {dir : Boundary D × ℝ → Plane}
    (hd : Measurable dir) (law : Kernel (Boundary D) ℝ) [IsMarkovKernel law]
    (z : Boundary D) {B : Set (Boundary D)} (hB : MeasurableSet B) :
    stoppedFlightKernel hD dir law (.inl z) (Sum.inl '' B) = finiteFlightKernel hD hd law z B := by
  change launchKernel hD dir law z _ = _
  have hm : Measurable (fun θ ↦ flightSample hD dir (z, θ)) :=
    (measurable_flightSample hD hd).comp measurable_prodMk_left
  have hb : Measurable (fun θ ↦ boundaryStep hD dir (z, θ)) :=
    (measurable_boundaryStep hD hd).comp measurable_prodMk_left
  rw [launchKernel_row hD hd, Measure.map_apply hm hB.inl_image, finiteFlightKernel_row,
    Measure.map_apply hb hB, Measure.restrict_apply (hb hB)]
  apply congrArg (law z)
  ext θ
  by_cases ht : flightLength dir (z, θ) = ⊤
  · simp [flightSample, finiteLaunches, ht]
  · by_cases hp : 0 < flightLength dir (z, θ) <;>
      simp [flightSample, finiteLaunches, ht, hp, lt_top_iff_ne_top]

end LambertianBilliards

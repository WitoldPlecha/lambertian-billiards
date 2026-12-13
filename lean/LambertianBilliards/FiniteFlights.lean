module

public import LambertianBilliards.GraphGeometry

/-! The finite first-hit subkernel. A terminal ray is recorded by its launch direction. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal Topology

namespace LambertianBilliards

theorem exitLength_eq_top_iff {D : Set Plane} {p : Plane × Plane} :
    exitLength D p = ⊤ ↔ ∀ t > 0, ray p t ∈ D := by
  constructor
  · intro h t ht
    exact inside_before_exit ht (h ▸ ENNReal.ofReal_lt_top)
  · intro h
    by_contra hn
    obtain ⟨q, hq⟩ := exists_rat_gt (exitLength D p).toReal
    have hh := safe_le (D := D) (p := p) (q := q) (fun t ht ↦ h t ht.1)
    rw [← ENNReal.ofReal_toReal hn] at hh
    exact (not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).2 hq)) hh

noncomputable def flightLength {D : Set Plane} (dir : Boundary D × ℝ → Plane)
    (p : Boundary D × ℝ) : ℝ≥0∞ := exitLength D (p.1.val, dir p)

theorem measurable_flightLength {D : Set Plane} (hD : IsOpen D)
    {dir : Boundary D × ℝ → Plane} (hd : Measurable dir) : Measurable (flightLength dir) :=
  (measurable_exitLength hD).comp ((measurable_subtypeVal.comp measurable_fst).prodMk hd)

noncomputable def finiteLaunches {D : Set Plane} (dir : Boundary D × ℝ → Plane)
    : Set (Boundary D × ℝ) :=
  flightLength dir ⁻¹' Ioo 0 ⊤

theorem measurableSet_finiteLaunches {D : Set Plane} (hD : IsOpen D)
    {dir : Boundary D × ℝ → Plane} (hd : Measurable dir) : MeasurableSet (finiteLaunches dir) :=
  (measurable_flightLength hD hd) measurableSet_Ioo

/-- Only positive finite flights contribute to this kernel. In particular an infinite flight
does not create a self-transition at its launch point. -/
noncomputable def finiteFlightKernel {D : Set Plane} (hD : IsOpen D)
    {dir : Boundary D × ℝ → Plane} (hd : Measurable dir) (law : Kernel (Boundary D) ℝ) :
    Kernel (Boundary D) (Boundary D) :=
  (((Kernel.deterministic id measurable_id).prod law).restrict
    (measurableSet_finiteLaunches hD hd)).map (boundaryStep hD dir)

theorem finiteFlightKernel_row {D : Set Plane} (hD : IsOpen D) {dir : Boundary D × ℝ → Plane}
    (hd : Measurable dir) (law : Kernel (Boundary D) ℝ) [IsMarkovKernel law] (z : Boundary D) :
    finiteFlightKernel hD hd law z =
      ((law z).restrict {θ | (z, θ) ∈ finiteLaunches dir}).map
        (fun θ ↦ boundaryStep hD dir (z, θ)) := by
  rw [finiteFlightKernel, Kernel.map_apply _ (measurable_boundaryStep hD hd), Kernel.restrict_apply,
    Kernel.prod_apply, Kernel.deterministic_apply, id_eq, Measure.dirac_prod,
    Measure.restrict_map measurable_prodMk_left (measurableSet_finiteLaunches hD hd),
    Measure.map_map (measurable_boundaryStep hD hd) measurable_prodMk_left]
  rfl

theorem finiteFlightKernel_mass {D : Set Plane} (hD : IsOpen D) {dir : Boundary D × ℝ → Plane}
    (hd : Measurable dir) (law : Kernel (Boundary D) ℝ) [IsMarkovKernel law] (z : Boundary D) :
    finiteFlightKernel hD hd law z univ = law z {θ | (z, θ) ∈ finiteLaunches dir} := by
  have hm : Measurable (fun θ ↦ boundaryStep hD dir (z, θ)) :=
    (measurable_boundaryStep hD hd).comp measurable_prodMk_left
  rw [finiteFlightKernel_row, Measure.map_apply hm MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ]

theorem finiteFlightKernel_mass_le_one {D : Set Plane} (hD : IsOpen D)
    {dir : Boundary D × ℝ → Plane} (hd : Measurable dir) (law : Kernel (Boundary D) ℝ)
    [IsMarkovKernel law] (z : Boundary D) : finiteFlightKernel hD hd law z univ ≤ 1 := by
  rw [finiteFlightKernel_mass]
  exact prob_le_one

instance {D : Set Plane} (hD : IsOpen D) {dir : Boundary D × ℝ → Plane} (hd : Measurable dir)
    (law : Kernel (Boundary D) ℝ) [IsMarkovKernel law] :
    IsFiniteKernel (finiteFlightKernel hD hd law) :=
  ⟨1, by norm_num, finiteFlightKernel_mass_le_one hD hd law⟩


/-- At an admissible launch, all missing mass consists of infinite rays. -/
theorem finiteFlightKernel_mass_add_terminal {D : Set Plane} (hD : IsOpen D)
    {dir : Boundary D × ℝ → Plane} (hd : Measurable dir) (law : Kernel (Boundary D) ℝ)
    [IsMarkovKernel law] (z : Boundary D) (hin : ∀ᵐ θ ∂law z, 0 < flightLength dir (z, θ)) :
    finiteFlightKernel hD hd law z univ + law z {θ | flightLength dir (z, θ) = ⊤} = 1 := by
  let s := {θ | (z, θ) ∈ finiteLaunches dir}
  have hs : MeasurableSet s := measurable_prodMk_left (measurableSet_finiteLaunches hD hd)
  have he : sᶜ =ᵐ[law z] {θ | flightLength dir (z, θ) = ⊤} := by
    filter_upwards [hin] with θ hθ
    simp [s, finiteLaunches, hθ, lt_top_iff_ne_top]
  rw [finiteFlightKernel_mass, ← measure_congr he, measure_add_measure_compl hs, measure_univ]

end LambertianBilliards

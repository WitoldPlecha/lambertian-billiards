module

public import LambertianBilliards.WallAngles
public import Mathlib.Topology.CompactOpen
public import Mathlib.Probability.Kernel.Composition.Prod

/-! First exit along a ray. Testing compact subsegments also detects isolated tangencies. -/

@[expose] public section

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace LambertianBilliards

abbrev Plane := ℝ × ℝ

def ray (p : Plane × Plane) (t : ℝ) : Plane :=
  (p.1.1 + t * p.2.1, p.1.2 + t * p.2.2)

private theorem continuous_ray : Continuous (Function.uncurry ray) := by
  unfold Function.uncurry ray
  fun_prop

private theorem ray_continuous (p : Plane × Plane) : Continuous (ray p) :=
  continuous_ray.comp (continuous_const.prodMk continuous_id)

private theorem safe_measurable {D : Set Plane} (hD : IsOpen D) (q : ℚ) :
    MeasurableSet {p | MapsTo (ray p) (Ioc 0 (q : ℝ)) D} := by
  let f : C((Plane × Plane) × ℝ, Plane) := ⟨Function.uncurry ray, continuous_ray⟩
  have hcompact (r : ℚ) : IsOpen {p | MapsTo (ray p) (Icc (r : ℝ) (q : ℝ)) D} :=
    (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc hD).preimage f.curry.continuous
  have he : {p | MapsTo (ray p) (Ioc 0 (q : ℝ)) D} =
      ⋂ r : {r : ℚ // 0 < r}, {p | MapsTo (ray p) (Icc (r : ℝ) (q : ℝ)) D} := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro h r t ht
      exact h ⟨(show (0 : ℝ) < (r : ℚ) by exact_mod_cast r.property).trans_le ht.1, ht.2⟩
    · intro h t ht
      obtain ⟨r, hr, hrt⟩ := exists_rat_btwn ht.1
      exact h ⟨r, by exact_mod_cast hr⟩ ⟨hrt.le, ht.2⟩
  rw [he]
  exact MeasurableSet.iInter fun r ↦ (hcompact r).measurableSet

open Classical in
noncomputable def exitLength (D : Set Plane) (p : Plane × Plane) : ℝ≥0∞ :=
  ⨆ q : ℚ, if MapsTo (ray p) (Ioc 0 (q : ℝ)) D then ENNReal.ofReal q else 0

theorem measurable_exitLength {D : Set Plane} (hD : IsOpen D) : Measurable (exitLength D) :=
  Measurable.iSup fun q ↦ Measurable.ite (safe_measurable hD q) measurable_const measurable_const

theorem safe_le {D : Set Plane} {p : Plane × Plane} {q : ℚ}
    (hq : MapsTo (ray p) (Ioc 0 (q : ℝ)) D) : ENNReal.ofReal q ≤ exitLength D p := by
  classical
  unfold exitLength
  simpa only [ite_eq_left hq] using le_iSup
    (fun r : ℚ ↦ if MapsTo (ray p) (Ioc 0 (r : ℝ)) D then ENNReal.ofReal r else 0) q

theorem inside_before_exit {D : Set Plane} {p : Plane × Plane} {t : ℝ}
    (ht : 0 < t) (h : ENNReal.ofReal t < exitLength D p) : ray p t ∈ D := by
  classical
  obtain ⟨q, hq⟩ := lt_iSup_iff.mp h
  split at hq
  · rename_i hs
    exact hs ⟨ht, (ENNReal.ofReal_lt_ofReal_iff'.1 hq).1.le⟩
  · exact (not_lt_of_ge (zero_le : (0 : ℝ≥0∞) ≤ _) hq).elim

theorem exitLength_le_of_outside {D : Set Plane} {p : Plane × Plane} {t : ℝ}
    (ht : 0 < t) (hout : ray p t ∉ D) : exitLength D p ≤ ENNReal.ofReal t :=
  le_of_not_gt fun h ↦ hout (inside_before_exit ht h)

theorem exitLength_pos_of_inward {D : Set Plane} {p : Plane × Plane} {r : ℝ}
    (hr : 0 < r) (hi : MapsTo (ray p) (Ioo 0 r) D) : 0 < exitLength D p := by
  obtain ⟨q, hq, hqr⟩ := exists_rat_btwn hr
  exact (ENNReal.ofReal_pos.2 hq).trans_le (safe_le (q := q) (fun _ ht ↦ hi ⟨ht.1,
    ht.2.trans_lt hqr⟩))

/-- For inward finite flights the endpoint is on the topological boundary and all earlier
positive times are in the domain. -/
theorem first_exit_spec {D : Set Plane} (hD : IsOpen D) {p : Plane × Plane}
    (hp : 0 < exitLength D p) (hfin : exitLength D p ≠ ⊤) :
    let T := (exitLength D p).toReal
    0 < T ∧ ray p T ∈ frontier D ∧ MapsTo (ray p) (Ioo 0 T) D := by
  let T := (exitLength D p).toReal
  have hT : 0 < T := ENNReal.toReal_pos hp.ne' hfin
  have he : ENNReal.ofReal T = exitLength D p := ENNReal.ofReal_toReal hfin
  have hi : MapsTo (ray p) (Ioo 0 T) D := fun _ ht ↦ inside_before_exit ht.1
    (he ▸ (ENNReal.ofReal_lt_ofReal_iff hT).2 ht.2)
  have hcl : ray p T ∈ closure D := by
    apply map_mem_closure (ray_continuous p) _ hi
    rw [closure_Ioo hT.ne]
    exact ⟨hT.le, le_rfl⟩
  refine ⟨hT, ⟨hcl, ?_⟩, hi⟩
  rw [hD.interior_eq]
  intro hin
  have hn := (hD.preimage (ray_continuous p)).mem_nhds hin
  obtain ⟨a, b, ⟨ha, hb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.1 hn
  obtain ⟨q, hq, hqb⟩ := exists_rat_btwn hb
  have hs : MapsTo (ray p) (Ioc 0 (q : ℝ)) D := by
    intro t ht
    rcases lt_or_ge t T with h | h
    · exact hi ⟨ht.1, h⟩
    · exact hab ⟨ha.trans_le h, ht.2.trans_lt hqb⟩
  exact (not_lt_of_ge (safe_le hs) (he ▸ (ENNReal.ofReal_lt_ofReal_iff (hT.trans hq)).2 hq))

/-- Zero and infinite flight times are assigned the launch point. -/
noncomputable def rayEndpoint (D : Set Plane) (p : Plane × Plane) : Plane :=
  ray p (exitLength D p).toReal

theorem measurable_rayEndpoint {D : Set Plane} (hD : IsOpen D) : Measurable (rayEndpoint D) :=
  continuous_ray.measurable.comp (measurable_id.prodMk (measurable_exitLength hD).ennreal_toReal)

theorem rayEndpoint_boundary {D : Set Plane} (hD : IsOpen D) {z : Plane}
    (hz : z ∈ frontier D) (e : Plane) : rayEndpoint D (z, e) ∈ frontier D := by
  by_cases ht : exitLength D (z, e) = ⊤
  · simpa [rayEndpoint, ht, ray] using hz
  by_cases h₀ : exitLength D (z, e) = 0
  · simpa [rayEndpoint, h₀, ray] using hz
  exact (first_exit_spec hD (pos_iff_ne_zero.2 h₀) ht).2.1

abbrev Boundary (D : Set Plane) := ↥(frontier D)

/-- Sampling an angle may depend measurably on the launch point. This also permits a
separate first-launch distribution at corners. -/
noncomputable def boundaryStep {D : Set Plane} (hD : IsOpen D)
    (direction : Boundary D × ℝ → Plane) (p : Boundary D × ℝ) : Boundary D :=
  ⟨rayEndpoint D (p.1, direction p), rayEndpoint_boundary hD p.1.property _⟩

theorem measurable_boundaryStep {D : Set Plane} (hD : IsOpen D)
    {dir : Boundary D × ℝ → Plane} (hd : Measurable dir) : Measurable (boundaryStep hD dir) :=
  ((measurable_rayEndpoint hD).comp ((measurable_subtypeVal.comp measurable_fst).prodMk
    hd)).subtype_mk

theorem endpoint_of_open_chord {D : Set Plane} (hD : IsOpen D) {p : Plane × Plane} {r : ℝ}
    (hr : 0 < r) (hi : MapsTo (ray p) (Ioo 0 r) D) (hend : ray p r ∉ D) :
    rayEndpoint D p = ray p r := by
  have hle := exitLength_le_of_outside hr hend
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hs := first_exit_spec hD (exitLength_pos_of_inward hr hi) hf
  have h : (exitLength D p).toReal ≤ r := by
    simpa [hr.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  have he := h.eq_or_lt
  rcases he with e|l
  · rw [rayEndpoint, e]
  · exact (hs.2.1.2 (hD.interior_eq.symm ▸ hi ⟨hs.1,l⟩)).elim

end LambertianBilliards

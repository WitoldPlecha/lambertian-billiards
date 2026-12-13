module

public import LambertianBilliards.GraphKernel
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! Null sets of arclength subtend a null set of finite-flight angles at every source. -/

@[expose] public section
open Set Real Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace LambertianBilliards

theorem hausdorff_one_image_null {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology X] {E : Set X} {f : X → Y}
    (hf : LocallyLipschitzOn E f) (hE : μH[1] E = 0) : μH[1] (f '' E) = 0 := by
  classical
  have localBound (x : X) (hx : x ∈ E) :
      ∃ U ∈ 𝓝 x, ∃ K, LipschitzOnWith K f (U ∩ E) := by
    obtain ⟨K, T, hT, hK⟩ := hf hx
    obtain ⟨U, hU, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hT
    exact ⟨U, hU, K, hK.mono hsub⟩
  choose U hU K hK using localBound
  obtain ⟨C, hC, hcover⟩ := (IsLindelof.of_coe (s := E)).elim_nhds_subcover' U hU
  apply measure_mono_null (t := ⋃ x ∈ C, f '' (U x x.property ∩ E))
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcover hx)
    exact mem_iUnion₂.2 ⟨y, hy, x, ⟨hxy, hx⟩, rfl⟩
  · apply (measure_biUnion_null_iff hC).2
    intro x _
    have h := (hK x x.property).hausdorffMeasure_image_le (d := 1) zero_le_one
    simpa [measure_mono_null (inter_subset_right (s := U x x.property)) hE] using h

private theorem angle_at_target_smooth {z v w : Plane}
    (hne : w ≠ z) (ha : chordSine v (w - z) ≠ -1) (hb : chordSine v (w - z) ≠ 1) :
    ContDiffAt ℝ 1 (fun w ↦ arcsin (chordSine v (w - z))) w := by
  apply (contDiffAt_arcsin ha hb).comp (f := fun w ↦ chordSine v (w-z)) w
  have hlen := vecLen_pos (sub_ne_zero.2 hne)
  have hsq : 0 < (w - z).1^2 + (w - z).2^2 := by
    rw [← vecLen_sq]; positivity
  unfold chordSine dotProd
  apply ContDiffAt.div_const
  apply ContDiffAt.div
  · fun_prop
  · unfold vecLen
    exact (show ContDiffAt ℝ 1 (fun p : Plane ↦ (p-z).1^2 + (p-z).2^2) w by fun_prop).sqrt hsq.ne'
  · exact hlen.ne'

/-- The angular law can be any density on the open inward semicircle of this frame. -/
theorem ae_finite_endpoint_avoids_null {D : Set Plane} (z v : Plane) {k : ℝ}
    (hk : k ^ 2 = 1) (hv : 0 < vecLen v) {E : Set Plane} (hE : μH[1] E = 0)
    {ν : Measure ℝ} (hac : ν ≪ volume) :
    ∀ᵐ θ ∂ν, θ ∈ Ioo (-(π / 2)) (π / 2) →
      exitLength D (z, frameDir v k θ) ∈ Ioo 0 ⊤ →
      rayEndpoint D (z, frameDir v k θ) ∉ E := by
  let S := {w ∈ E | w ≠ z ∧ chordSine v (w-z) ≠ -1 ∧ chordSine v (w-z) ≠ 1}
  let T := fun w ↦ arcsin (chordSine v (w-z))
  have hLip : LocallyLipschitzOn S T := by
    intro w hw
    obtain ⟨K, U, hU, hK⟩ :=
      (angle_at_target_smooth hw.2.1 hw.2.2.1 hw.2.2.2).exists_lipschitzOnWith
    exact ⟨K, U, mem_nhdsWithin_of_mem_nhds hU, hK⟩
  have hzero := hausdorff_one_image_null hLip (measure_mono_null (fun _ h ↦ h.1) hE)
  rw [hausdorffMeasure_real] at hzero
  filter_upwards [hac.ae_le (measure_eq_zero_iff_ae_notMem.1 hzero)] with θ hθ hi hfin hit
  let e := frameDir v k θ
  let t := (exitLength D (z,e)).toReal
  have ht : 0 < t := ENNReal.toReal_pos hfin.1.ne' hfin.2.ne
  let w := rayEndpoint D (z,e)
  have he : w - z = t • e := by ext <;> dsimp [w, t, rayEndpoint, ray] <;> ring
  have he0 : e ≠ 0 := by
    have h := frameDir_sq hk hv θ
    change e.1 ^ 2 + e.2 ^ 2 = 1 at h
    intro hc; simp [hc] at h
  have hw : w ≠ z := sub_ne_zero.mp (he ▸ smul_ne_zero ht.ne' he0)
  have hangle : T w = θ := by
    dsimp only [T]; rw [he]; exact frame_projection hk hv ht ⟨hi.1.le, hi.2.le⟩
  have hk1 : chordSine v (w-z) ≠ -1 := by
    intro h; dsimp only [T] at hangle; rw [h, arcsin_neg_one] at hangle; linarith [hi.1]
  have hk2 : chordSine v (w-z) ≠ 1 := by
    intro h; dsimp only [T] at hangle; rw [h, arcsin_one] at hangle; linarith [hi.2]
  exact hθ ⟨w, ⟨hit, hw, hk1, hk2⟩, hangle⟩

/-- A full-circle angular density gives zero mass to every arclength-null target,
including from corners. Angles are allowed to range over the whole real line. -/
theorem ae_polar_finite_endpoint_avoids_null {D : Set Plane} (z : Plane)
    {E : Set Plane} (hE : μH[1] E = 0) {ν : Measure ℝ} (hac : ν ≪ volume) :
    ∀ᵐ θ ∂ν, exitLength D (z,(cos θ, sin θ)) ∈ Ioo 0 ⊤ →
      rayEndpoint D (z,(cos θ, sin θ)) ∉ E := by
  let S := {w ∈ E | w.1 ≠ z.1}
  let T := fun (j : ℤ) (w : Plane) ↦ arctan ((w.2-z.2)/(w.1-z.1)) + j*π
  have hnull (j : ℤ) : volume (T j '' S) = 0 := by
    rw [← hausdorffMeasure_real]
    apply hausdorff_one_image_null (E := S) _ (measure_mono_null (fun _ h ↦ h.1) hE)
    intro w hw
    have hs : ContDiffAt ℝ 1 (fun p : Plane ↦ (p.2-z.2)/(p.1-z.1)) w := by
      fun_prop (disch := exact sub_ne_zero.2 hw.2)
    have h : ContDiffAt ℝ 1 (T j) w := (contDiff_arctan.contDiffAt.comp w hs).add contDiffAt_const
    obtain ⟨K,U,hU,hK⟩ := h.exists_lipschitzOnWith
    exact ⟨K,U,mem_nhdsWithin_of_mem_nhds hU,hK⟩
  have hcos : ∀ᵐ θ ∂volume, cos θ ≠ 0 := by
    apply ae_iff.2
    apply measure_mono_null (t := Set.range (fun j : ℤ ↦ (j : ℝ)*π-π/2)) _
      ((countable_range _).measure_zero volume)
    intro θ hh
    have hs : sin (θ+π/2) = 0 := by simpa [sin_add] using not_not.mp hh
    obtain ⟨j,hj⟩ := sin_eq_zero_iff.1 hs
    exact ⟨j,by dsimp; linarith⟩
  filter_upwards [hac.ae_le hcos, hac.ae_le (measure_eq_zero_iff_ae_notMem.1
    (measure_iUnion_null hnull))] with θ hc hn hfin hit
  let t := (exitLength D (z,(cos θ,sin θ))).toReal
  have ht : 0 < t := ENNReal.toReal_pos hfin.1.ne' hfin.2.ne
  let w := rayEndpoint D (z,(cos θ,sin θ))
  have hx : w.1-z.1 = t*cos θ := by dsimp [w,t,rayEndpoint,ray]; ring
  have hy : w.2-z.2 = t*sin θ := by dsimp [w,t,rayEndpoint,ray]; ring
  let p := (w.2-z.2)/(w.1-z.1)
  have hp : p = sin θ / cos θ := by dsimp [p]; rw [hx,hy]; field_simp
  have hs : sin (θ-arctan p) = 0 := by
    rw [sin_sub,sin_arctan,cos_arctan,hp]; field_simp; ring
  obtain ⟨j,hj⟩ := sin_eq_zero_iff.1 hs
  apply hn (mem_iUnion.2 ⟨j,w,⟨hit,sub_ne_zero.mp (hx ▸ mul_ne_zero ht.ne' hc)⟩,?_⟩)
  change arctan p + j*π = θ; linarith


end LambertianBilliards

module

public import LambertianBilliards.GraphBoundary

/-! The cosine factors of a visible chord in the physical inward frames. -/

@[expose] public section
open Set MeasureTheory
open scoped ENNReal

namespace LambertianBilliards
noncomputable section

/-- Unit direction along a nonzero displacement, using the Euclidean length. -/
def unitChord (d : Plane) : Plane := (d.1 / vecLen d, d.2 / vecLen d)

private theorem vecLen_neg (d : Plane) : vecLen (-d) = vecLen d := by simp [vecLen]

private theorem unitChord_neg (d : Plane) : unitChord (-d) = -unitChord d := by
  ext <;> simp [unitChord, vecLen_neg, neg_div]

private theorem inward_cosine (v d : Plane) (k : ℝ) (hk : k ^ 2 = 1)
    (hv : 0 < vecLen v) (hd : 0 < vecLen d) (hs : 0 ≤ k * crossProd d v) :
    dotProd (frameDir v k 0) (unitChord d) = |crossProd v d| / (vecLen v * vecLen d) := by
  have habs : |k| = 1 := by rcases sq_eq_one_iff.mp hk with rfl | rfl <;> norm_num
  have hdet : k * crossProd d v = |crossProd v d| := by
    calc
      _ = |k * crossProd d v| := (abs_of_nonneg hs).symm
      _ = _ := by
        rw [abs_mul, habs, one_mul,
          show crossProd d v = -crossProd v d by unfold crossProd; ring, abs_neg]
  rw [← hdet]
  simp only [dotProd, frameDir, unitChord, Real.sin_zero, Real.cos_zero, mul_zero,
    zero_add, zero_sub, mul_one, crossProd]
  field_simp [hv.ne', hd.ne']
  ring

/-- The signed normal factors are nonnegative for an interior chord.
Multiplying their arclength density by the two speeds gives the chart density. -/
private theorem chordWeight_normal {D : Set Plane} (a b : ReflectingPatch D) {s t : ℝ}
    (hs : s ∈ a.domain) (ht : t ∈ b.domain) (h : clearChord D (a.point s) (b.point t)) :
    let d := b.point t - a.point s
    chordWeight (a.tangent s) (b.tangent t) d =
      a.speed s * b.speed t *
        (dotProd (frameDir (a.tangent s) a.sign 0) (unitChord d) *
          dotProd (frameDir (b.tangent t) b.sign 0) (-unitChord d) / (2 * vecLen d)) := by
  intro d
  have hd : 0 < vecLen d := vecLen_pos (sub_ne_zero.mpr h.1)
  have hd' : 0 < vecLen (-d) := by rwa [vecLen_neg]
  have hb : 0 ≤ b.sign * crossProd (-d) (b.tangent t) := by
    simpa only [d, neg_sub] using b.inward t ht _ (clearChord_symm h)
  rw [inward_cosine _ _ _ a.sign_sq (a.speed_pos hs) hd (a.inward s hs _ h),
    ← unitChord_neg, inward_cosine _ _ _ b.sign_sq (b.speed_pos ht) hd' hb, vecLen_neg,
    show crossProd (b.tangent t) (-d) = -crossProd (b.tangent t) d by
      unfold crossProd; simp; ring,
    abs_neg, chordWeight, abs_mul]
  have ha0 : vecLen (a.tangent s) ≠ 0 := (a.speed_pos hs).ne'
  have hb0 : vecLen (b.tangent t) ≠ 0 := (b.speed_pos ht).ne'
  unfold FlightArc.speed
  field_simp [ha0, hb0, hd.ne']

namespace TwoWallChannel
variable (C : TwoWallChannel)

abbrev Regular := ⋃ i, C.patchSet i

theorem regular_meas : MeasurableSet C.Regular := MeasurableSet.iUnion C.patchSet_meas

/-- At a regular point this is the physical unit launch direction at angle zero. -/
def inwardNormal (z : C.State) : Plane := graphDirection C.A C.lower C.upper (z, 0)

open Classical in
/-- Density of finite flights per unit arclength at both ends, set to zero off
distinct regular pairs whose open chord lies in the channel. -/
def normalDensity (p : C.State × C.State) : ℝ≥0∞ :=
  if p.1 ∈ C.Regular ∧ p.2 ∈ C.Regular ∧ clearChord C.D p.1.val p.2.val then
    let d := p.2.val - p.1.val
    ENNReal.ofReal (dotProd (C.inwardNormal p.1) (unitChord d) *
      dotProd (C.inwardNormal p.2) (-unitChord d) / (2 * vecLen d))
  else 0

theorem measurable_normalDensity : Measurable C.normalDensity := by
  have hn : Measurable C.inwardNormal :=
    (measurable_graphDirection C.upperMeas).comp (measurable_id.prodMk measurable_const)
  have h₁ : Measurable (fun p : C.State × C.State ↦ p.1.val) :=
    measurable_subtypeVal.comp measurable_fst
  have h₂ : Measurable (fun p : C.State × C.State ↦ p.2.val) :=
    measurable_subtypeVal.comp measurable_snd
  unfold normalDensity
  apply Measurable.ite ((measurable_fst C.regular_meas).inter ((measurable_snd C.regular_meas).inter
    ((h₁.prodMk h₂) (measurableSet_clearChord C.geometry.open_channel)))) _ measurable_const
  unfold dotProd unitChord vecLen
  fun_prop

theorem normalDensity_swap (z w : C.State) :
    C.normalDensity (w, z) = C.normalDensity (z, w) := by
  classical
  have vis : clearChord C.D w.val z.val ↔ clearChord C.D z.val w.val :=
    ⟨clearChord_symm, clearChord_symm⟩
  have hreg : (w ∈ C.Regular ∧ z ∈ C.Regular ∧ clearChord C.D z.val w.val) ↔
      (z ∈ C.Regular ∧ w ∈ C.Regular ∧ clearChord C.D z.val w.val) := and_left_comm
  simp only [normalDensity, vis, hreg]
  split
  · rw [← neg_sub w.val z.val, unitChord_neg, vecLen_neg, neg_neg, mul_comm]
  · rfl

theorem patchInteraction_eq_normalDensity (i j : Face) {s t : ℝ}
    (hs : s ∈ (C.patch i).domain) (ht : t ∈ (C.patch j).domain) :
    patchInteraction (C.patch i) (C.patch j) s t =
      ENNReal.ofReal ((C.patch i).speed s) * ENNReal.ofReal ((C.patch j).speed t) *
        C.normalDensity (C.node i s, C.node j t) := by
  classical
  have reg (k : Face) {x : ℝ} (hx : x ∈ (C.patch k).domain) : C.node k x ∈ C.Regular :=
    mem_iUnion.2 ⟨k, x, hx, rfl⟩
  simp only [patchInteraction, normalDensity, reg i hs, reg j ht, true_and, C.node_val i hs,
    C.node_val j ht, inwardNormal, C.patch_direction i hs, C.patch_direction j ht]
  split
  · rename_i h
    rw [chordWeight_normal _ _ hs ht h, ENNReal.ofReal_mul (mul_pos
      ((C.patch i).speed_pos hs) ((C.patch j).speed_pos ht)).le,
      ENNReal.ofReal_mul ((C.patch i).speed_pos hs).le]
  · simp

end TwoWallChannel
end
end LambertianBilliards

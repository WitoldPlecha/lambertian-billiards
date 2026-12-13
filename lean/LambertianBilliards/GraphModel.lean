module

public import LambertianBilliards.GraphKernel
public import LambertianBilliards.WidthConsequences
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-! Geometry at the finite end of the two-wall channel in Theorem 1. -/

@[expose] public section

open Set Real Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace LambertianBilliards

/-- Real-valued walls are used only to the right of A. Bounded variation on each
initial finite band expresses finite graph length up to A. -/
structure GraphChannelHypotheses (A : ℝ) (l u : ℝ → ℝ) : Prop where
  ordered : ∀ x > A, l x < u x
  localLower : LocallyLipschitzOn (Ioi A) l
  localUpper : LocallyLipschitzOn (Ioi A) u
  variationLower : ∀ b > A, BoundedVariationOn l (Ioc A b)
  variationUpper : ∀ b > A, BoundedVariationOn u (Ioc A b)
  tail : ∃ a > A, ∃ M : ℝ≥0, LipschitzOnWith M l (Ici a) ∧ LipschitzOnWith M u (Ici a)

theorem GraphChannelHypotheses.open_channel {A : ℝ} {l u : ℝ → ℝ}
    (H : GraphChannelHypotheses A l u) :
    IsOpen (graphChannel A l u) :=
  isOpen_graphChannel (fun _ hx ↦ H.localLower.continuousOn.continuousAt (Ioi_mem_nhds hx))
    (fun _ hx ↦ H.localUpper.continuousOn.continuousAt (Ioi_mem_nhds hx))

/-- The auxiliary measurability of real-line representatives imposes no condition
on the original walls, which are specified only on the open half-line. -/
theorem GraphChannelHypotheses.measurable_representatives {A : ℝ} {l u : ℝ → ℝ}
    (H : GraphChannelHypotheses A l u) :
    ∃ l' u' : ℝ → ℝ, Measurable l' ∧ Measurable u' ∧ EqOn l' l (Ioi A) ∧
      EqOn u' u (Ioi A) ∧ graphChannel A l' u' = graphChannel A l u := by
  classical
  let extend (f : ℝ → ℝ) := (Ioi A).piecewise f (fun _ ↦ 0)
  have same (f : ℝ → ℝ) : EqOn (extend f) f (Ioi A) := by
    intro x hx
    simp [extend, hx]
  have hm {f : ℝ → ℝ} (hc : ContinuousOn f (Ioi A)) : Measurable (extend f) :=
    hc.measurable_piecewise continuousOn_const measurableSet_Ioi
  refine ⟨extend l, extend u, hm H.localLower.continuousOn, hm H.localUpper.continuousOn,
    same l, same u, ?_⟩
  ext p
  by_cases hx : A < p.1
  · simp [graphChannel, same l hx, same u hx]
  · simp [graphChannel, hx]


theorem tendsto_rightLimit_at_face {A b : ℝ} {f : ℝ → ℝ} (hb : A < b)
    (hf : BoundedVariationOn f (Ioc A b)) : Tendsto f (𝓝[>] A) (𝓝 (Function.rightLim f A)) := by
  obtain ⟨c, hc⟩ := hf.exists_tendsto_right A
  rw [show Ioc A b ∩ Ioi A = Iic b ∩ Ioi A by ext x; simp [Ioc, and_comm],
    nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hb))] at hc
  exact tendsto_rightLim_of_tendsto ⟨c, hc⟩

/-- The entire finite face is identified, including a face reduced to a single point. -/
theorem GraphChannelHypotheses.left_face {A y : ℝ} {l u : ℝ → ℝ}
    (H : GraphChannelHypotheses A l u) :
    (A, y) ∈ frontier (graphChannel A l u) ↔
      y ∈ Icc (Function.rightLim l A) (Function.rightLim u A) := by
  let L := Function.rightLim l A
  let U := Function.rightLim u A
  have hb : A < A + 1 := lt_add_of_pos_right _ zero_lt_one
  have hL := tendsto_rightLimit_at_face hb (H.variationLower _ hb)
  have hU := tendsto_rightLimit_at_face hb (H.variationUpper _ hb)
  have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[>] A) (𝓝 A) := nhdsWithin_le_nhds
  have hgt : ∀ᶠ x in 𝓝[>] A, x ∈ Ioi A := self_mem_nhdsWithin
  have hLU : L ≤ U := le_of_tendsto_of_tendsto hL hU (hgt.mono fun x hx ↦ (H.ordered x hx).le)
  have front (t : ℝ) (hc : (A, t) ∈ closure (graphChannel A l u)) :
      (A, t) ∈ frontier (graphChannel A l u) :=
    ⟨hc, by rw [H.open_channel.interior_eq]; exact fun h ↦ lt_irrefl A h.1⟩
  constructor
  · intro h
    obtain ⟨p, hp, ht⟩ := mem_closure_iff_seq_limit.1 h.1
    have hpX := (continuous_fst.tendsto (A, y)).comp ht
    have hpY := (continuous_snd.tendsto (A, y)).comp ht
    have hx : Tendsto (fun n ↦ (p n).1) atTop (𝓝[>] A) :=
      tendsto_nhdsWithin_iff.2 ⟨hpX, Eventually.of_forall fun n ↦ (hp n).1⟩
    exact ⟨le_of_tendsto_of_tendsto' (hL.comp hx) hpY (fun n ↦ (hp n).2.1.le),
      le_of_tendsto_of_tendsto' hpY (hU.comp hx) (fun n ↦ (hp n).2.2.le)⟩
  · intro hy
    rcases hLU.eq_or_lt with h | h
    · have hy' : y = L := le_antisymm (hy.2.trans h.ge) hy.1
      have hmid := (hL.add hU).div_const 2
      change Tendsto (fun x ↦ (l x + u x) / 2) (𝓝[>] A) (𝓝 ((L + U) / 2)) at hmid
      rw [show (L + U) / 2 = y by linarith] at hmid
      apply front _ (mem_closure_of_tendsto (hid.prodMk_nhds hmid) ?_)
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hh := H.ordered x hx
      exact ⟨hx, by dsimp; linarith, by dsimp; linarith⟩
    · have hsub : Ioo L U ⊆ (fun t ↦ (A, t)) ⁻¹' frontier (graphChannel A l u) := by
        intro t ht
        apply front _ (mem_closure_of_tendsto (hid.prodMk_nhds (tendsto_const_nhds (x := t))) ?_)
        filter_upwards [self_mem_nhdsWithin, hL.eventually (gt_mem_nhds ht.1),
          hU.eventually (lt_mem_nhds ht.2)] with x hx hxL hxU
        exact ⟨hx, hxL, hxU⟩
      have hh := closure_minimal hsub
        (isClosed_frontier.preimage (continuous_const.prodMk continuous_id))
      rw [closure_Ioo h.ne] at hh
      exact hh hy

/-- In the recurrent regime all regular upper- or lower-wall cosine rows have mass one.
At a corner the same mass assertion requires an admissible initial law. -/
theorem graphFiniteKernel_side_mass_one {A x : ℝ} {l u : ℝ → ℝ} (H : GraphChannelHypotheses A l u)
    (hl : Measurable l) (hu : Measurable u) (hx : A < x)
    (ht : ¬ FiniteWidthTest (halfWidth l u)) (z : Boundary (graphChannel A l u))
    (hz : (z.val = (x, u x) ∧ DifferentiableAt ℝ u x) ∨
      (z.val = (x, l x) ∧ DifferentiableAt ℝ l x)) :
    graphFiniteKernel H.open_channel hu z univ = 1 := by
  have hm : Measurable (halfWidth l u) := by unfold halfWidth; fun_prop
  obtain ⟨s, hs, hg⟩ := sublinear_sections_of_divergence hm
    ((eventually_gt_atTop A).mono fun t h ↦ half_pos (sub_pos.2 (H.ordered t h))) ht
  rw [graphFiniteKernel,finiteFlightKernel_mass]
  change lambertAngleLaw _ = 1
  apply (mem_ae_iff_prob_eq_one (measurable_prodMk_left
    (measurableSet_finiteLaunches H.open_channel (measurable_graphDirection hu)))).1
  rcases hz with ⟨hz,hd⟩ | ⟨hz,hd⟩
  · have hfr := graphDirection_at_upper hu hx hz
    have hf := ae_graph_upper_flight_pos hx (H.ordered x hx)
      (H.localLower.continuousOn.continuousAt (Ioi_mem_nhds hx)) hd
    have hn := ae_no_terminal_from_frame (A := A) hs hg (x,u x) (1,deriv u x) (k := 1) (by norm_num)
      (vecLen_pos (by simp))
    filter_upwards [hf,hn] with θ hp hne
    change exitLength _ (z.val,graphDirection A l u (z,θ)) ∈ Ioo 0 ⊤
    rw [hfr,hz]; exact ⟨hp,lt_top_iff_ne_top.2 hne⟩
  · have hfr := graphDirection_at_lower hl hx (H.ordered x hx) hz
    have hf := ae_graph_lower_flight_pos hx (H.ordered x hx)
      (H.localUpper.continuousOn.continuousAt (Ioi_mem_nhds hx)) hd
    have hn := ae_no_terminal_from_frame (A := A) hs hg (x,l x) (1,deriv l x) (k := -1)
      (by norm_num) (vecLen_pos (by simp))
    filter_upwards [hf,hn] with θ hp hne
    change exitLength _ (z.val,graphDirection A l u (z,θ)) ∈ Ioo 0 ⊤
    rw [hfr,hz]; exact ⟨hp,lt_top_iff_ne_top.2 hne⟩

/-- A ray with a positive horizontal component enters at every interior face height,
even when the derivatives of the two graphs are unbounded near the face. -/
theorem GraphChannelHypotheses.face_inward {A y : ℝ} {l u : ℝ → ℝ}
    (H : GraphChannelHypotheses A l u)
    (hy : y ∈ Ioo (Function.rightLim l A) (Function.rightLim u A))
    {v : Plane} (hv : 0 < v.1) : 0 < exitLength (graphChannel A l u) ((A, y), v) := by
  have hb : A < A + 1 := lt_add_of_pos_right _ zero_lt_one
  have hx : Tendsto (fun t : ℝ ↦ A + t * v.1) (𝓝[>] 0) (𝓝[>] A) := by
    apply tendsto_nhdsWithin_iff.2
    constructor
    · have h : ContinuousAt (fun t : ℝ ↦ A + t * v.1) 0 := by fun_prop
      simpa using h.continuousWithinAt.tendsto (s := Ioi 0)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact lt_add_of_pos_right _ (mul_pos ht hv)
  have hY : Tendsto (fun t : ℝ ↦ y + t * v.2) (𝓝[>] 0) (𝓝 y) := by
    have h : ContinuousAt (fun t : ℝ ↦ y + t * v.2) 0 := by fun_prop
    simpa using h.continuousWithinAt.tendsto (s := Ioi 0)
  have hL := (tendsto_rightLimit_at_face hb (H.variationLower _ hb)).comp hx
  have hU := (tendsto_rightLimit_at_face hb (H.variationUpper _ hb)).comp hx
  have hall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ray ((A, y), v) t ∈ graphChannel A l u := by
    filter_upwards [self_mem_nhdsWithin, hL.eventually_lt hY hy.1, hY.eventually_lt hU hy.2]
      with t ht hlo hup
    exact ⟨lt_add_of_pos_right _ (mul_pos ht hv), hlo, hup⟩
  obtain ⟨r, hr, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hall
  exact exitLength_pos_of_inward hr hs

theorem graphFiniteKernel_face_mass_one {A y : ℝ} {l u : ℝ → ℝ}
    (H : GraphChannelHypotheses A l u) (hl : Measurable l) (hu : Measurable u)
    (hy : y ∈ Ioo (Function.rightLim l A) (Function.rightLim u A))
    (ht : ¬FiniteWidthTest (halfWidth l u)) (z : Boundary (graphChannel A l u))
    (hz : z.val = (A, y)) : graphFiniteKernel H.open_channel hu z univ = 1 := by
  have hm : Measurable (halfWidth l u) := by unfold halfWidth; fun_prop
  obtain ⟨s, hs, hg⟩ := sublinear_sections_of_divergence hm
    ((eventually_gt_atTop A).mono fun t h ↦ half_pos (sub_pos.2 (H.ordered t h))) ht
  rw [graphFiniteKernel, finiteFlightKernel_mass]
  change lambertAngleLaw _ = 1
  apply (mem_ae_iff_prob_eq_one (measurable_prodMk_left
    (measurableSet_finiteLaunches H.open_channel (measurable_graphDirection hu)))).1
  have hn := ae_no_terminal_from_frame (A := A) hs hg (A, y) (0, 1) (k := 1)
    (by norm_num) (vecLen_pos (by simp))
  filter_upwards [ae_lambert_inward, hn] with θ hθ hend
  change exitLength _ (z.val, graphDirection A l u (z, θ)) ∈ Ioo 0 ⊤
  have hfr : graphDirection A l u (z, θ) = frameDir (0, 1) 1 θ := by
    simp [graphDirection, hz]
  rw [hfr, hz]
  refine ⟨H.face_inward hy ?_, lt_top_iff_ne_top.2 hend⟩
  simpa [frameDir, vecLen] using cos_pos_of_mem_Ioo hθ


end LambertianBilliards

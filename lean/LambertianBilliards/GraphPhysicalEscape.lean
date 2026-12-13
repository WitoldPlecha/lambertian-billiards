module

public import LambertianBilliards.GraphStoppedPath
public import LambertianBilliards.GraphTransience
public import Mathlib.Topology.Instances.EReal.Lemmas

/-! Physical-time escape: infinitely many finite collisions, or a final infinite ray. -/

@[expose] public section
open Set Real Filter MeasureTheory ProbabilityTheory Function
open scoped ENNReal Topology
namespace LambertianBilliards.TwoWallChannel
noncomputable section
variable (C : TwoWallChannel)

def recordedPoint : FlightState C.D → Plane
  | .inl z => z.val
  | .inr (.inr pv) => pv.1
  | .inr (.inl _) => 0

/-- Whenever the next physical record stores a ray, its origin is the position in the
preceding record. This includes a terminal first launch and subsequent absorbing steps. -/
theorem ae_terminal_record_origin (z : C.State) (ν : Measure ℝ) :
    ∀ᵐ ω ∂C.physicalLaw z ν, ∀ (n : ℕ) (p v : Plane),
      ω (n + 1) = .inr (.inr (p, v)) → p = C.recordedPoint (ω n) := by
  classical
  let rays := (Sum.inr : FlightStop → FlightState C.D) ''
    ((Sum.inr : Plane × Plane → FlightStop) '' univ)
  let R := {s : FlightState C.D × FlightState C.D |
    s.2 ∉ rays ∨ C.recordedPoint s.2 = C.recordedPoint s.1}
  have hm : Measurable C.recordedPoint :=
    measurable_subtypeVal.sumElim (measurable_const.sumElim measurable_fst)
  have hrays : MeasurableSet rays := MeasurableSet.univ.inr_image.inr_image
  have hR : MeasurableSet R := (measurable_snd hrays).compl.union
    (measurableSet_eq_fun (hm.comp measurable_snd) (hm.comp measurable_fst))
  have sample (dir : Boundary C.D × ℝ → Plane) (w : C.State) (θ : ℝ) :
      ((.inl w : FlightState C.D), flightSample C.geometry.open_channel dir (w, θ)) ∈ R := by
    simp only [R, Set.mem_ofPred_eq, flightSample]
    split
    · exact Or.inr rfl
    · split <;> exact Or.inl (by simp [rays])
  have hfirst : ∀ᵐ w ∂ν.map (C.firstStopped z), (Sum.inl z, w) ∈ R :=
    (ae_map_iff (C.firstStopped_meas z).aemeasurable ((measurable_const.prodMk measurable_id) hR)).2
      (ae_of_all _ fun θ ↦ sample _ z θ)
  have hrow (s : FlightState C.D) : ∀ᵐ t ∂C.Q s, (s, t) ∈ R := by
    rcases s with w | r
    · change ∀ᵐ t ∂launchKernel _ _ _ w, _
      rw [launchKernel_row _ (measurable_graphDirection C.upperMeas)]
      have hsample := measurable_flightSample C.geometry.open_channel
        (measurable_graphDirection C.upperMeas)
      apply (ae_map_iff (hsample.comp measurable_prodMk_left).aemeasurable
        ((measurable_const.prodMk measurable_id) hR)).2
      exact ae_of_all _ fun θ ↦ sample _ w θ
    · rw [show C.Q (.inr r) = Measure.dirac (.inr r) from rfl]
      exact (ae_dirac_iff ((measurable_const.prodMk measurable_id) hR)).2 (Or.inr rfl)
  have hall := withLaunch_ae_consecutive C.Q (ν.map (C.firstStopped z)) (.inl z) hR hfirst hrow
  filter_upwards [hall] with ω hω n p v he
  have hpair := hω n
  change ω (n + 1) ∉ rays ∨ C.recordedPoint (ω (n + 1)) = _ at hpair
  rw [he] at hpair
  exact hpair.resolve_left (fun hn ↦ hn ⟨_, ⟨(p, v), mem_univ _, rfl⟩, rfl⟩)

def hasRay (ω : ℕ → FlightState C.D) (n : ℕ) := ∃ pv : Plane × Plane, ω n = .inr (.inr pv)

open Classical in
/-- At the first terminal record the velocity is continued forever, starting at the
previous collision time. Otherwise the path interpolates its successive finite collisions. -/
def stoppedX (ω : ℕ → FlightState C.D) (t : ℝ) : ℝ :=
  let p := C.recordedPoint ∘ ω
  if h : ∃ n, C.hasRay ω n then
    let k := Nat.find h
    let pv := (Nat.find_spec h).choose
    let T := collisionTime p (k-1)
    if t < T then physicalX p t else (ray pv (t-T)).1
  else physicalX p t

theorem physicalLaw_start (z : C.State) (ν : Measure ℝ) :
    ∀ᵐ ω ∂C.physicalLaw z ν, ω 0 = .inl z := by
  have hm : MeasurableSet {w : FlightState C.D | w = .inl z} := by
    rw [show {w : FlightState C.D | w = .inl z} = Sum.inl '' {z} by simp]; exact (measurableSet_singleton z).inl_image
  apply (ae_map_iff (withLaunch_meas (.inl z : FlightState C.D)).aemeasurable
    (measurable_pi_apply (0 : ℕ) hm)).2
  exact ae_of_all _ fun _ ↦ rfl

def InfiniteCollisionEscape (ω : ℕ → FlightState C.D) : Prop :=
  ∃ w : ℕ → C.State, (∀ n, ω n = .inl (w n)) ∧ Tendsto (fun n ↦ (w n).val.1) atTop atTop ∧
    Tendsto (collisionTime (fun n ↦ (w n).val)) atTop atTop

def FinalRayEscape (ω : ℕ → FlightState C.D) : Prop :=
  ∃ k : ℕ, ∃ pv : Plane × Plane, ω k = .inr (.inr pv) ∧ 0 < pv.2.1 ∧
    ∀ᶠ t in atTop, C.stoppedX ω t = (ray pv (t - collisionTime (C.recordedPoint ∘ ω) (k-1))).1

theorem FinalRayEscape.tendsto {C : TwoWallChannel} {ω : ℕ → FlightState C.D}
    (hr : C.FinalRayEscape ω) : Tendsto (C.stoppedX ω) atTop atTop := by
  obtain ⟨k, pv, _, hp, hlate⟩ := hr
  let T := collisionTime (C.recordedPoint ∘ ω) (k-1)
  have ht : Tendsto (fun t : ℝ ↦ t - T) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  have h : Tendsto (fun t : ℝ ↦ (ray pv (t-T)).1) atTop atTop :=
    tendsto_const_nhds.add_atTop (ht.atTop_mul_const hp)
  exact h.congr' (hlate.mono fun _ he ↦ he.symm)

private theorem from_live_hits (ω : ℕ → FlightState C.D)
    (hl : ∀ n, ∃ w : C.State, ω n = .inl w)
    (hB : ∀ k : ℕ, {n | ω n ∈ Sum.inl '' {z : C.State | z.val.1 ≤ (k:ℝ)}}.Finite) :
    C.InfiniteCollisionEscape ω ∧ Tendsto (C.stoppedX ω) atTop atTop := by
  choose w hw using hl
  have hx : Tendsto (fun n ↦ (w n).val.1) atTop atTop := by
    apply tendsto_atTop.2; intro R
    obtain ⟨k,hk⟩ := exists_nat_ge R
    have hn := (hB k).eventually_cofinite_notMem
    rw [Nat.cofinite_eq_atTop] at hn
    filter_upwards [hn] with n hn
    apply hk.trans; apply le_of_not_ge; intro hh
    exact hn ⟨w n,hh,(hw n).symm⟩
  let p := fun n ↦ (w n).val
  have ht : Tendsto (collisionTime p) atTop atTop := collisionTime_tendsto _ (fun R ↦ (hx.eventually_ge_atTop R).exists)
  refine ⟨⟨w,hw,hx,ht⟩,?_⟩
  have hn : ¬∃ n, C.hasRay ω n := by rintro ⟨n,v,hv⟩; rw [hw n] at hv; contradiction
  have he : C.recordedPoint ∘ ω = p := funext fun n ↦ by simp [Function.comp,hw,recordedPoint,p]
  have hh : C.stoppedX ω = physicalX p := by funext t; simp [stoppedX,hn,he]
  rw [hh]
  exact escape_in_physical_time ht (fun n t hl hr ↦ (physicalX_between p hl hr).1) hx

theorem physical_escape_of_finite_band_visits (z : C.State) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hac : ν ≪ volume)
    (hin : ∀ᵐ θ ∂ν, 0 < exitLength C.D (z.val,angleVector θ))
    (hB : ∀ k : ℕ, ∀ᵐ ω ∂C.physicalLaw z ν,
      {n | ω n ∈ Sum.inl '' {w : C.State | w.val.1 ≤ (k:ℝ)}}.Finite) :
    ∀ᵐ ω ∂C.physicalLaw z ν, Tendsto (C.stoppedX ω) atTop atTop ∧
      (C.FinalRayEscape ω ∨ C.InfiniteCollisionEscape ω) := by
  let V := {pv : Plane × Plane | 0 < pv.2.1}
  have hm : MeasurableSet V := measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)
  have h1 := C.correct_after_launch z hac hin hm (ae_of_all _ fun θ h ↦
    terminalRay_right (angleVector_ne_zero θ) h) (fun w _ ↦ by
      obtain ⟨v,k,hk,hv,he⟩ := C.direction_frame w
      apply ae_of_all; intro θ hh
      apply terminalRay_right (v := graphDirection C.A C.lower C.upper (w,θ)) _ hh
      rw [he]; intro h
      have hn := frameDir_sq hk hv θ
      rw [h] at hn; norm_num at hn)
  filter_upwards [C.physicalLaw_start z ν, h1, ae_all_iff.2 hB,
    C.ae_terminal_record_origin z ν] with ω hzero hgood hb horigin
  classical
  by_cases h : ∃ n, C.hasRay ω n
  · let k := Nat.find h
    let pv := (Nat.find_spec h).choose
    have he : ω k = .inr (.inr pv) := (Nat.find_spec h).choose_spec
    have hlaunch : pv.1 = C.recordedPoint (ω (k - 1)) ∧ 0 < pv.2.1 := by
      cases hk : k with
      | zero => rw [hk,hzero] at he; contradiction
      | succ n =>
        have hrecord : ω (n + 1) = .inr (.inr pv) := hk ▸ he
        have hg := hgood n
        rw [hrecord] at hg
        exact ⟨horigin n pv.1 pv.2 hrecord, (C.allowed_ray ..).1 hg⟩
    let p := C.recordedPoint (ω (k - 1))
    have hstored : (p, pv.2) = pv := Prod.ext hlaunch.1.symm rfl
    let T := collisionTime (C.recordedPoint ∘ ω) (k-1)
    have honRay (t : ℝ) (ht : T ≤ t) : C.stoppedX ω t = (ray (p, pv.2) (t - T)).1 := by
      rw [hstored]
      simp only [stoppedX,dite_eq_left h]; exact ite_eq_right (not_lt.2 ht)
    have hfinal : C.FinalRayEscape ω := ⟨k, (p, pv.2), hstored.symm ▸ he, hlaunch.2,
      (eventually_ge_atTop T).mono fun t ht ↦ honRay t ht⟩
    exact ⟨hfinal.tendsto, Or.inl hfinal⟩
  · have hl (n : ℕ) : ∃ w : C.State, ω n = .inl w := by
      cases n with
      | zero => exact ⟨_,hzero⟩
      | succ n =>
        have hg := hgood n
        rcases he : ω (n+1) with w|r
        · exact ⟨_,rfl⟩
        · rcases r with ⟨⟩|pv
          · rw [he] at hg; exact (C.allowed_zero _ _ hg).elim
          · exact (h ⟨_,pv,he⟩).elim
    obtain ⟨he,ht⟩ := C.from_live_hits ω hl hb
    exact ⟨ht,Or.inr he⟩

theorem physical_escape_of_capacity (hc : C.HasEscapeCapacity) (z : C.State) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hac : ν ≪ volume)
    (hin : ∀ᵐ θ ∂ν, 0 < exitLength C.D (z.val,angleVector θ)) :
    ∀ᵐ ω ∂C.physicalLaw z ν, Tendsto (C.stoppedX ω) atTop atTop ∧
      (C.FinalRayEscape ω ∨ C.InfiniteCollisionEscape ω) :=
  C.physical_escape_of_finite_band_visits z hac hin fun k ↦ C.visits_finite hc z hac
    (measurableSet_le (measurable_fst.comp measurable_subtypeVal) measurable_const) (C.band_finite (k:ℝ))

theorem physical_escape (ht : FiniteWidthResistance C.width) (z : C.State) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hac : ν ≪ volume) (hin : ∀ᵐ θ ∂ν, 0 < exitLength C.D (z.val,angleVector θ)) :
    ∀ᵐ ω ∂C.physicalLaw z ν, Tendsto (C.stoppedX ω) atTop atTop ∧
      (C.FinalRayEscape ω ∨ C.InfiniteCollisionEscape ω) :=
  C.physical_escape_of_capacity (C.capacity_of_finite_resistance ht) z hac hin

/-- Sublinear sections exclude a terminal flight from an admissible launch. -/
theorem ae_no_final_ray_of_sublinear_sections
    {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) (hw : Tendsto (fun n ↦ C.width (s n)/s n) atTop (𝓝 0))
    (z : C.State) {ν : Measure ℝ} [IsProbabilityMeasure ν] (hac : ν ≪ volume)
    (hin : ∀ᵐ θ ∂ν, 0 < exitLength C.D (z.val,angleVector θ)) :
    ∀ᵐ ω ∂C.physicalLaw z ν, ¬ C.FinalRayEscape ω := by
  have h₁ : ∀ᵐ θ ∂ν, exitLength C.D (z.val,angleVector θ) ≠ ⊤ := by
    apply hac.ae_le
    change ∀ᵐ θ : ℝ ∂volume, exitLength (graphChannel C.A C.lower C.upper) (z.val,angleVector θ) ≠ ⊤
    simpa only [zero_add] using ae_flightLength_ne_top_of_subsequence (A := C.A) hs hw z.val 0 volume
  have hgood := C.correct_after_launch z hac hin (V := ∅) MeasurableSet.empty
    (h₁.mono fun θ h hh ↦ False.elim (h hh)) (fun w _ ↦ by
      obtain ⟨v,k,hk,hv,he⟩ := C.direction_frame w
      filter_upwards [ae_no_terminal_from_frame (A := C.A) hs hw w.val v hk hv] with θ hn hh
      exact (hn (by simpa [flightLength,he] using hh)).elim)
  filter_upwards [C.physicalLaw_start z ν, hgood] with ω hz hg
  rintro ⟨k,pv,hk,_⟩
  cases k with
  | zero => rw [hz] at hk; contradiction
  | succ n => have hh := hg n; rw [hk] at hh; exact (C.allowed_ray ..).1 hh

theorem infinite_collisions_of_sublinear_sections (hc : C.HasEscapeCapacity)
    {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) (hw : Tendsto (fun n ↦ C.width (s n)/s n) atTop (𝓝 0))
    (z : C.State) {ν : Measure ℝ} [IsProbabilityMeasure ν] (hac : ν ≪ volume)
    (hin : ∀ᵐ θ ∂ν, 0 < exitLength C.D (z.val,angleVector θ)) :
    ∀ᵐ ω ∂C.physicalLaw z ν, C.InfiniteCollisionEscape ω ∧ Tendsto (C.stoppedX ω) atTop atTop := by
  filter_upwards [C.physical_escape_of_capacity hc z hac hin,
    C.ae_no_final_ray_of_sublinear_sections hs hw z hac hin] with ω he hn
  exact ⟨he.2.resolve_left hn, he.1⟩


/-- The geometric liminf condition is equivalent to having sublinear sections
arbitrarily far along the channel. -/
theorem width_liminf_zero_iff_sublinear_sections :
    liminf (fun x : ℝ ↦ ((C.width x / x : ℝ) : EReal)) atTop = 0 ↔
      ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧ Tendsto (fun n ↦ C.width (s n) / s n) atTop (𝓝 0) := by
  let r := fun x : ℝ ↦ ((C.width x / x : ℝ) : EReal)
  constructor
  · intro h
    obtain ⟨s, ht, hs⟩ := exists_seq_tendsto_liminf (f := atTop) (u := r)
    change liminf r atTop = 0 at h
    rw [h] at ht
    exact ⟨s, hs, EReal.tendsto_coe.1 ht⟩
  · rintro ⟨s, hs, hw⟩
    have ht : Tendsto (r ∘ s) atTop (𝓝 0) := EReal.tendsto_coe.2 hw
    apply le_antisymm ((hs.liminf_le_liminf_comp (u := r)).trans_eq ht.liminf_eq)
    apply le_liminf_of_le (by isBoundedDefault)
    filter_upwards [eventually_gt_atTop C.A, eventually_gt_atTop (0 : ℝ)] with x hx hx0
    exact EReal.coe_nonneg.2 (div_nonneg (half_pos (sub_pos.2 (C.geometry.ordered x hx))).le hx0.le)

/-- The infinite-collision alternative in Theorem 1(ii), in its liminf formulation. -/
theorem infinite_collisions_of_width_liminf_zero (hJ : FiniteWidthResistance C.width)
    (h : liminf (fun x : ℝ ↦ ((C.width x / x : ℝ) : EReal)) atTop = 0)
    (z : C.State) {ν : Measure ℝ} [IsProbabilityMeasure ν] (hac : ν ≪ volume)
    (hin : ∀ᵐ θ ∂ν, 0 < exitLength C.D (z.val, angleVector θ)) :
    ∀ᵐ ω ∂C.physicalLaw z ν, C.InfiniteCollisionEscape ω ∧ Tendsto (C.stoppedX ω) atTop atTop := by
  obtain ⟨s, hs, hw⟩ := C.width_liminf_zero_iff_sublinear_sections.1 h
  exact C.infinite_collisions_of_sublinear_sections (C.capacity_of_finite_resistance hJ) hs hw z hac hin

/-- A uniform probability of leaving the live tail rules out a trajectory which stays
in that tail forever after an arbitrary finite time. -/
theorem eventually_exits_tail (D : Set (FlightState C.D)) (hD : MeasurableSet D)
    {q : ℝ≥0∞} (hq : q < 1) (hrow : ∀ w ∈ D, C.Q w D ≤ q) (z : C.State) (ν : Measure ℝ) :
    ∀ᵐ ω ∂C.physicalLaw z ν, ∀ m, ∃ n ≥ m, ω n ∉ D := by
  have hn (w : FlightState C.D) : survivalForever C.Q D w = 0 := by
    rw [survivalForever_eq_probability _ _ hD]
    exact measure_eq_zero_iff_ae_notMem.2 ((ae_leaves C.Q w hD hq hrow).mono
      fun ω h ha ↦ by obtain ⟨i,hi⟩ := h; exact hi (ha i))
  let E := {ω : ℕ → FlightState C.D | ∀ m, ∃ n ≥ m, ω n ∉ D}
  have em : MeasurableSet E := by
    rw [show E = ⋂ m : ℕ, ⋃ n : {n : ℕ // m ≤ n}, (fun ω ↦ ω n.val) ⁻¹' Dᶜ by ext; simp [E]]
    exact .iInter fun m ↦ .iUnion fun n ↦ measurable_pi_apply _ hD.compl
  apply (ae_map_iff (withLaunch_meas (.inl z : FlightState C.D)).aemeasurable em).2
  have hh := afterFirst_ae C.Q (ν.map (C.firstStopped z)) em (fun w ↦
    ae_frequently_visits C.Q Dᶜ hD.compl (by simpa only [compl_compl] using hn) w)
  filter_upwards [hh] with ω h m
  obtain ⟨n,hn,he⟩ := h m; exact ⟨n+1,by omega,he⟩

theorem final_ray_of_uniform_loss (hc : C.HasEscapeCapacity) {a : ℝ} {q : ℝ≥0∞}
    (hq : q < 1) (hloss : ∀ w ∈ C.Regular, a ≤ w.val.1 → C.P w univ ≤ q)
    (z : C.State) {ν : Measure ℝ} [IsProbabilityMeasure ν] (hac : ν ≪ volume)
    (hin : ∀ᵐ θ ∂ν, 0 < exitLength C.D (z.val,angleVector θ)) :
    ∀ᵐ ω ∂C.physicalLaw z ν, C.FinalRayEscape ω := by
  let B := C.Regular ∩ {w : C.State | a ≤ w.val.1}
  let D := (Sum.inl : C.State → FlightState C.D) '' B
  have bm : MeasurableSet B := C.regular_meas.inter (measurableSet_le measurable_const
    (measurable_fst.comp measurable_subtypeVal))
  have hrow (w : FlightState C.D) (hw : w ∈ D) : C.Q w D ≤ q := by
    obtain ⟨w,hw,rfl⟩ := hw
    rw [C.Q_live w _ bm]; exact (measure_mono (subset_univ _)).trans (hloss w hw.1 hw.2)
  have hnull : C.length C.Regularᶜ = 0 := ae_iff.1 C.ae_regular
  have hbad := C.visits_finite hc z hac C.regular_meas.compl (hnull ▸ ENNReal.zero_ne_top)
  filter_upwards [C.eventually_exits_tail D bm.inl_image hq hrow z ν,hbad,
    C.physical_escape_of_capacity hc z hac hin] with ω notStay bad esc
  apply esc.2.resolve_right
  rintro ⟨w,hw,hx,_⟩
  have hr := bad.eventually_cofinite_notMem
  rw [Nat.cofinite_eq_atTop] at hr
  have hall : ∀ᶠ n in atTop, ω n ∈ D := by
    filter_upwards [hr,hx.eventually_ge_atTop a] with n hn ha
    refine ⟨w n,⟨?_,ha⟩,(hw n).symm⟩
    by_contra hh; exact hn ⟨w n,hh,(hw n).symm⟩
  obtain ⟨m,hm⟩ := eventually_atTop.1 hall
  obtain ⟨n,hn,hd⟩ := notStay m
  exact hd (hm n hn)

end
end LambertianBilliards.TwoWallChannel

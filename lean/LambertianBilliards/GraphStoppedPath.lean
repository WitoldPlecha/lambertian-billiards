module

public import LambertianBilliards.GraphTransience
public import LambertianBilliards.GraphFirstLaunch
public import LambertianBilliards.StoppedOccupation
public import LambertianBilliards.PhysicalTime

/-! The physical first launch and subsequent stopped Lambertian chain for two independent walls. -/

@[expose] public section
open Set Real Filter MeasureTheory ProbabilityTheory Function
open scoped ENNReal Topology
namespace LambertianBilliards.TwoWallChannel
noncomputable section
variable (C : TwoWallChannel)

abbrev Q := stoppedFlightKernel C.geometry.open_channel (graphDirection C.A C.lower C.upper)
  (Kernel.const _ lambertAngleLaw)

instance : IsMarkovKernel C.Q := stoppedFlightKernel_markov C.geometry.open_channel
  (measurable_graphDirection C.upperMeas) _

theorem Q_live (z : C.State) (B : Set C.State) (hB : MeasurableSet B) :
    C.Q (.inl z) (Sum.inl '' B) = C.P z B :=
  stoppedFlightKernel_live C.geometry.open_channel (measurable_graphDirection C.upperMeas) _ z hB

def firstStopped (z : C.State) (θ : ℝ) : FlightState C.D :=
  flightSample C.geometry.open_channel (fun p ↦ angleVector p.2) (z,θ)

theorem firstStopped_meas (z : C.State) : Measurable (C.firstStopped z) :=
  (measurable_flightSample C.geometry.open_channel
    ((measurable_cos.prodMk measurable_sin).comp measurable_snd)).comp measurable_prodMk_left

/-- Collision zero is the prescribed boundary point. The first random step uses the
given polar-angle law; subsequent live steps use the cosine law. -/
def physicalLaw (z : C.State) (ν : Measure ℝ) : Measure (ℕ → FlightState C.D) :=
  (afterFirst C.Q (ν.map (C.firstStopped z))).map (withLaunch (.inl z))

instance (z : C.State) (ν : Measure ℝ) [IsProbabilityMeasure ν] : IsProbabilityMeasure (C.physicalLaw z ν) := by
  unfold physicalLaw; infer_instance

theorem first_avoids_null {B : Set C.State} (hm : MeasurableSet B) (hn : C.length B = 0)
    (z : C.State) {ν : Measure ℝ} (hac : ν ≪ volume) :
    ∀ᵐ θ ∂ν, C.firstStopped z θ ∉ Sum.inl '' B := by
  filter_upwards [ae_polar_finite_endpoint_avoids_null (D := C.D) z.val (C.null_target_hausdorff hm hn) hac]
    with θ hh ht
  obtain ⟨w,hw,he⟩ := ht
  let d := exitLength C.D (z.val,angleVector θ)
  change Sum.inl w = (if d = ⊤ then Sum.inr _ else if 0 < d then Sum.inl _ else Sum.inr _) at he
  split at he
  · contradiction
  · rename_i hf
    split at he
    · rename_i hp
      exact hh ⟨hp,lt_top_iff_ne_top.2 hf⟩ ⟨w,hw,congrArg Subtype.val (Sum.inl.inj he)⟩
    · contradiction

/-- Almost surely finitely many visits to each fixed finite-arclength B, including after
a first launch from a corner, a tip, or a regular point. -/
theorem visits_finite (hc : C.HasEscapeCapacity) (z : C.State) {ν : Measure ℝ} (hac : ν ≪ volume)
    {B : Set C.State} (hB : MeasurableSet B) (hf : C.length B ≠ ⊤) :
    ∀ᵐ ω ∂C.physicalLaw z ν, {n | ω n ∈ Sum.inl '' B}.Finite := by
  let b := B.indicator (fun _ ↦ (1 : ℝ≥0∞))
  let F := greenPotential C.P b
  have fm : Measurable F := green_meas C.P (measurable_const.indicator hB)
  let E := {z : C.State | F z = ⊤}
  have em : MeasurableSet E := measurableSet_eq_fun fm measurable_const
  have en : C.length E = 0 := measure_eq_zero_iff_ae_notMem.2
    ((C.occupation_finite hc hB hf).mono fun _ h ↦ h.ne)
  let ρ := ν.map (C.firstStopped z)
  have hstart : ∀ᵐ w ∂ρ, w ∉ Sum.inl '' E :=
    (ae_map_iff (C.firstStopped_meas z).aemeasurable em.inl_image.compl).2 (C.first_avoids_null em en z hac)
  have hm := finite_visits_meas (S := FlightState C.D) hB.inl_image
  have hpath : ∀ᵐ ω ∂afterFirst C.Q ρ, {n | ω n ∈ Sum.inl '' B}.Finite := by
    apply afterFirst_ae_of_ae_start C.Q ρ hm
    filter_upwards [hstart] with w hw
    apply finite_visits_of_green C.Q_live (stoppedFlightKernel_stop _ _ _) hB
    cases w with
    | inl w => exact lt_top_iff_ne_top.2 fun hh ↦ hw ⟨w,hh,rfl⟩
    | inr r => exact ENNReal.zero_lt_top
  apply (ae_map_iff (withLaunch_meas (.inl z : FlightState C.D)).aemeasurable hm).2
  filter_upwards [hpath] with ω hh
  apply ((hh.image Nat.succ).insert 0).subset
  intro n hn; cases n with
  | zero => exact Or.inl rfl
  | succ n => exact Or.inr ⟨n,hn,rfl⟩

theorem regular_inward {z : C.State} (hz : z ∈ C.Regular) :
    ∀ᵐ θ ∂lambertAngleLaw, 0 < flightLength (graphDirection C.A C.lower C.upper) (z,θ) := by
  obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.1 hz
  simp only [flightLength,C.patch_direction i hx,C.node_val i hx]
  cases i with
  | upper =>
    exact ae_graph_upper_flight_pos hx.1 (C.geometry.ordered x hx.1)
      (C.geometry.localLower.continuousOn.continuousAt (Ioi_mem_nhds hx.1)) hx.2
  | lower =>
    exact ae_graph_lower_flight_pos hx.1 (C.geometry.ordered x hx.1)
      (C.geometry.localUpper.continuousOn.continuousAt (Ioi_mem_nhds hx.1)) hx.2
  | left =>
    filter_upwards [ae_lambert_inward] with θ hθ
    exact C.geometry.face_inward hx (by simpa [patch,leftPatch,frameDir,vecLen] using cos_pos_of_mem_Ioo hθ)

def allowed (B : Set C.State) (V : Set (Plane × Plane)) : Set (FlightState C.D) :=
  Sum.inl '' B ∪ Sum.inr '' (Sum.inr '' V)

theorem allowed_meas {B : Set C.State} (hB : MeasurableSet B) {V : Set (Plane × Plane)}
    (hV : MeasurableSet V) : MeasurableSet (C.allowed B V) :=
  hB.inl_image.union hV.inr_image.inr_image

@[simp] theorem allowed_live (B : Set C.State) (V : Set (Plane × Plane)) (z : C.State) :
    Sum.inl z ∈ C.allowed B V ↔ z ∈ B := by simp [allowed,Set.mem_image]
@[simp] theorem allowed_ray (B : Set C.State) (V : Set (Plane × Plane)) (p : Plane × Plane) :
    Sum.inr (.inr p) ∈ C.allowed B V ↔ p ∈ V := by
  constructor
  · rintro (⟨_,_,h⟩|⟨_,⟨v,hv,rfl⟩,he⟩)
    · contradiction
    · exact (Sum.inr.inj (Sum.inr.inj he)) ▸ hv
  · intro h; exact Or.inr ⟨_,⟨_,h,rfl⟩,rfl⟩
@[simp] theorem allowed_zero (B : Set C.State) (V : Set (Plane × Plane)) :
    Sum.inr (.inl ()) ∉ C.allowed B V := by simp [allowed,Set.mem_image]

theorem allowed_sample {z : C.State} {dir : C.State × ℝ → Plane} {θ : ℝ} {V : Set (Plane × Plane)}
    (hp : 0 < flightLength dir (z,θ))
    (hv : flightLength dir (z,θ) = ⊤ → (z.val,dir (z,θ)) ∈ V)
    (hn : flightSample C.geometry.open_channel dir (z,θ) ∉ Sum.inl '' C.Regularᶜ) :
    flightSample C.geometry.open_channel dir (z,θ) ∈ C.allowed C.Regular V := by
  by_cases h : flightLength dir (z,θ) = ⊤
  · simpa [flightSample,h] using hv h
  · simp only [flightSample,ite_eq_right h,ite_eq_left hp] at hn ⊢
    exact (C.allowed_live ..).2 (by by_contra hc; exact hn ⟨_,hc,rfl⟩)

theorem correct_after_launch (z : C.State) {ν : Measure ℝ} (hac : ν ≪ volume)
    (hin : ∀ᵐ θ ∂ν, 0 < exitLength C.D (z.val,angleVector θ))
    {V : Set (Plane × Plane)} (hV : MeasurableSet V)
    (hfirst : ∀ᵐ θ ∂ν, exitLength C.D (z.val,angleVector θ) = ⊤ → (z.val,angleVector θ) ∈ V)
    (hnext : ∀ w ∈ C.Regular, ∀ᵐ θ ∂lambertAngleLaw,
      flightLength (graphDirection C.A C.lower C.upper) (w,θ) = ⊤ →
      (w.val,graphDirection C.A C.lower C.upper (w,θ)) ∈ V) :
    ∀ᵐ ω ∂C.physicalLaw z ν, ∀ n, ω (n+1) ∈ C.allowed C.Regular V := by
  let G := C.allowed C.Regular V
  have gm := C.allowed_meas C.regular_meas hV
  let ρ := ν.map (C.firstStopped z)
  have hρ : ∀ᵐ w ∂ρ, w ∈ G := by
    apply (ae_map_iff (C.firstStopped_meas z).aemeasurable gm).2
    filter_upwards [hin,hfirst,C.first_avoids_null C.regular_meas.compl (ae_iff.1 C.ae_regular) z hac]
      with θ hp hv hn
    exact C.allowed_sample hp hv hn
  have hq (w : FlightState C.D) (hw : w ∈ G) : ∀ᵐ u ∂C.Q w, u ∈ G := by
    rcases w with z | t
    · have hz := (C.allowed_live ..).1 hw
      let law := Kernel.const C.State lambertAngleLaw
      let dir := graphDirection C.A C.lower C.upper
      let sample := fun θ ↦ flightSample C.geometry.open_channel dir (z,θ)
      have sm : Measurable sample := (measurable_flightSample C.geometry.open_channel
        (measurable_graphDirection C.upperMeas)).comp measurable_prodMk_left
      have eq : C.Q (.inl z) = lambertAngleLaw.map sample :=
        launchKernel_row C.geometry.open_channel (measurable_graphDirection C.upperMeas) law z
      have hn : ∀ᵐ u ∂C.Q (.inl z), u ∉ Sum.inl '' C.Regularᶜ := by
        apply measure_eq_zero_iff_ae_notMem.1
        rw [C.Q_live _ _ C.regular_meas.compl]; exact C.row_ac z (ae_iff.1 C.ae_regular)
      rw [eq] at hn ⊢
      apply (ae_map_iff sm.aemeasurable gm).2
      filter_upwards [C.regular_inward hz,hnext z hz,
        (ae_map_iff sm.aemeasurable C.regular_meas.compl.inl_image.compl).1 hn] with θ hp hv hθ
      exact C.allowed_sample hp hv hθ
    · exact (ae_dirac_iff gm).2 hw
  have h := afterFirst_invariant C.Q ρ gm hρ hq
  apply ae_all_iff.2; intro n
  exact (ae_map_iff (withLaunch_meas (.inl z : FlightState C.D)).aemeasurable
    (measurable_pi_apply (n+1) gm)).2 (h.mono fun _ hh ↦ hh n)

end
end LambertianBilliards.TwoWallChannel

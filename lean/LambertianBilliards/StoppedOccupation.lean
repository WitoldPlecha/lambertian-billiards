module

public import LambertianBilliards.GreenOccupation
public import LambertianBilliards.FlightProcess
public import LambertianBilliards.FirstLaunch

/-! Passage from finite Green occupation to collision events in the stopped physical path. -/

@[expose] public section
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped ENNReal Topology
namespace LambertianBilliards
noncomputable section
variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

def liveExtension (f : S → ℝ≥0∞) : S ⊕ T → ℝ≥0∞ := Sum.elim f (fun _ ↦ 0)
theorem liveExtension_meas {f : S → ℝ≥0∞} (hf : Measurable f) :
    Measurable (liveExtension (T := T) f) := hf.sumElim measurable_const

theorem stopped_row_extension {P : Kernel S S} {Q : Kernel (S ⊕ T) (S ⊕ T)}
    (hlive : ∀ z, ∀ B : Set S, MeasurableSet B → Q (.inl z) (Sum.inl '' B) = P z B)
    (hstop : ∀ t, Q (.inr t) = Measure.dirac (.inr t)) {f : S → ℝ≥0∞} (hf : Measurable f) :
    rowIntegral Q (liveExtension f) = liveExtension (rowIntegral P f) := by
  funext w
  rcases w with z | t
  · let L := range (Sum.inl : S → S ⊕ T)
    have hm : (P z).map (Sum.inl : S → S ⊕ T) = (Q (.inl z)).restrict L := by
      ext B hB
      rw [Measure.map_apply measurable_inl hB,Measure.restrict_apply hB,
        ← hlive z _ (measurable_inl hB),image_preimage_eq_inter_range]
    have hh : (liveExtension (T := T) f).support ⊆ L := by
      rintro (w|t) hw
      · exact ⟨w,rfl⟩
      · exact (hw rfl).elim
    change (∫⁻ w, liveExtension f w ∂Q (.inl z)) = _
    rw [← setLIntegral_eq_of_support_subset hh,← hm,lintegral_map (liveExtension_meas hf) measurable_inl]
    rfl
  · rw [rowIntegral,hstop,lintegral_dirac' _ (liveExtension_meas hf)]; rfl

/-- Marginal at time n under a deterministic start. -/
theorem chain_lintegral_iterate (Q : Kernel S S) [IsMarkovKernel Q] (z : S) (n : ℕ)
    {f : S → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, f (ω n) ∂chainLaw Q z) = ((rowIntegral Q)^[n] f) z := by
  induction n generalizing f with
  | zero =>
    rw [← lintegral_map hf (measurable_pi_apply (0 : ℕ)),law_start,lintegral_dirac' _ hf]; rfl
  | succ n ih =>
    have he := history_pairing Q z n (G := fun _ ↦ 1) measurable_const hf
    simp only [one_mul] at he
    exact he.trans (ih (f := rowIntegral Q f) hf.lintegral_kernel)

theorem finite_visits_of_green {P : Kernel S S} [IsFiniteKernel P] {Q : Kernel (S ⊕ T) (S ⊕ T)}
    [IsMarkovKernel Q] (hlive : ∀ z, ∀ B : Set S, MeasurableSet B → Q (.inl z) (Sum.inl '' B) = P z B)
    (hstop : ∀ t, Q (.inr t) = Measure.dirac (.inr t)) {B : Set S} (hB : MeasurableSet B)
    (w : S ⊕ T) (hfin : liveExtension (greenPotential P (B.indicator (fun _ ↦ 1))) w < ⊤) :
    ∀ᵐ ω ∂chainLaw Q w, {n | ω n ∈ Sum.inl '' B}.Finite := by
  classical
  let b := B.indicator (fun _ ↦ (1 : ℝ≥0∞))
  let V := (Sum.inl : S → S ⊕ T) '' B
  have bm : Measurable b := measurable_const.indicator hB
  have vm : MeasurableSet V := hB.inl_image
  have hb : V.indicator (fun _ ↦ (1 : ℝ≥0∞)) = liveExtension b := by
    funext t; rcases t with z|t
    · have hi : (Sum.inl z : S ⊕ T) ∈ V ↔ z ∈ B := Sum.inl_injective.mem_set_image
      change (if Sum.inl z ∈ V then (1 : ℝ≥0∞) else 0) = (if z ∈ B then 1 else 0)
      rw [hi]
    · simp [V,liveExtension,b,indicator]
  have iter (n : ℕ) : (rowIntegral Q)^[n] (liveExtension b) =
      liveExtension ((rowIntegral P)^[n] b) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [iterate_succ_apply']; rw [ih,stopped_row_extension hlive hstop (iterate_row_meas P bm n)]
  have prob (n : ℕ) : chainLaw Q w {ω | ω n ∈ V} = liveExtension ((rowIntegral P)^[n] b) w := by
    have eq := chain_lintegral_iterate Q w n (liveExtension_meas bm)
    rw [iter,← hb,← lintegral_map (measurable_const.indicator vm) (measurable_pi_apply n),
      lintegral_indicator vm,lintegral_const,Measure.restrict_apply_univ,one_mul,
      Measure.map_apply (measurable_pi_apply n) vm] at eq
    exact eq
  apply ae_finite_setOfPred_mem (s := fun n ↦ {ω : ℕ → S ⊕ T | ω n ∈ V})
  change ∑' n, chainLaw Q w {ω | ω n ∈ V} ≠ ⊤
  simp_rw [prob]
  rcases w with z|t
  · exact hfin.ne
  · simp [liveExtension]

theorem afterFirst_ae_of_ae_start (Q : Kernel S S) [IsMarkovKernel Q] (ρ : Measure S)
    {E : Set (ℕ → S)} (hE : MeasurableSet E) (h : ∀ᵐ w ∂ρ, ∀ᵐ ω ∂chainLaw Q w, ω ∈ E) :
    ∀ᵐ ω ∂afterFirst Q ρ, ω ∈ E := by
  rw [ae_iff]; change (ρ.bind (chainLaw Q)) Eᶜ = 0
  rw [Measure.bind_apply hE.compl (measurable_chainLaw Q).aemeasurable]
  exact lintegral_eq_zero_of_ae_eq_zero (h.mono fun _ hh ↦ ae_iff.1 hh)

open Preorder in
private theorem chainLaw_ae_consecutive (P : Kernel S S) [IsMarkovKernel P]
    (z : S) {R : Set (S × S)} (hR : MeasurableSet R)
    (hrow : ∀ s, ∀ᵐ t ∂P s, (s, t) ∈ R) (n : ℕ) :
    ∀ᵐ ω ∂chainLaw P z, (ω n, ω (n + 1)) ∈ R := by
  let F := fun ω : ℕ → S ↦ (frestrictLe n ω, ω (n + 1))
  let last : Finset.Iic n := ⟨n, Finset.mem_Iic.2 le_rfl⟩
  let U := {p : (Finset.Iic n → S) × S | (p.1 last, p.2) ∈ R}
  have hU : MeasurableSet U :=
    (((measurable_pi_apply last).comp measurable_fst).prodMk measurable_snd) hR
  have hF : Measurable F := (measurable_frestrictLe n).prodMk (measurable_pi_apply _)
  have hjoint : (chainLaw P z).map F = (chainLaw P z).map (frestrictLe n) ⊗ₘ historyStep P n :=
    Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm
  have hpair : ∀ᵐ p ∂(chainLaw P z).map F, p ∈ U := by
    rw [hjoint]
    exact (Measure.ae_compProd_iff hU).2 (ae_of_all _ fun v ↦ hrow (v last))
  exact (ae_map_iff hF.aemeasurable hU).1 hpair

/-- A measurable relation that holds on the first launch and in every subsequent row
holds almost surely for all consecutive records of the path. -/
theorem withLaunch_ae_consecutive (P : Kernel S S) [IsMarkovKernel P]
    (ρ : Measure S) (z : S) {R : Set (S × S)} (hR : MeasurableSet R)
    (hfirst : ∀ᵐ w ∂ρ, (z, w) ∈ R) (hrow : ∀ s, ∀ᵐ t ∂P s, (s, t) ∈ R) :
    ∀ᵐ ω ∂(afterFirst P ρ).map (withLaunch z), ∀ n, (ω n, ω (n + 1)) ∈ R := by
  apply ae_all_iff.2
  intro n
  have hm : MeasurableSet {ω : ℕ → S | (ω n, ω (n + 1)) ∈ R} :=
    ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))) hR
  apply (ae_map_iff (TwoWallChannel.withLaunch_meas z).aemeasurable hm).2
  cases n with
  | zero =>
    have hm₀ : MeasurableSet {ω : ℕ → S | (z, ω 0) ∈ R} :=
      (measurable_const.prodMk (measurable_pi_apply 0)) hR
    apply afterFirst_ae_of_ae_start P ρ hm₀
    filter_upwards [hfirst] with w hw
    have hmem : MeasurableSet {y : S | (z, y) ∈ R} := (measurable_const.prodMk measurable_id) hR
    apply (ae_map_iff (μ := chainLaw P w) (f := fun ω : ℕ → S ↦ ω 0)
      (p := fun y ↦ (z, y) ∈ R) (measurable_pi_apply (0 : ℕ)).aemeasurable hmem).1
    rw [law_start]
    exact (ae_dirac_iff hmem).2 hw
  | succ n =>
    exact afterFirst_ae P ρ (((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))) hR)
      (fun w ↦ chainLaw_ae_consecutive P w hR hrow n)

theorem finite_visits_meas {B : Set S} (hB : MeasurableSet B) :
    MeasurableSet {ω : ℕ → S | {n | ω n ∈ B}.Finite} := by
  rw [show {ω : ℕ → S | {n | ω n ∈ B}.Finite} =
    ⋃ m : ℕ, ⋂ n : {n : ℕ // m ≤ n}, (fun ω ↦ ω n.val) ⁻¹' Bᶜ by
      ext ω; simp only [mem_ofPred_eq,mem_iUnion,mem_iInter,mem_preimage,mem_compl_iff,Subtype.forall]
      constructor
      · intro h; obtain ⟨m,hm⟩ := h.bddAbove; exact ⟨m+1,fun n hn hit ↦ (hm hit).not_gt (by omega)⟩
      · rintro ⟨m,hm⟩; exact (finite_Iio m).subset fun n hn ↦ lt_of_not_ge fun hh ↦ hm n hh hn]
  exact .iUnion fun m ↦ .iInter fun n ↦ measurable_pi_apply _ hB.compl

end

/-- A measurable set preserved by every physical row on that set contains every state
of the path once the initial distribution is concentrated there. -/
theorem afterFirst_invariant {S : Type*} [MeasurableSpace S] (Q : Kernel S S) [IsMarkovKernel Q]
    (ρ : Measure S) {G : Set S} (hG : MeasurableSet G) (hρ : ∀ᵐ w ∂ρ, w ∈ G)
    (hq : ∀ w ∈ G, ∀ᵐ v ∂Q w, v ∈ G) :
    ∀ᵐ ω ∂afterFirst Q ρ, ∀ n, ω n ∈ G := by
  apply ae_all_iff.2; intro n
  apply afterFirst_ae_of_ae_start Q ρ (measurable_pi_apply n hG)
  filter_upwards [hρ] with w hw
  let f := Gᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hG.compl
  have hzero (k : ℕ) : ∀ w ∈ G, ((rowIntegral Q)^[k] f) w = 0 := by
    induction k with
    | zero => intro w hw; change Gᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) w = 0
              exact indicator_of_notMem (s := Gᶜ) (not_not_intro hw) _
    | succ k ih =>
      intro w hw; rw [iterate_succ_apply']
      exact lintegral_eq_zero_of_ae_eq_zero ((hq w hw).mono fun v hv ↦ ih v hv)
  have h := (chain_lintegral_iterate Q w n hf).trans (hzero n w hw)
  rw [← lintegral_map hf (measurable_pi_apply n)] at h
  dsimp only [f] at h
  rw [lintegral_indicator hG.compl,lintegral_const,Measure.restrict_apply_univ,one_mul,
    Measure.map_apply (measurable_pi_apply n) hG.compl] at h
  exact ae_iff.2 h

end LambertianBilliards

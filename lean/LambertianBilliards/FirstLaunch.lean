module

public import LambertianBilliards.HittingLaw

/-! The law of a chain with a prescribed initial landing. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal Topology
namespace LambertianBilliards

variable {S : Type*} [MeasurableSpace S]

theorem measurable_chainLaw (P : Kernel S S) [IsMarkovKernel P] : Measurable (chainLaw P) := by
  let equiv := (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ S)).symm
  have he : chainLaw P = fun z ↦ Kernel.traj (X := fun _ ↦ S) (historyStep P) 0 (equiv z) := by
    funext z; rw [chainLaw,Kernel.trajMeasure,Measure.map_dirac' equiv.measurable]
    exact Measure.dirac_bind (Kernel.measurable _) _
  rw [he]; exact (Kernel.measurable _).comp equiv.measurable

/-- Law of the chain starting with a sampled first collision of law ν. -/
noncomputable def afterFirst (P : Kernel S S) [IsMarkovKernel P] (ν : Measure S) : Measure
    (ℕ → S) :=
  ν.bind (chainLaw P)

theorem afterFirst_ae (P : Kernel S S) [IsMarkovKernel P] (ν : Measure S) {C : Set (ℕ → S)}
    (hC : MeasurableSet C) (hc : ∀ w, ∀ᵐ ω ∂chainLaw P w, ω ∈ C) : ∀ᵐ ω ∂afterFirst P ν, ω ∈ C := by
  rw [ae_iff]; change (ν.bind (chainLaw P)) Cᶜ = 0
  rw [Measure.bind_apply hC.compl (measurable_chainLaw P).aemeasurable]
  exact lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun w ↦ ae_iff.1 (hc w))

instance (P : Kernel S S) [IsMarkovKernel P] (ν : Measure S) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (afterFirst P ν) where
  measure_univ := by rw [afterFirst,
    Measure.bind_apply .univ (measurable_chainLaw P).aemeasurable]; simp

/-- Insert the launch point before the sampled sequence of hits. -/
def withLaunch (z : S) (ω : ℕ → S) : ℕ → S
  | 0 => z
  | n+1 => ω n

theorem TwoWallChannel.withLaunch_meas (z : S) : Measurable (withLaunch z) := by
  apply Measurable.of_eval
  intro n
  cases n with
  | zero => exact measurable_const
  | succ n => exact measurable_pi_apply n

open Preorder in
/-- Condition on a finite history including the prescribed launch. The state at index one
has law ρ, and transitions from that index onward use P. -/
theorem withLaunch_history_pairing (P : Kernel S S) [IsMarkovKernel P]
    (ρ : Measure S) (z : S) (n : ℕ) {G : (Finset.Iic (n + 1) → S) → ℝ≥0∞} (hG : Measurable G)
    {f : S → ℝ≥0∞} (hf : Measurable f) :
    let μ := (afterFirst P ρ).map (withLaunch z)
    (∫⁻ ω, G (frestrictLe (n + 1) ω) * f (ω (n + 2)) ∂μ) =
      ∫⁻ ω, G (frestrictLe (n + 1) ω) * (∫⁻ y, f y ∂P (ω (n + 1))) ∂μ := by
  dsimp only
  let prepend (h : Finset.Iic n → S) (i : Finset.Iic (n + 1)) : S :=
    if hi : i.val = 0 then z else h ⟨i.val - 1, Finset.mem_Iic.mpr (by
      have := Finset.mem_Iic.mp i.property
      omega)⟩
  have hPrepend : Measurable prepend := Measurable.of_eval fun i ↦ by
    dsimp only [prepend]
    split <;> fun_prop
  have hHistory (ω : ℕ → S) :
      frestrictLe (n + 1) (withLaunch z ω) = prepend (frestrictLe n ω) := by
    funext ⟨i, hi⟩
    cases i <;> rfl
  have hTest := hG.comp (measurable_frestrictLe (X := fun _ : ℕ ↦ S) (n + 1))
  have hNext : Measurable (fun ω : ℕ → S ↦ G (frestrictLe (n + 1) ω) * f (ω (n + 2))) :=
    hTest.mul (hf.comp (measurable_pi_apply (n + 2)))
  have hRow : Measurable (fun ω : ℕ → S ↦
      G (frestrictLe (n + 1) ω) * (∫⁻ y, f y ∂P (ω (n + 1)))) :=
    hTest.mul ((hf.lintegral_kernel (κ := P)).comp (measurable_pi_apply (n + 1)))
  have hLaunch := TwoWallChannel.withLaunch_meas z
  rw [lintegral_map hNext hLaunch, lintegral_map hRow hLaunch]
  unfold afterFirst
  have hChain : AEMeasurable (chainLaw P) ρ := (measurable_chainLaw P).aemeasurable
  refine (Measure.lintegral_bind (m := ρ) hChain (hNext.comp hLaunch).aemeasurable).trans ?_
  refine Eq.trans ?_ (Measure.lintegral_bind (m := ρ) hChain (hRow.comp hLaunch).aemeasurable).symm
  apply lintegral_congr
  intro w
  simp only [Function.comp_apply, hHistory, withLaunch]
  exact history_pairing P w n (hG.comp hPrepend) hf

end LambertianBilliards

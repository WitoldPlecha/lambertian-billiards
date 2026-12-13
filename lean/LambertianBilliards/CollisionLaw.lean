module

public import LambertianBilliards.Paths
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-! The collision chain and the probability of remaining in a set for consecutive steps. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Preorder
open scoped ENNReal Topology

namespace LambertianBilliards

variable {S : Type*} [MeasurableSpace S]

noncomputable def historyStep (P : Kernel S S) (n : ℕ) : Kernel (Finset.Iic n → S) S :=
  P.comap (fun h ↦ h ⟨n, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _)

instance (P : Kernel S S) [IsMarkovKernel P] (n : ℕ) : IsMarkovKernel (historyStep P n) := by
  unfold historyStep; infer_instance

noncomputable def chainLaw (P : Kernel S S) [IsMarkovKernel P] (z : S) : Measure (ℕ → S) :=
  Kernel.trajMeasure (X := fun _ ↦ S) (Measure.dirac z) (historyStep P)

instance (P : Kernel S S) [IsMarkovKernel P] (z : S) : IsProbabilityMeasure (chainLaw P z) := by
  unfold chainLaw; infer_instance

private def inPrefix (B : Set S) (n : ℕ) : Set (Finset.Iic n → S) := {h | ∀ i, h i ∈ B}

private theorem measurableSet_inPrefix {B : Set S} (hB : MeasurableSet B) (n : ℕ) :
    MeasurableSet (inPrefix B n) := by
  rw [show inPrefix B n = ⋂ i, (fun h ↦ h i) ⁻¹' B by ext; simp [inPrefix]]
  exact MeasurableSet.iInter fun i ↦ measurable_pi_apply i hB

theorem geometric_stay (P : Kernel S S) [IsMarkovKernel P] (z : S) {B : Set S}
    (hB : MeasurableSet B) {q : ℝ≥0∞} (hstay : ∀ x ∈ B, P x B ≤ q) (n : ℕ) :
    chainLaw P z {ω | ∀ i ≤ n, ω i ∈ B} ≤ q^n := by
  let μ := chainLaw P z
  let cut := fun n ↦ {ω : ℕ → S | ∀ i ≤ n, ω i ∈ B}
  change μ (cut n) ≤ q^n
  induction n with
  | zero => simpa using (show μ (cut 0) ≤ 1 from prob_le_one)
  | succ n ih =>
    let F := fun ω : ℕ → S ↦ (frestrictLe n ω, ω (n+1))
    let C := inPrefix B n
    have hC : MeasurableSet C := measurableSet_inPrefix hB _
    have hF : Measurable F := (measurable_frestrictLe n).prodMk (measurable_pi_apply _)
    have he : cut (n+1) = F ⁻¹' (C ×ˢ B) := by
      ext ω
      change (∀ i ≤ n+1, ω i ∈ B) ↔ (∀ i : Finset.Iic n, ω i ∈ B) ∧ ω (n+1) ∈ B
      constructor
      · intro h; exact ⟨fun i ↦ h i (Nat.le_succ_of_le (Finset.mem_Iic.1 i.property)), h _ le_rfl⟩
      · rintro ⟨h, hn⟩ i hi
        rcases Nat.lt_or_eq_of_le hi with hl | rfl
        · exact h ⟨i, Finset.mem_Iic.2 (by omega)⟩
        · exact hn
    have he' : (frestrictLe n) ⁻¹' C = cut n := by
      ext ω
      change (∀ i : Finset.Iic n, ω i ∈ B) ↔ ∀ i ≤ n, ω i ∈ B
      exact ⟨fun h i hi ↦ h ⟨i, Finset.mem_Iic.2 hi⟩, fun h i ↦ h i (Finset.mem_Iic.1 i.property)⟩
    have htrans : μ.map F = (μ.map (frestrictLe n)) ⊗ₘ historyStep P n :=
      Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm
    rw [he, ← Measure.map_apply hF (hC.prod hB), htrans, Measure.compProd_apply_prod hC hB]
    calc
      _ ≤ ∫⁻ _ in C, q ∂μ.map (frestrictLe n) := setLIntegral_mono' hC fun h hh ↦
        hstay _ (hh ⟨n, Finset.mem_Iic.2 le_rfl⟩)
      _ = q * μ (cut n) := by simp only [lintegral_const,
        Measure.restrict_apply_univ]; rw [Measure.map_apply (measurable_frestrictLe (X :=
        fun _ : ℕ ↦ S) n) hC, he']
      _ ≤ _ := by rw [pow_succ']; exact mul_le_mul_right ih _

theorem ae_leaves (P : Kernel S S) [IsMarkovKernel P] (z : S) {B : Set S}
    (hB : MeasurableSet B) {q : ℝ≥0∞} (hq : q < 1) (hstay : ∀ x ∈ B, P x B ≤ q) :
    ∀ᵐ ω ∂chainLaw P z, ∃ n, ω n ∉ B := by
  rw [ae_iff]
  simp only [not_exists, not_not]
  apply nonpos_iff_eq_zero.1
  apply ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq)
  intro n
  apply le_trans _ (geometric_stay P z hB hstay n)
  apply measure_mono
  intro ω h i _
  exact h i

end LambertianBilliards

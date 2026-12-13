module

public import LambertianBilliards.CollisionLaw

/-! Finite-horizon hitting probabilities and the hitting potential of an arbitrary target. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set Preorder Function
open scoped ENNReal Topology
namespace LambertianBilliards

variable {S : Type*} [MeasurableSpace S] (P : Kernel S S) [IsMarkovKernel P]

theorem law_start (z : S) : (chainLaw P z).map (fun ω ↦ ω 0) = Measure.dirac z := by
  let h : Finset.Iic 0 → S := fun _ ↦ z
  have he : chainLaw P z = Kernel.traj (X := fun _ ↦ S) (historyStep P) 0 h := by
    rw [chainLaw, Kernel.trajMeasure,
      Measure.map_dirac' (MeasurableEquiv.piUnique _).symm.measurable]
    exact Measure.dirac_bind (Kernel.measurable _) _
  let ev := fun f : Finset.Iic 0 → S ↦ f ⟨0, by simp⟩
  have hmap := congrArg (fun K : Kernel (Finset.Iic 0 → S) (Finset.Iic 0 → S) ↦
    K h) (Kernel.traj_map_frestrictLe_of_le (X := fun _ : ℕ ↦ S) (κ := historyStep P) (le_refl 0))
  rw [Kernel.map_apply _ (measurable_frestrictLe _) _, Kernel.deterministic_apply] at hmap
  rw [he, show (fun ω : ℕ → S ↦ ω 0) = ev ∘ frestrictLe 0 from rfl,
    ← Measure.map_map (show Measurable ev from measurable_pi_apply _) (measurable_frestrictLe _),
      hmap,
    Measure.map_dirac' (show Measurable ev from measurable_pi_apply _)]
  rfl

/-- One-step conditioning on any measurable function of the past. -/
theorem history_pairing (z : S) (n : ℕ) {G : (Finset.Iic n → S) → ℝ≥0∞} (hG : Measurable G)
    {f : S → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, G (frestrictLe n ω) * f (ω (n+1)) ∂chainLaw P z) =
      ∫⁻ ω, G (frestrictLe n ω) * (∫⁻ y, f y ∂P (ω n)) ∂chainLaw P z := by
  let μ := chainLaw P z
  let F := fun ω : ℕ → S ↦ (frestrictLe n ω, ω (n+1))
  let k := historyStep P n
  have hm : Measurable F := (measurable_frestrictLe n).prodMk (measurable_pi_apply _)
  have hm' : Measurable (fun p : (Finset.Iic n → S) × S ↦ G p.1 * f p.2) :=
    (hG.comp measurable_fst).mul (hf.comp measurable_snd)
  have he : μ.map F = (μ.map (frestrictLe n)) ⊗ₘ k :=
    Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm
  calc
    _ = ∫⁻ p, G p.1 * f p.2 ∂μ.map F := (lintegral_map hm' hm).symm
    _ = ∫⁻ h, G h * (∫⁻ y, f y ∂k h) ∂μ.map (frestrictLe n) := by
      rw [he, Measure.lintegral_compProd hm']
      exact lintegral_congr fun h ↦ lintegral_const_mul (μ := k h) (G h) hf
    _ = _ := lintegral_map (hG.mul (hf.lintegral_kernel (κ := k))) (measurable_frestrictLe n)

noncomputable def killedStep (D : Set S) (f : S → ℝ≥0∞) : S → ℝ≥0∞ :=
  D.indicator (fun x ↦ ∫⁻ y, f y ∂P x)

omit [IsMarkovKernel P] in
theorem killedStep_measurable {D : Set S} (hD : MeasurableSet D) {f : S → ℝ≥0∞} (hf :
    Measurable f) :
    Measurable (killedStep P D f) := (hf.lintegral_kernel (κ := P)).indicator hD

/-- Tests of the form “stay in D until time n and then evaluate f”, starting at time m. -/
theorem killed_segment (z : S) {D : Set S} (hD : MeasurableSet D) (m n : ℕ)
    {f : S → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, {ω : ℕ → S | ∀ i, m ≤ i → i < m+n → ω i ∈ D}.indicator
        (fun ω ↦ f (ω (m+n))) ω ∂chainLaw P z) =
      ∫⁻ ω, ((killedStep P D)^[n] f) (ω m) ∂chainLaw P z := by
  induction n generalizing f with
  | zero =>
    simp only [Nat.add_zero, iterate_zero, id_eq]
    apply lintegral_congr; intro ω
    apply Set.indicator_of_mem
    exact fun i hi hi' ↦ (not_lt_of_ge hi hi').elim
  | succ n ih =>
    let k := m+n
    let E : Set (Finset.Iic k → S) := {h | ∀ i : Finset.Iic k, m ≤ (i:ℕ) → h i ∈ D}
    have hE : MeasurableSet E := by
      rw [show E = ⋂ i : {i : Finset.Iic k // m ≤ (i:ℕ)}, (fun h ↦ h i.val) ⁻¹' D by ext; simp [E]]
      exact MeasurableSet.iInter fun i ↦ measurable_pi_apply _ hD
    let G := E.indicator (fun _ ↦ (1 : ℝ≥0∞))
    have he (ω : ℕ → S) : frestrictLe k ω ∈ E ↔ ∀ i, m ≤ i → i < m+(n+1) → ω i ∈ D := by
      constructor
      · intro h i hi hi'; exact h ⟨i, Finset.mem_Iic.2 (by dsimp [k]; omega)⟩ hi
      · intro h i hi; exact h i hi (by have := Finset.mem_Iic.1 i.property; dsimp [k] at *; omega)
    calc
      _ = ∫⁻ ω, G (frestrictLe k ω) * f (ω (k+1)) ∂chainLaw P z := by
        apply lintegral_congr; intro ω
        by_cases h : frestrictLe k ω ∈ E
        · rw [Set.indicator_of_mem (s := {ω : ℕ → S | ∀ i, m ≤ i → i < m+(n+1) → ω i ∈ D})
            ((he ω).1 h)]
          simp [G, h, k, Nat.add_assoc]
        · rw [Set.indicator_of_notMem (s := {ω : ℕ → S | ∀ i, m ≤ i → i < m+(n+1) → ω i ∈ D})
            (mt (he ω).2 h)]
          simp [G,h]
      _ = _ := history_pairing P z k (measurable_const.indicator hE) hf
      _ = ∫⁻ ω, {ω : ℕ → S | ∀ i, m ≤ i → i < m+n → ω i ∈ D}.indicator
          (fun ω ↦ killedStep P D f (ω (m+n))) ω ∂chainLaw P z := by
        apply lintegral_congr; intro ω
        have hsplit : frestrictLe k ω ∈ E ↔ (∀ i, m ≤ i → i < k → ω i ∈ D) ∧ ω k ∈ D := by
          rw [he]
          constructor
          · intro h; exact ⟨fun i hi hi' ↦ h i hi (by dsimp [k] at *; omega),
              h k (by dsimp [k]; omega) (by dsimp [k]; omega)⟩
          · rintro ⟨h,hk⟩ i hi hi'; rcases lt_or_ge i k with h' | h'
            · exact h i hi h'
            · have : i = k := by dsimp [k] at *; omega
              simpa [this] using hk
        change E.indicator _ (frestrictLe k ω) * (∫⁻ y, f y ∂P (ω k)) =
          {ω : ℕ → S | ∀ i, m ≤ i → i < k → ω i ∈ D}.indicator (fun ω ↦ killedStep P D f (ω k)) ω
        simp only [Set.indicator, killedStep, Set.mem_ofPred_eq]
        by_cases h₁ : ∀ i, m ≤ i → i < k → ω i ∈ D
        · rw [ite_eq_left h₁]
          by_cases h₂ : ω k ∈ D
          · rw [ite_eq_left h₂, ite_eq_left (hsplit.2 ⟨h₁,h₂⟩), one_mul]
          · rw [ite_eq_right h₂, ite_eq_right (fun h ↦ h₂ (hsplit.1 h).2), zero_mul]
        · rw [ite_eq_right h₁, ite_eq_right (fun h ↦ h₁ (hsplit.1 h).1), zero_mul]
      _ = _ := by rw [ih (killedStep_measurable P hD hf), iterate_succ_apply]


/-- Probability of remaining in D through the first n observations. -/
noncomputable def survival (D : Set S) (n : ℕ) : S → ℝ≥0∞ :=
  (killedStep P D)^[n] (fun _ ↦ 1)

omit [IsMarkovKernel P] in
theorem survival_succ (D : Set S) (n : ℕ) :
    survival P D (n+1) = killedStep P D (survival P D n) := iterate_succ_apply' .. 

omit [IsMarkovKernel P] in
theorem measurable_survival {D : Set S} (hD : MeasurableSet D) (n : ℕ) :
    Measurable (survival P D n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => rw [survival_succ]; exact killedStep_measurable P hD ih

theorem survival_antitone (D : Set S) : Antitone (survival P D) := by
  apply antitone_nat_of_succ_le
  intro n
  induction n with
  | zero =>
    intro x; rw [survival_succ]
    by_cases h : x ∈ D <;> simp [killedStep, h, survival]
  | succ n ih =>
    intro x
    conv_lhs => rw [survival_succ]
    conv_rhs => rw [survival_succ]
    by_cases h : x ∈ D
    · simp only [killedStep, indicator_of_mem h]
      exact lintegral_mono ih
    · simp [killedStep,h]

noncomputable def survivalForever (D : Set S) (x : S) : ℝ≥0∞ := ⨅ n, survival P D n x

omit [IsMarkovKernel P] in
theorem measurable_survivalForever {D : Set S} (hD : MeasurableSet D) :
    Measurable (survivalForever P D) := Measurable.iInf (measurable_survival P hD)

theorem survivalForever_fixed {D : Set S} (hD : MeasurableSet D) :
    survivalForever P D = killedStep P D (survivalForever P D) := by
  funext x
  have htail : survivalForever P D x = ⨅ n, survival P D (n+1) x := by
    apply le_antisymm
    · exact le_iInf fun n ↦ iInf_le _ (n+1)
    · exact le_iInf fun n ↦ (iInf_le _ n).trans (survival_antitone P D n.le_succ x)
  rw [htail]
  by_cases h : x ∈ D
  · simp only [survival_succ, killedStep, indicator_of_mem h, survivalForever]
    exact (lintegral_iInf (measurable_survival P hD) (survival_antitone P D)
      (by simp [survival])).symm
  · simp [survival_succ, killedStep,h]

private def stays (D : Set S) (m n : ℕ) : Set (ℕ → S) :=
  {ω | ∀ i, m ≤ i → i < m+n → ω i ∈ D}

private theorem measurableSet_stays {D : Set S} (hD : MeasurableSet D) (m n : ℕ) :
    MeasurableSet (stays D m n) := by
  rw [show stays D m n = ⋂ i : {i : ℕ // m ≤ i ∧ i < m+n}, (fun ω ↦ ω i.val) ⁻¹' D by
    ext; simp [stays]]
  exact MeasurableSet.iInter fun i ↦ measurable_pi_apply _ hD

theorem survival_segment (z : S) {D : Set S} (hD : MeasurableSet D) (m n : ℕ) :
    chainLaw P z {ω | ∀ i, m ≤ i → i < m+n → ω i ∈ D} =
      ∫⁻ ω, survival P D n (ω m) ∂chainLaw P z := by
  have he := killed_segment P z hD m n (f := fun _ ↦ 1) measurable_const
  change (∫⁻ ω, (stays D m n).indicator (fun _ ↦ 1) ω ∂chainLaw P z) = _ at he
  simpa only [survival, ← show stays D m n = {ω | ∀ i, m ≤ i → i < m+n → ω i ∈ D} from rfl,
    lintegral_indicator (measurableSet_stays hD m n), lintegral_const,
    Measure.restrict_apply_univ, one_mul] using he

/-- The killed fixed point computes the path probability of avoiding the target
from any deterministic time onward. -/
theorem survivalForever_segment (z : S) {D : Set S} (hD : MeasurableSet D) (m : ℕ) :
    chainLaw P z {ω | ∀ i ≥ m, ω i ∈ D} = ∫⁻ ω, survivalForever P D (ω m) ∂chainLaw P z := by
  have ha : Antitone (stays D m) := fun i j hij ω h k hm hk ↦ h k hm (by omega)
  rw [show {ω : ℕ → S | ∀ i ≥ m, ω i ∈ D} = ⋂ n, stays D m n by
    ext ω; simp only [mem_iInter, mem_ofPred_eq]
    exact ⟨fun h n i hi _ ↦ h i hi, fun h i hi ↦ h (i+1) i hi (by omega)⟩,
    ha.measure_iInter (fun n ↦ (measurableSet_stays hD m n).nullMeasurableSet) ⟨0,
      measure_ne_top (chainLaw P z) _⟩]
  simp_rw [stays, survival_segment P z hD]
  exact (lintegral_iInf (f := fun n (ω : ℕ → S) ↦ survival P D n (ω m))
    (fun n ↦ (measurable_survival P hD n).comp (measurable_pi_apply m))
    (fun i j hij ω ↦ survival_antitone P D hij (ω m)) (by simp [survival])).symm

theorem survivalForever_eq_probability (z : S) {D : Set S} (hD : MeasurableSet D) :
    survivalForever P D z = chainLaw P z {ω | ∀ i, ω i ∈ D} := by
  have he := survivalForever_segment P z hD 0
  rw [← lintegral_map (measurable_survivalForever P hD) (measurable_pi_apply 0),
    law_start, lintegral_dirac' _ (measurable_survivalForever P hD)] at he
  simpa using he.symm

/-- Zero probability of eternal avoidance from every start gives infinitely many visits. -/
theorem ae_frequently_visits (B : Set S) (hB : MeasurableSet B)
    (hhit : ∀ x, survivalForever P Bᶜ x = 0) (z : S) :
    ∀ᵐ ω ∂chainLaw P z, ∀ m, ∃ i ≥ m, ω i ∈ B := by
  apply ae_all_iff.2; intro m
  rw [ae_iff]
  have he := survivalForever_segment P z hB.compl m
  simpa [hhit] using he

noncomputable def avoidTarget (B : Set S) (x : S) := (survivalForever P Bᶜ x).toReal

omit [IsMarkovKernel P] in
theorem avoidTarget_meas {B : Set S} (hB : MeasurableSet B) : Measurable (avoidTarget P B) :=
  (measurable_survivalForever P hB.compl).ennreal_toReal

omit [IsMarkovKernel P] in
theorem avoidTarget_bounds (B : Set S) (x : S) : avoidTarget P B x ∈ Icc 0 1 :=
  ⟨ENNReal.toReal_nonneg,by
    simpa [avoidTarget] using ENNReal.toReal_mono ENNReal.one_ne_top (show survivalForever P Bᶜ x ≤
      1 from iInf_le_of_le 0 le_rfl)⟩

theorem avoidTarget_on {B : Set S} (hB : MeasurableSet B) {x : S} (hx : x ∈ B) : avoidTarget P B x =
    0 := by
  rw [avoidTarget,congrFun (survivalForever_fixed P hB.compl) x]; simp [killedStep,hx]

theorem avoidTarget_eq {B : Set S} (hB : MeasurableSet B) {x : S} (hx : x ∉ B) :
    avoidTarget P B x = ∫ y, avoidTarget P B y ∂P x := by
  unfold avoidTarget
  rw [integral_toReal (measurable_survivalForever P hB.compl).aemeasurable
    (ae_of_all _ (fun y ↦ lt_of_le_of_lt (iInf_le_of_le 0 (by
      rfl : survival P Bᶜ 0 y ≤ 1)) ENNReal.one_lt_top))]
  congr 1
  exact (congrFun (survivalForever_fixed P hB.compl) x).trans (indicator_of_mem (s := Bᶜ) hx _)

end LambertianBilliards

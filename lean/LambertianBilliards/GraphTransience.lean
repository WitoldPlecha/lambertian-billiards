module

public import LambertianBilliards.GraphEnergyFloor
public import LambertianBilliards.CapacityTransience

/-! The same capacity-to-occupation implication applies to both width tests. -/

@[expose] public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace LambertianBilliards.TwoWallChannel
noncomputable section
variable (C : TwoWallChannel)

/-- Uniform energy floor for bounded tests equal to one on an initial band. -/
def HasEscapeCapacity : Prop :=
  ∃ b : ℝ, ∃ δ K : ℝ≥0∞, 0 < δ ∧ K ≠ ⊤ ∧ ∀ f : C.State → ℝ, Measurable f →
    (∀ z, f z ∈ Icc 0 1) → (∀ z, z.val.1 ≤ b → f z = 1) →
    (∃ R, ∀ z, R ≤ z.val.1 → f z = 0) → δ ≤ K * flightEnergy C.J f

theorem capacity_of_finite_resistance (ht : FiniteWidthResistance C.width) : C.HasEscapeCapacity := by
  obtain ⟨b,_,η,hη,hh⟩ := C.escape_energy_floor ht
  exact ⟨b,_,4,ENNReal.ofReal_pos.2 hη,by norm_num,hh⟩

theorem occupation_finite (hc : C.HasEscapeCapacity) {V : Set C.State} (hm : MeasurableSet V)
    (hfin : C.length V ≠ ⊤) :
    ∀ᵐ z ∂C.length, greenPotential C.P (V.indicator (fun _ ↦ 1)) z < ⊤ := by
  obtain ⟨b,δ,K,hδ,hK,hf⟩ := hc
  let B := {z : C.State | z.val.1 ≤ b}
  let R := fun n : ℕ ↦ b + n + 1
  let D := fun n ↦ {z : C.State | z.val.1 ≤ R n}
  have hX : Measurable (fun z : C.State ↦ z.val.1) := measurable_fst.comp measurable_subtypeVal
  have hB : MeasurableSet B := measurableSet_le hX measurable_const
  have hD (n : ℕ) : MeasurableSet (D n) := measurableSet_le hX measurable_const
  have hBD (n : ℕ) : B ⊆ D n := by
    intro z hz; change _ ≤ b at hz; change _ ≤ b + (n:ℝ) + 1; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hmass (z : C.State) : C.P z univ ≤ 1 :=
    finiteFlightKernel_mass_le_one C.geometry.open_channel (measurable_graphDirection C.upperMeas) _ z
  have hcap (n : ℕ) : δ ≤ K * flightEnergy C.J (fun x ↦ (bandPotential C.P B (D n) x).toReal) := by
    apply hf _ (bandPotential_meas C.P hB (hD n)).ennreal_toReal
    · intro z; refine ⟨ENNReal.toReal_nonneg,?_⟩
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (bandPotential_le C.P hmass B (D n) z)
    · intro z hz; rw [bandPotential_eq C.P hB (hD n)]; simp [bandStep,(show z ∈ B from hz)]
    · refine ⟨R n+1,?_⟩; intro z hz
      have hout : z ∉ D n := by change ¬_ ≤ R n; linarith
      rw [bandPotential_eq C.P hB (hD n)]; simp [bandStep,hout,show z ∉ B from fun h ↦ hout (hBD n h)]
  obtain ⟨h,e,he,hid,hb,hpos⟩ := positive_loss_of_capacity hmass C.flight_symmetric hB
    (C.band_finite b) hD (fun n ↦ C.band_finite (R n)) (by
      intro i j hij z hz
      change z.val.1 ≤ b + (i:ℝ) + 1 at hz
      change z.val.1 ≤ b + (j:ℝ) + 1; exact hz.trans (by gcongr))
    hBD (fun z ↦ by
      obtain ⟨n,hn⟩ := exists_nat_ge (z.val.1-b)
      exact ⟨n,by change z.val.1 ≤ b+(n:ℝ)+1; linarith⟩) hδ hK hcap
  exact green_finite_ae C.P C.flight_symmetric (fun _ ↦ C.constant_of_equal_flights) he hid hb hpos hm
    (lt_top_iff_ne_top.2 hfin)

end
end LambertianBilliards.TwoWallChannel

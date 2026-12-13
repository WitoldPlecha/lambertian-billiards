module

public import LambertianBilliards.GreenOccupation

/-! Equilibrium potentials up to a bounded outer cut, and exhaustion of the channel.
The finite-flight kernel may lose mass at every step. -/

@[expose] public section
open Set Filter MeasureTheory ProbabilityTheory Function
open scoped ENNReal Topology
namespace LambertianBilliards
noncomputable section
variable {S : Type*} [MeasurableSpace S] (P : Kernel S S)

open Classical in
def bandStep (B D : Set S) (f : S → ℝ≥0∞) (x : S) : ℝ≥0∞ :=
  if x ∈ B then 1 else D.indicator (rowIntegral P f) x

def bandPotential (B D : Set S) (x : S) : ℝ≥0∞ :=
  ⨆ n : ℕ, ((bandStep P B D)^[n] 0) x

theorem bandStep_meas {B D : Set S} (hB : MeasurableSet B) (hD : MeasurableSet D)
    {f : S → ℝ≥0∞} (hf : Measurable f) : Measurable (bandStep P B D f) :=
  Measurable.ite hB measurable_const ((hf.lintegral_kernel (κ := P)).indicator hD)

theorem bandStep_mono {B D D' : Set S} (hd : D ⊆ D') {f g : S → ℝ≥0∞} (h : f ≤ g) :
    bandStep P B D f ≤ bandStep P B D' g := by
  intro x
  by_cases hb : x ∈ B
  · simp [bandStep,hb]
  · by_cases hx : x ∈ D
    · simp only [bandStep,ite_eq_right hb,indicator_of_mem hx,indicator_of_mem (hd hx)]
      exact lintegral_mono h
    · simp [bandStep,hb,hx]

theorem bandIter_meas {B D : Set S} (hB : MeasurableSet B) (hD : MeasurableSet D) (n : ℕ) :
    Measurable ((bandStep P B D)^[n] 0) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => rw [iterate_succ_apply']; exact bandStep_meas P hB hD ih

theorem bandPotential_meas {B D : Set S} (hB : MeasurableSet B) (hD : MeasurableSet D) :
    Measurable (bandPotential P B D) := Measurable.iSup (bandIter_meas P hB hD)

theorem bandPotential_le (hm : ∀ x, P x univ ≤ 1) (B D : Set S) (x : S) :
    bandPotential P B D x ≤ 1 := by
  apply iSup_le; intro n
  induction n generalizing x with
  | zero => exact zero_le
  | succ n ih =>
    rw [iterate_succ_apply']
    by_cases hb : x ∈ B
    · simp [bandStep,hb]
    · by_cases hx : x ∈ D
      · simp only [bandStep,ite_eq_right hb,indicator_of_mem hx,rowIntegral]
        exact (lintegral_mono (ih)).trans (by simpa using hm x)
      · simp [bandStep,hb,hx]

theorem bandPotential_mono {B D D' : Set S} (hd : D ⊆ D') (x : S) :
    bandPotential P B D x ≤ bandPotential P B D' x := by
  apply iSup_mono; intro n
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [iterate_succ_apply']; exact bandStep_mono P hd ih x

theorem bandPotential_eq {B D : Set S} (hB : MeasurableSet B) (hD : MeasurableSet D) (x : S) :
    bandPotential P B D x = bandStep P B D (bandPotential P B D) x := by
  let v := fun (n : ℕ) ↦ ((bandStep P B D)^[n] (0 : S → ℝ≥0∞))
  have incr (n : ℕ) : v n ≤ v (n+1) := by
    induction n with
    | zero => exact fun _ ↦ zero_le
    | succ n ih =>
      change ((bandStep P B D)^[n+1] _) ≤ ((bandStep P B D)^[n+1+1] _)
      rw [iterate_succ_apply',iterate_succ_apply' (n := n+1)]
      exact bandStep_mono P (Subset.rfl) ih
  have mono' : Monotone v := monotone_nat_of_le_succ incr
  have hs : bandPotential P B D x = ⨆ n, v (n+1) x := by
    apply le_antisymm
    · exact iSup_le fun n ↦ (incr n x).trans (le_iSup (fun k ↦ v (k+1) x) n)
    · exact iSup_le fun n ↦ le_iSup (fun k ↦ v k x) (n+1)
  rw [hs]
  change (⨆ n, ((bandStep P B D)^[n+1] _) x) = _
  simp only [iterate_succ_apply']
  by_cases hb : x ∈ B
  · simp [bandStep,hb]
  · by_cases hx : x ∈ D
    · simp only [bandStep,ite_eq_right hb,indicator_of_mem hx,rowIntegral,bandPotential]
      exact (lintegral_iSup (fun n ↦ bandIter_meas P hB hD n) mono').symm
    · simp [bandStep,hb,hx]

/-- Exhausting the outer cut gives a bounded potential equal to one on B and
harmonic on its complement. Its loss is supported on B. -/
theorem exhaustion_harmonic {B : Set S} (hB : MeasurableSet B) {D : ℕ → Set S}
    (hD : ∀ n, MeasurableSet (D n)) (hm : Monotone D) (hex : ∀ x, ∃ n, x ∈ D n)
    (x : S) (hx : x ∉ B) :
    (⨆ n, bandPotential P B (D n) x) = rowIntegral P (fun y ↦ ⨆ n, bandPotential P B (D n) y) x := by
  let v := fun n ↦ bandPotential P B (D n)
  have mono' : Monotone v := fun i j hij y ↦ bandPotential_mono P (hm hij) y
  unfold rowIntegral
  rw [lintegral_iSup (fun n ↦ bandPotential_meas P hB (hD n)) mono']
  obtain ⟨k,hk⟩ := hex x
  apply le_antisymm
  · apply iSup_le; intro n
    refine le_trans ?_ (le_iSup (fun n ↦ rowIntegral P (v n) x) n)
    rw [bandPotential_eq P hB (hD n) x]
    by_cases hn : x ∈ D n <;> simp [bandStep,hx,hn,v]
  · apply iSup_le; intro n
    let j := max n k
    have hj : x ∈ D j := hm (le_max_right ..) hk
    have he := bandPotential_eq P hB (hD j) x
    simp only [bandStep,ite_eq_right hx,indicator_of_mem hj] at he
    refine le_trans (lintegral_mono (mono' (le_max_left n k))) ?_
    exact he.ge.trans (le_iSup (fun n ↦ v n x) j)

end
end LambertianBilliards

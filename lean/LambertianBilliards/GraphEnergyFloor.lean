module

public import LambertianBilliards.GraphCapacity
public import LambertianBilliards.GraphRecurrence

/-! Physical energy of a trial function for the escape test on an arbitrary two-wall channel. -/

@[expose] public section
open Set Real Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
namespace LambertianBilliards.TwoWallChannel
noncomputable section
variable (C : TwoWallChannel)

/-- Consecutive pairs of open cells count disjoint sets of physical flights. -/
theorem adjacent_cost_le_energy {a δ : ℝ} {M : ℝ≥0} (ha : C.A < a)
    (hl : LipschitzOnWith M C.lower (Ici a)) (hu : LipschitzOnWith M C.upper (Ici a))
    (hd : 0 < δ) (hd' : δ ≤ 1/16) (hM : (M : ℝ)*δ ≤ 1/16)
    {f : C.State → ℝ} (hf : Measurable f) :
    (∑' n, adjacentCellEnergy (tailSection a δ C.width) C.lower C.upper
      (f ∘ C.node .upper) (f ∘ C.node .lower) n) ≤ 4 * flightEnergy C.J f := by
  let x := tailSection a δ C.width
  let I := fun n ↦ Ioo (x n) (x (n+1))
  have hp (s : ℝ) (hs : a ≤ s) := C.geometry.ordered s (ha.trans_le hs)
  have hg (s : ℝ) (hs : a ≤ s) : 0 < C.width s := half_pos (sub_pos.2 (hp s hs))
  have hm : StrictMono x := tailSection_strictMono hd hg
  have sub (n : ℕ) : I n ⊆ Ioi C.A := fun t ht ↦ (ha.trans_le (tailSection_ge hd hg n)).trans ht.1
  have disj : Pairwise (Function.onFun Disjoint I) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact Set.disjoint_left.2 fun t ht ht' ↦
        (ht.2.trans_le (hm.monotone (Nat.succ_le_of_lt h))).not_ge ht'.1.le
    · exact Set.disjoint_left.2 fun t ht ht' ↦
        (ht'.2.trans_le (hm.monotone (Nat.succ_le_of_lt h))).not_ge ht.1.le
  refine le_trans (tsum_le_tsum (g := fun n ↦ ∫⁻ s in I n, ∫⁻ t, C.oppositeCost f s t) fun n ↦ ?_)
    (le_trans ?_ (C.oppositeCost_le_energy hf))
  · have vis (s : ℝ) (hs : s ∈ I n) (t : ℝ) (ht : t ∈ I (n+1)) :
        clearChord C.D (s,C.upper s) (t,C.lower t) ∧
          clearChord C.D (t,C.upper t) (s,C.lower s) := by
      have hs' : s ∈ Ioo (x n) (x (n+2)) := ⟨hs.1,hs.2.trans (hm (Nat.lt_succ_self _))⟩
      have ht' : t ∈ Ioo (x n) (x (n+2)) := ⟨(hm (Nat.lt_succ_self _)).trans ht.1, ht.2⟩
      exact ⟨(adjacent_cell_chords ha hl hu hp hd hd' hM n hs' ht').1,
        (adjacent_cell_chords ha hl hu hp hd hd' hM n ht' hs').1⟩
    exact (C.rectangle_cost measurableSet_Ioo measurableSet_Ioo (sub n) (sub (n+1)) vis).trans
      (lintegral_mono fun s ↦ setLIntegral_le_lintegral _ _)
  · rw [← lintegral_iUnion (fun i ↦ (measurableSet_Ioo : MeasurableSet (I i))) disj]
    exact setLIntegral_le_lintegral _ _


def sideMean (f : C.State → ℝ) (s : ℝ) := (f (C.node .upper s) + f (C.node .lower s))/2

theorem sideMean_memLp {f : C.State → ℝ} (hf : Measurable f) (hb : ∀ z, f z ∈ Icc 0 1)
    (a b : ℝ) : MemLp (C.sideMean f) 2 (volume.restrict (Icc a b)) := by
  have hv : Measurable (C.sideMean f) := ((hf.comp (C.node_meas .upper)).add
    (hf.comp (C.node_meas .lower))).div_const 2
  apply memLp_of_bounded (a := 0) (b := 1) _ hv.aestronglyMeasurable
  apply ae_of_all; intro t
  rcases hb (C.node .upper t) with ⟨h₁,h₂⟩
  rcases hb (C.node .lower t) with ⟨h₃,h₄⟩
  change 0 ≤ (_+_)/2 ∧ (_+_)/2 ≤ 1
  constructor <;> linarith

theorem sideMean_constant {f : C.State → ℝ} {a b : ℝ} (ha : C.A < a) (hab : a < b) (c : ℝ)
    (hc : ∀ z : C.State, z.val.1 ∈ Icc a b → f z = c) : cellMean (C.sideMean f) a b = c := by
  have he : ∀ᵐ t : ℝ, t ∈ Icc a b → C.sideMean f t = c := by
    filter_upwards [ae_differentiable_on_graph_tail C.geometry.variationUpper,
      ae_differentiable_on_graph_tail C.geometry.variationLower] with t hu' hl' hs
    have ha' := ha.trans_le hs.1
    have up := C.node_val .upper (show t ∈ (C.patch .upper).domain from ⟨ha',hu' ha'⟩)
    have lo := C.node_val .lower (show t ∈ (C.patch .lower).domain from ⟨ha',hl' ha'⟩)
    have h₁ := hc (C.node .upper t) (by rw [up]; exact hs)
    have h₂ := hc (C.node .lower t) (by rw [lo]; exact hs)
    rw [sideMean,h₁,h₂]; ring
  unfold cellMean
  rw [setAverage_congr_fun measurableSet_Icc he, setAverage_const
    (by simp [Real.volume_Icc,hab]) (by simp [Real.volume_Icc])]

/-- Positive inverse-square capacity for the actual finite-flight measure. -/
theorem escape_energy_floor (ht : FiniteWidthResistance C.width) :
    ∃ b > C.A, ∃ η > (0 : ℝ), ∀ f : C.State → ℝ, Measurable f →
      (∀ z, f z ∈ Icc 0 1) → (∀ z, z.val.1 ≤ b → f z = 1) →
      (∃ R, ∀ z, R ≤ z.val.1 → f z = 0) → ENNReal.ofReal η ≤ 4 * flightEnergy C.J f := by
  obtain ⟨a₀,ha₀,M,hl,hu⟩ := C.geometry.tail
  obtain ⟨a,δ,η,ha,haa,hd,hd',hM,hη,hlim,hfloor⟩ := positive_energy_with_cell_spacing
    (A := C.A) hl hu (fun t ht ↦ C.geometry.ordered t (ha₀.trans_le ht)) ht
  let x := tailSection a δ C.width
  have hg (s : ℝ) (hs : a ≤ s) : 0 < C.width s := half_pos (sub_pos.2 (C.geometry.ordered s (ha.trans_le hs)))
  have hm : StrictMono x := tailSection_strictMono hd hg
  refine ⟨x 1,ha.trans_le (tailSection_ge hd hg 1),η,hη,?_⟩
  intro f hf hb hone hz
  let U := f ∘ C.node .upper
  let L := f ∘ C.node .lower
  have hmem (n : ℕ) := C.sideMean_memLp hf hb (x n) (x (n+1))
  have mean (n : ℕ) := C.sideMean_constant (f := f) (ha.trans_le (tailSection_ge hd hg n))
    (hm (Nat.lt_succ_self n))
  obtain ⟨R,hR⟩ := hz
  obtain ⟨n,hn⟩ := ((tendsto_atTop.1 hlim R)).exists
  exact (hfloor U L hmem (mean 0 1 fun z hz ↦ hone z hz.2) n
    (mean n 0 fun z hz ↦ hR z (hn.trans hz.1))).trans
      (C.adjacent_cost_le_energy ha (hl.mono (Ici_subset_Ici.2 haa)) (hu.mono (Ici_subset_Ici.2 haa)) hd hd' hM hf)

end
end LambertianBilliards.TwoWallChannel

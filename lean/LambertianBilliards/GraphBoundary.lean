module

public import LambertianBilliards.GraphModel

/-! The left face and the two graph faces, with their common boundary state space. -/

@[expose] public section
open Set Real Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace LambertianBilliards

structure TwoWallChannel where
  A : ℝ
  lower : ℝ → ℝ
  upper : ℝ → ℝ
  geometry : GraphChannelHypotheses A lower upper
  lowerMeas : Measurable lower
  upperMeas : Measurable upper

namespace TwoWallChannel
noncomputable section
variable (C : TwoWallChannel)

/-- Symmetric walls that are Lipschitz up to the finite left face. -/
def centeredLipschitz (A : ℝ) (g : ℝ → ℝ) {K : ℝ≥0} (hm : Measurable g)
    (hp : ∀ x > A, 0 < g x) (hg : LipschitzOnWith K g (Ici A)) : TwoWallChannel := by
  have localLip {f : ℝ → ℝ} (hf : LipschitzOnWith K f (Ici A)) : LocallyLipschitzOn (Ioi A) f :=
    fun _ _ ↦ ⟨K, Ioi A, self_mem_nhdsWithin, hf.mono Ioi_subset_Ici_self⟩
  have var {f : ℝ → ℝ} (hf : LipschitzOnWith K f (Ici A)) (b : ℝ) (hb : A < b) :
      BoundedVariationOn f (Ioc A b) :=
    (hf.locallyBoundedVariationOn A b le_rfl hb.le).mono (fun _ h ↦ ⟨h.1.le, h.1.le, h.2⟩)
  have ht : Ici (A + 1) ⊆ Ici A := Ici_subset_Ici.2 (by linarith)
  exact ⟨A, -g, g, ⟨fun x hx ↦ neg_lt_self (hp x hx), localLip hg.neg, localLip hg,
    var hg.neg, var hg, A + 1, by linarith, K, hg.neg.mono ht, hg.mono ht⟩, hm.neg, hm⟩

abbrev D := graphChannel C.A C.lower C.upper
abbrev State := Boundary C.D
abbrev P := graphFiniteKernel C.geometry.open_channel C.upperMeas
abbrev L := Function.rightLim C.lower C.A
abbrev U := Function.rightLim C.upper C.A

theorem wall_boundary {x y : ℝ} (hx : C.A < x) :
    (x, y) ∈ frontier C.D ↔ y = C.lower x ∨ y = C.upper x := by
  have hlow := C.geometry.localLower.continuousOn.continuousAt (Ioi_mem_nhds hx)
  have hupp := C.geometry.localUpper.continuousOn.continuousAt (Ioi_mem_nhds hx)
  have hg := C.geometry.ordered x hx
  constructor
  · intro h
    obtain ⟨p, hmem, hp⟩ := mem_closure_iff_seq_limit.1 h.1
    have hX := (continuous_fst.tendsto (x, y)).comp hp
    have hY := (continuous_snd.tendsto (x, y)).comp hp
    have hl := le_of_tendsto_of_tendsto' (hlow.tendsto.comp hX) hY (fun n ↦ (hmem n).2.1.le)
    have hu := le_of_tendsto_of_tendsto' hY (hupp.tendsto.comp hX) (fun n ↦ (hmem n).2.2.le)
    by_contra! hn
    exact h.2 (C.geometry.open_channel.interior_eq ▸
      (show (x, y) ∈ C.D from ⟨hx, lt_of_le_of_ne hl hn.1.symm, lt_of_le_of_ne hu hn.2⟩))
  · intro hy
    have hi : Ioo (C.lower x) (C.upper x) ⊆ (Prod.mk x) ⁻¹' closure C.D :=
      fun y hy ↦ subset_closure ⟨hx, hy.1, hy.2⟩
    have hc := closure_minimal hi (isClosed_closure.preimage (continuous_const.prodMk continuous_id))
    rw [closure_Ioo hg.ne] at hc
    rcases hy with rfl | rfl
    · exact ⟨hc ⟨le_rfl, hg.le⟩, fun h ↦ (interior_subset h).2.1.false⟩
    · exact ⟨hc ⟨hg.le, le_rfl⟩, fun h ↦ (interior_subset h).2.2.false⟩

theorem abscissa_ge (z : C.State) : C.A ≤ z.val.1 := by
  have h : C.D ⊆ {p : Plane | C.A ≤ p.1} := fun _ hp ↦ hp.1.le
  exact closure_minimal h (isClosed_le continuous_const continuous_fst) z.property.1

inductive Face | upper | lower | left
  deriving DecidableEq, Fintype

def leftPatch : ReflectingPatch C.D where
  domain := Ioo C.L C.U
  domainMeas := measurableSet_Ioo
  point := Prod.mk C.A
  pointMeas := measurable_prodMk_left
  tangent _ := (0, 1)
  tangentMeas := measurable_const
  dx := fun x _ ↦ hasDerivAt_const x _
  dy := fun x _ ↦ hasDerivAt_id x
  regular := by intros; norm_num
  injective := fun _ _ _ _ e ↦ congrArg Prod.snd e
  sign := 1
  sign_sq := by norm_num
  outside := fun _ _ h ↦ lt_irrefl _ h.1
  inward := by
    intro y hy w h
    have hh := (h.2 (show (1 / 2 : ℝ) ∈ Ioo 0 1 by constructor <;> norm_num)).1
    change C.A < C.A + 1 / 2 * (w.1 - C.A) at hh
    change 0 ≤ 1 * ((w.1 - C.A) * 1 - _ * 0)
    linarith

def patch : Face → ReflectingPatch C.D
  | .upper => upperGraphPatch C.A C.lower C.upper C.upperMeas
  | .lower => lowerGraphPatch C.A C.lower C.upper C.lowerMeas
  | .left => C.leftPatch

theorem patch_boundary (i : Face) {x : ℝ} (hx : x ∈ (C.patch i).domain) :
    (C.patch i).point x ∈ frontier C.D := by
  cases i with
  | upper => exact (C.wall_boundary hx.1).2 (Or.inr rfl)
  | lower => exact (C.wall_boundary hx.1).2 (Or.inl rfl)
  | left => exact C.geometry.left_face.2 ⟨hx.1.le, hx.2.le⟩

def basePoint : C.State :=
  ⟨(C.A + 1, C.upper (C.A + 1)), (C.wall_boundary (lt_add_of_pos_right _ zero_lt_one)).2 (Or.inr rfl)⟩

open Classical in
def node (i : Face) (x : ℝ) : C.State :=
  if hx : x ∈ (C.patch i).domain then ⟨_, C.patch_boundary i hx⟩ else C.basePoint

theorem node_val (i : Face) {x : ℝ} (hx : x ∈ (C.patch i).domain) :
    (C.node i x).val = (C.patch i).point x := by simp [node, hx]

theorem node_meas (i : Face) : Measurable (C.node i) := by
  classical
  apply Measurable.subtype_mk
  have he : (fun x ↦ (C.node i x).val) =
      (C.patch i).domain.piecewise (C.patch i).point (fun _ ↦ C.basePoint.val) := by
    funext x; by_cases h : x ∈ (C.patch i).domain <;> simp [node, h]
  change Measurable (fun x ↦ (C.node i x).val)
  rw [he]; exact (C.patch i).pointMeas.piecewise (C.patch i).domainMeas measurable_const

theorem node_image (i : Face) {B : Set ℝ} (h : B ⊆ (C.patch i).domain) :
    C.node i '' B = Subtype.val ⁻¹' ((C.patch i).point '' B) := by
  ext w
  constructor
  · rintro ⟨x,hx,rfl⟩; exact ⟨x,hx,(C.node_val i (h hx)).symm⟩
  · rintro ⟨x,hx,he⟩; exact ⟨x,hx,Subtype.ext ((C.node_val i (h hx)).trans he)⟩

theorem point_image_meas (i : Face) {B : Set ℝ} (hB : MeasurableSet B)
    (h : B ⊆ (C.patch i).domain) : MeasurableSet ((C.patch i).point '' B) :=
  hB.image_of_continuousOn_injOn (fun _ hx ↦ ((C.patch i).contAt (h hx)).continuousWithinAt)
    ((C.patch i).injective.mono h)

theorem node_image_meas (i : Face) {B : Set ℝ} (hB : MeasurableSet B)
    (h : B ⊆ (C.patch i).domain) : MeasurableSet (C.node i '' B) :=
  C.node_image i h ▸ measurable_subtypeVal (C.point_image_meas i hB h)

def patchSet (i : Face) := C.node i '' (C.patch i).domain

theorem patchSet_meas (i : Face) : MeasurableSet (C.patchSet i) :=
  C.node_image_meas i (C.patch i).domainMeas Subset.rfl

def tag (z : C.State) : Face :=
  if z.val.1 = C.A then .left else if z.val.2 = C.upper z.val.1 then .upper else .lower

theorem tag_node (i : Face) {x : ℝ} (h : x ∈ (C.patch i).domain) : C.tag (C.node i x) = i := by
  unfold tag; rw [C.node_val i h]
  cases i with
  | upper => simp [patch, upperGraphPatch, graphArc, h.1.ne']
  | lower => simp [patch, lowerGraphPatch, graphArc, h.1.ne', (C.geometry.ordered x h.1).ne]
  | left => simp [patch, leftPatch]

theorem patchSets_disjoint : Pairwise (Function.onFun Disjoint C.patchSet) := by
  intro i j h
  exact Set.disjoint_left.2 (fun z ⟨x,hx,ex⟩ ⟨y,hy,ey⟩ ↦ h
    ((C.tag_node i hx).symm.trans ((congrArg C.tag (ex.trans ey.symm)).trans (C.tag_node j hy))))

theorem patch_direction (i : Face) {x : ℝ} (hx : x ∈ (C.patch i).domain) (θ : ℝ) :
    graphDirection C.A C.lower C.upper (C.node i x, θ) =
      frameDir ((C.patch i).tangent x) (C.patch i).sign θ := by
  have hz := C.node_val i hx
  cases i with
  | upper => exact graphDirection_at_upper C.upperMeas hx.1 hz θ
  | lower => exact graphDirection_at_lower C.lowerMeas hx.1 (C.geometry.ordered x hx.1) hz θ
  | left => simp [graphDirection, hz, patch, leftPatch]

theorem chart_row (i j : Face) {x : ℝ} (hx : x ∈ (C.patch i).domain)
    {B : Set ℝ} (hB : MeasurableSet B) (hdom : B ⊆ (C.patch j).domain) :
    ENNReal.ofReal ((C.patch i).speed x) * C.P (C.node i x) (C.node j '' B) =
      ∫⁻ y in B, patchInteraction (C.patch i) (C.patch j) x y := by
  rw [C.node_image j hdom, graphFiniteKernel_patch C.geometry.open_channel C.upperMeas
    (C.patch i) (C.node_val i hx) (C.patch_direction i hx) (C.point_image_meas j hB hdom)]
  exact finite_patch_row C.geometry.open_channel _ _ hx hB hdom

end
end TwoWallChannel
end LambertianBilliards

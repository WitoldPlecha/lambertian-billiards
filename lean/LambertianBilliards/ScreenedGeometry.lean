module

public import LambertianBilliards.GraphRecurrence
public import LambertianBilliards.LocalGraphDensity
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! A width-preserving vertical displacement which prevents long chords on the tail. -/

@[expose] public section
open Set Filter Real MeasureTheory
open scoped Topology NNReal ENNReal
namespace LambertianBilliards.TwoWallChannel
noncomputable section

private theorem variation_add {f h : ℝ → ℝ} {s : Set ℝ} (hf : BoundedVariationOn f s)
    (hh : BoundedVariationOn h s) : BoundedVariationOn (fun x ↦ f x + h x) s := by
  apply ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hf,hh⟩)
  apply iSup_le
  rintro ⟨n,u,hm,hs⟩
  calc
    _ ≤ ∑ i ∈ Finset.range n, (edist (f (u (i+1))) (f (u i)) + edist (h (u (i+1))) (h (u i))) :=
      Finset.sum_le_sum fun i _ ↦ edist_add_add_le _ _ _ _
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      exact add_le_add (eVariationOn.sum_le_of_monotoneOn_Iic (hm.monotoneOn _) (fun i _ ↦ hs i))
        (eVariationOn.sum_le_of_monotoneOn_Iic (hm.monotoneOn _) (fun i _ ↦ hs i))

/-- Conditions on the half-width alone, on the physical half-line. -/
structure WidthProfile (A : ℝ) (g : ℝ → ℝ) : Prop where
  positive : ∀ x > A, 0 < g x
  localLip : LocallyLipschitzOn (Ioi A) g
  variation : ∀ b > A, BoundedVariationOn g (Ioc A b)
  tail : ∃ a > A, ∃ K : ℝ≥0, LipschitzOnWith K g (Ici a)

private theorem WidthProfile.transfer {A : ℝ} {f g : ℝ → ℝ} (hf : WidthProfile A f)
    (he : EqOn f g (Ioi A)) : WidthProfile A g := by
  have transferLip {s : Set ℝ} {K : ℝ≥0} (hs : s ⊆ Ioi A) (h : LipschitzOnWith K f s) :
      LipschitzOnWith K g s := fun x hx y hy ↦ by
    rw [← he (hs hx), ← he (hs hy)]
    exact h hx hy
  obtain ⟨a, ha, K, hK⟩ := hf.tail
  refine ⟨fun x hx ↦ he hx ▸ hf.positive x hx, ?_, ?_, a, ha, K,
    transferLip (fun _ hx ↦ ha.trans_le hx) hK⟩
  · intro x hx
    obtain ⟨k, s, hs, hk⟩ := hf.localLip hx
    exact ⟨k, s ∩ Ioi A, inter_mem hs self_mem_nhdsWithin,
      transferLip inter_subset_right (hk.mono inter_subset_left)⟩
  · intro b hb
    change eVariationOn g (Ioc A b) ≠ ⊤
    have same : EqOn f g (Ioc A b) := fun _ hx ↦ he hx.1
    rw [← eVariationOn.congr same]
    exact hf.variation b hb

theorem widthProfile (C : TwoWallChannel) : WidthProfile C.A C.width := by
  obtain ⟨a, ha, K, hl, hu⟩ := C.geometry.tail
  refine ⟨fun x hx ↦ half_pos (sub_pos.2 (C.geometry.ordered x hx)), ?_, ?_,
    a, ha, K, halfWidth_lipschitzOn hl hu⟩
  · intro x hx
    obtain ⟨k, s, hs, hk⟩ := C.geometry.localLower hx
    obtain ⟨j, t, ht, hj⟩ := C.geometry.localUpper hx
    exact ⟨max k j, s ∩ t, inter_mem hs ht, halfWidth_lipschitzOn
      ((hk.mono inter_subset_left).weaken (le_max_left ..))
      ((hj.mono inter_subset_right).weaken (le_max_right ..))⟩
  · intro b hb
    have hneg := (LipschitzWith.id (α := ℝ)).neg.comp_boundedVariationOn
      (C.geometry.variationLower b hb)
    have hsum := variation_add (C.geometry.variationUpper b hb) hneg
    have hhalf := (lipschitzWith_smul (2 : ℝ)⁻¹ (β := ℝ)).comp_boundedVariationOn hsum
    change BoundedVariationOn (fun x ↦ (C.upper x - C.lower x) / 2) (Ioc C.A b)
    simpa only [Function.comp_def, Pi.neg_apply, id_eq, smul_eq_mul,
      sub_eq_add_neg, div_eq_inv_mul] using hhalf

/-- Symmetric walls with the prescribed measurable half-width, allowing a cusp at the face. -/
def WidthProfile.centered {A : ℝ} {g : ℝ → ℝ} (hg : WidthProfile A g) (hm : Measurable g) :
    TwoWallChannel where
  A := A
  lower := -g
  upper := g
  lowerMeas := hm.neg
  upperMeas := hm
  geometry := by
    obtain ⟨a, ha, K, hk⟩ := hg.tail
    refine ⟨fun x hx ↦ neg_lt_self (hg.positive x hx), ?_, hg.localLip,
      fun b hb ↦ (LipschitzWith.id (α := ℝ)).neg.comp_boundedVariationOn (hg.variation b hb),
      hg.variation, a, ha, K, hk.neg, hk⟩
    intro x hx
    obtain ⟨k, s, hs, h⟩ := hg.localLip hx
    exact ⟨k, s, hs, h.neg⟩

/-- Exact characterization of the widths in Theorem 1(iii). Values at and to the left
of the face are immaterial, including for measurability. -/
theorem realizable_width_iff {A : ℝ} {g : ℝ → ℝ} :
    (∃ C : TwoWallChannel, C.A = A ∧ EqOn C.width g (Ioi A)) ↔ WidthProfile A g := by
  constructor
  · rintro ⟨C, rfl, he⟩
    exact C.widthProfile.transfer he
  · intro hg
    classical
    let v := (Ioi A).piecewise g (fun _ ↦ 0)
    have he : EqOn v g (Ioi A) := fun x hx ↦ by simp [v, hx]
    have hm : Measurable v :=
      hg.localLip.continuousOn.measurable_piecewise continuousOn_const measurableSet_Ioi
    exact ⟨(hg.transfer he.symm).centered hm, rfl,
      (show EqOn (halfWidth (-v) v) g (Ioi A) by rwa [halfWidth_symmetric])⟩

private def displace (C : TwoWallChannel) {h : ℝ → ℝ} {K : ℝ≥0} (hh : LipschitzWith K h) :
    TwoWallChannel where
  A := C.A
  lower := fun x ↦ C.lower x + h x
  upper := fun x ↦ C.upper x + h x
  lowerMeas := C.lowerMeas.add hh.continuous.measurable
  upperMeas := C.upperMeas.add hh.continuous.measurable
  geometry := by
    have hv (b : ℝ) : BoundedVariationOn h (Ioc C.A b) := by
      apply (hh.locallyBoundedVariationOn univ C.A b (mem_univ _) (mem_univ _)).mono
      exact fun _ hx ↦ ⟨mem_univ _,hx.1.le,hx.2⟩
    obtain ⟨a,ha,M,hl,hu⟩ := C.geometry.tail
    exact ⟨fun x hx ↦ add_lt_add_left (C.geometry.ordered x hx) _,
      C.geometry.localLower.add hh.locallyLipschitz.locallyLipschitzOn,
      C.geometry.localUpper.add hh.locallyLipschitz.locallyLipschitzOn,
      fun b hb ↦ variation_add (C.geometry.variationLower b hb) (hv b),
      fun b hb ↦ variation_add (C.geometry.variationUpper b hb) (hv b),
      a,ha,M+K,hl.add hh.lipschitzOnWith,hu.add hh.lipschitzOnWith⟩

private theorem chord_at {C : TwoWallChannel} {p q : Plane} (hc : clearChord C.D p q)
    {x : ℝ} (hp : p.1 < x) (hq : x < q.1) :
    let y := p.2 + (x-p.1) / (q.1-p.1) * (q.2-p.2)
    C.lower x < y ∧ y < C.upper x := by
  have hd : 0 < q.1-p.1 := sub_pos.2 (hp.trans hq)
  have h := hc.2 (show (x-p.1)/(q.1-p.1) ∈ Ioo 0 1 from
    ⟨div_pos (sub_pos.2 hp) hd,(div_lt_one hd).2 (by linarith)⟩)
  have he : (ray (p,q-p) ((x-p.1)/(q.1-p.1))).1 = x := by
    change p.1 + _ * (q.1-p.1) = x
    field_simp; ring
  have bounds := h.2
  rw [he] at bounds
  exact bounds

private theorem blocked_cell {C : TwoWallChannel} {p q : Plane} (ch : clearChord C.D p q)
    {u v : ℝ} (huv : u < v) (l : C.upper u < C.lower ((u + v) / 2))
    (r : C.upper v < C.lower ((u + v) / 2)) (hp : p.1 < u) (hq : v < q.1) : False := by
  let y := fun x ↦ p.2 + (x-p.1)/(q.1-p.1)*(q.2-p.2)
  have hu : y u < C.lower ((u + v) / 2) := (chord_at ch hp (huv.trans hq)).2.trans l
  have hv : y v < C.lower ((u + v) / 2) := (chord_at ch (hp.trans huv) hq).2.trans r
  have hm : C.lower ((u + v) / 2) < y ((u + v) / 2) :=
    (chord_at ch (by linarith) (by linarith)).1
  have he : y ((u + v) / 2) = (y u + y v)/2 := by dsimp [y]; ring
  linarith

/-- On each grid cell the distance to the grid is the triangular function of its endpoints. -/
theorem infDist_grid_on_cell {x : ℕ → ℝ} (hm : Monotone x) (i : ℕ) {y : ℝ}
    (hy : x i ≤ y) (hy' : y ≤ x (i + 1)) :
    Metric.infDist y (range x) = min (y - x i) (x (i + 1) - y) := by
  apply le_antisymm
  · apply le_min
    · simpa only [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hy)] using
        (Metric.infDist_le_dist_of_mem (x := y) (mem_range_self i) : _ ≤ dist y (x i))
    · simpa only [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hy'), neg_sub] using
        (Metric.infDist_le_dist_of_mem (x := y) (mem_range_self (i + 1)) : _ ≤ dist y (x (i + 1)))
  · apply (Metric.le_infDist (range_nonempty x)).2
    rintro _ ⟨j, rfl⟩
    rw [Real.dist_eq]
    rcases le_or_gt j i with h | h
    · have hj := hm h
      rw [abs_of_nonneg (sub_nonneg.2 (hj.trans hy))]
      exact (min_le_left _ _).trans (sub_le_sub_left hj _)
    · have hj := hm (show i + 1 ≤ j from h)
      rw [abs_of_nonpos (sub_nonpos.2 (hy'.trans hj)), neg_sub]
      exact (min_le_right _ _).trans (sub_le_sub_right hj _)

/-- Some realization of this exact width has no chord crossing two tail sections farther
apart than the smaller of their half-widths. The finite left endpoint is preserved. -/
theorem exists_short_chord_realization (C : TwoWallChannel) :
    ∃ E : TwoWallChannel, E.A = C.A ∧ E.width = C.width ∧ ∃ a > E.A,
      ∀ s ≥ a, ∀ t > s, ∀ p q : Plane, clearChord E.D p q → p.1 < s → t < q.1 →
        t-s ≤ min (E.width s) (E.width t) := by
  obtain ⟨a,ha,M,hl,hu⟩ := C.geometry.tail
  let g := C.width
  have hg (y : ℝ) (hy : a ≤ y) : 0 < g y :=
    half_pos (sub_pos.2 (C.geometry.ordered y (ha.trans_le hy)))
  have hLip := halfWidth_lipschitzOn hl hu
  let δ := 1 / (16 * (1 + (M : ℝ)))
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hδ : δ ≤ 1/16 := by
    dsimp [δ]; apply (div_le_div_iff₀ (by positivity) (by norm_num)).2; linarith [M.coe_nonneg]
  have hM : (M : ℝ) * δ ≤ 1/16 := by
    dsimp [δ]; rw [mul_one_div]; apply (div_le_div_iff₀ (by positivity) (by norm_num)).2; linarith
  let x := tailSection a δ g
  have hx (n : ℕ) : a ≤ x n := tailSection_ge hd hg n
  have mono : StrictMono x := tailSection_strictMono hd hg
  let K := 8/δ
  let h := fun y ↦ K * Metric.infDist y (range x)
  have hKl : LipschitzWith (‖K‖₊ * 1) h :=
    (lipschitzWith_smul K (β := ℝ)).comp (Metric.lipschitz_infDist_pt (range x))
  let E := C.displace hKl
  have hw : E.width = g := by funext y; dsimp [E,displace,width,halfWidth,g]; ring
  refine ⟨E,rfl,hw,a,ha,?_⟩
  have node (n : ℕ) : h (x n) = 0 := by simp [h,Metric.infDist_zero_of_mem (mem_range_self n)]
  have barrier (n : ℕ) :
      E.upper (x n) < E.lower ((x n+x (n+1))/2) ∧
      E.upper (x (n+1)) < E.lower ((x n+x (n+1))/2) := by
    let m := (x n+x (n+1))/2
    let W := g (x n)
    have hW : 0 < W := hg _ (hx n)
    have step : x (n+1) = x n + δ * W := rfl
    have hn : x n < x (n+1) := mono (Nat.lt_succ_self n)
    have hm : x n ≤ m := by dsimp [m]; linarith
    have hm' : m ≤ x (n+1) := by dsimp [m]; linarith
    have lift : h m = 4 * W := by
      change (8 / δ) * Metric.infDist m (range x) = 4 * W
      rw [infDist_grid_on_cell mono.monotone n hm hm']
      have leftDist : m - x n = δ * W / 2 := by dsimp [m]; rw [step]; ring
      have rightDist : x (n+1) - m = δ * W / 2 := by dsimp [m]; rw [step]; ring
      rw [leftDist, rightDist, min_self]
      field_simp [hd.ne']
      ring
    have dup := hu.dist_le_mul (x (n+1)) (hx _) (x n) (hx _)
    have dlo := hl.dist_le_mul m ((hx n).trans hm) (x n) (hx _)
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.2 hn.le)] at dup
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.2 hm)] at dlo
    have span : (M : ℝ)*(x (n+1)-x n) ≤ W/16 := by
      rw [step,add_sub_cancel_left,← mul_assoc]
      linarith [mul_le_mul_of_nonneg_right hM hW.le]
    have d₁ := (le_abs_self _).trans (dup.trans span)
    have d₂ := (neg_abs_le _).trans' (neg_le_neg (dlo.trans ((mul_le_mul_of_nonneg_left
      (sub_le_sub_right hm' _) M.coe_nonneg).trans span)))
    have gap : C.upper (x n)-C.lower (x n) = 2*W := by dsimp [W,g,width,halfWidth]; ring
    change C.upper (x n)+h (x n) < C.lower m+h m ∧ C.upper (x (n+1))+h (x (n+1)) < C.lower m+h m
    rw [node,node]; constructor <;> linarith
  intro s hs t ht p q ch hp hq
  obtain ⟨n,_,hn,hn'⟩ := (tailSection_tendsto hd hg hLip.continuousOn).exists_le_lt_succ
    (show x 0 ≤ s from hs)
  have hend : t < x (n+2) := by
    by_contra! bad
    exact blocked_cell ch (mono (Nat.lt_succ_self (n+1))) (barrier (n+1)).1 (barrier (n+1)).2
      (hp.trans hn') (bad.trans_lt hq)
  have span := two_tailSection_span hd hg hLip (show (M : ℝ)*δ ≤ 1 by linarith) n
  change x (n+2)-x n ≤ 3*δ*g (x n) at span
  have hW := hg _ (hx n)
  have near (y : ℝ) (hy : x n ≤ y) (hy' : y ≤ x (n+2)) : t-s ≤ g y := by
    have d := hLip.dist_le_mul y ((hx n).trans hy) (x n) (hx n)
    change dist (g y) (g (x n)) ≤ _ at d
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.2 hy)] at d
    have e := d.trans (mul_le_mul_of_nonneg_left ((sub_le_sub_right hy' _).trans span) M.coe_nonneg)
    have me : (M : ℝ)*(3*δ*g (x n)) ≤ 3/16*g (x n) := by
      calc _ = 3*((M : ℝ)*δ)*g (x n) := by ring
           _ ≤ _ := by gcongr; linarith
    have hh := (neg_le_neg (e.trans me)).trans (neg_abs_le _)
    nlinarith [mul_le_mul_of_nonneg_right hδ hW.le]
  rw [hw]
  exact le_min (near s hn (ht.trans hend).le) (near t (hn.trans ht.le) hend.le)

end
end LambertianBilliards.TwoWallChannel

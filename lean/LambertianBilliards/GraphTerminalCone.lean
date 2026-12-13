module

public import LambertianBilliards.GraphPhysicalEscape

/-! An open cone of forward slopes gives a uniform chance of a final ray on a convex tail. -/

@[expose] public section
open Set Real Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace LambertianBilliards

/-- If every open interval of width `d` inside `[lo, hi]` has positive mass under
a finite measure without point masses, their masses have a common positive lower bound. -/
theorem uniform_interval_mass (ν : Measure ℝ) [IsFiniteMeasure ν] [NullSingletonClass ν]
    {lo hi d : ℝ} (hd : 0 < d) (hfit : d ≤ hi - lo)
    (hpos : ∀ b ∈ Icc lo (hi - d), 0 < ν (Ioo b (b + d))) :
    ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ b ∈ Icc lo (hi - d), ε ≤ ν (Ioo b (b + d)) := by
  let G := fun x : ℝ ↦ ∫ _ in lo..x, (1 : ℝ) ∂ν
  have hint : Integrable (fun _ : ℝ ↦ (1 : ℝ)) ν := integrable_const _
  have hG : Continuous G := hint.continuous_primitive lo
  have mass (b : ℝ) : ENNReal.ofReal (G (b + d) - G b) = ν (Ioo b (b + d)) := by
    dsimp only [G]
    rw [intervalIntegral.integral_interval_sub_left hint.intervalIntegrable hint.intervalIntegrable,
      intervalIntegral.integral_of_le (by linarith : b ≤ b + d), integral_Ioc_eq_integral_Ioo]
    simp
  have hcont : Continuous (fun b ↦ G (b + d) - G b) :=
    (hG.comp (continuous_id.add_const d)).sub hG
  obtain ⟨z, hz, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.2 (by linarith : lo ≤ hi - d)) hcont.continuousOn
  refine ⟨ν (Ioo z (z + d)), hpos z hz, fun b hb ↦ ?_⟩
  rw [← mass z, ← mass b]
  exact ENNReal.ofReal_le_ofReal (hmin hb)

end LambertianBilliards

namespace LambertianBilliards.TwoWallChannel
noncomputable section
variable (C : TwoWallChannel)

private theorem cosine_window {d : ℝ} (hd : 0 < d) (hπ : d < π) :
    ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ l r : ℝ, -(π/2) ≤ l → r ≤ π/2 → r-l = d →
      ε ≤ lambertAngleLaw (Ioo l r) := by
  let : NullSingletonClass lambertAngleLaw := ⟨fun x ↦ lambert_ac (measure_singleton x)⟩
  have hpos (b : ℝ) (hb : b ∈ Icc (-(π/2)) (π/2-d)) :
      0 < lambertAngleLaw (Ioo b (b+d)) := by
    have hr : b+d ≤ π/2 := by linarith [hb.2]
    rw [lambert_interval hb.1 hr (by linarith)]
    exact ENNReal.ofReal_pos.2 (half_pos (sub_pos.2 (strictMonoOn_sin
      ⟨hb.1, by linarith⟩ ⟨by linarith [hb.1], hr⟩ (by linarith))))
  obtain ⟨ε, hε, hbound⟩ := uniform_interval_mass lambertAngleLaw hd (by linarith) hpos
  refine ⟨ε, hε, fun l r hl hr hwidth ↦ ?_⟩
  rw [show r = l+d by linarith]
  exact hbound l ⟨hl, by linarith⟩

theorem upper_frame_angleVector (m θ : ℝ) :
    frameDir (1,m) 1 θ = angleVector (arctan m + θ - π/2) := by
  ext <;> simp [frameDir,angleVector,vecLen,cos_sub_pi_div_two,sin_sub_pi_div_two,
    sin_add,cos_add,sin_arctan,cos_arctan] <;> ring

private theorem frame_lower (m θ : ℝ) :
    frameDir (1,m) (-1) θ = angleVector (arctan m + π/2 - θ) := by
  ext <;> simp [frameDir,angleVector,vecLen,cos_sub,sin_sub,sin_add,cos_add,sin_arctan,cos_arctan] <;> ring

/-- Supporting slopes which hold for every forward increment. -/
def ForwardCone (a l u : ℝ) : Prop :=
  ∀ x ≥ a, ∀ t > x, C.lower t ≤ C.lower x + (t-x)*l ∧ C.upper x + (t-x)*u ≤ C.upper t

theorem cone_ray {a l u x y α : ℝ} (hc : C.ForwardCone a l u) (hx : a ≤ x) (hA : C.A < x)
    (hy : y ∈ Icc (C.lower x) (C.upper x)) (hα : α ∈ Ioo (arctan l) (arctan u)) :
    exitLength C.D ((x,y),angleVector α) = ⊤ := by
  have hangle : α ∈ Ioo (-(π/2)) (π/2) := ⟨(neg_pi_div_two_lt_arctan l).trans hα.1,
    hα.2.trans (arctan_lt_pi_div_two u)⟩
  have hcos := cos_pos_of_mem_Ioo hangle
  have hl : l < tan α := by
    rw [← tan_arctan l]; exact strictMonoOn_tan (arctan_mem_Ioo _) hangle hα.1
  have hu : tan α < u := by
    rw [← tan_arctan u]; exact strictMonoOn_tan hangle (arctan_mem_Ioo _) hα.2
  rw [tan_eq_sin_div_cos,lt_div_iff₀ hcos] at hl
  rw [tan_eq_sin_div_cos,div_lt_iff₀ hcos] at hu
  apply exitLength_eq_top_iff.2; intro t ht
  have hxt : x < x+t*cos α := lt_add_of_pos_right _ (mul_pos ht hcos)
  obtain ⟨h₁,h₂⟩ := hc x hx _ hxt
  change C.A < x + t*cos α ∧ C.lower (x+t*cos α) < y+t*sin α ∧ y+t*sin α < C.upper (x+t*cos α)
  refine ⟨hA.trans hxt,?_,?_⟩
  · nlinarith [mul_lt_mul_of_pos_left hl ht,hy.1]
  · nlinarith [mul_lt_mul_of_pos_left hu ht,hy.2]

theorem cone_uniform_loss {a l u : ℝ} (ha : C.A < a) (hlu : l < u) (hc : C.ForwardCone a l u)
    (hl : ConvexOn ℝ (Ici a) C.lower) (hu : ConcaveOn ℝ (Ici a) C.upper) :
    ∃ q : ℝ≥0∞, q < 1 ∧ ∀ w ∈ C.Regular, a ≤ w.val.1 → C.P w univ ≤ q := by
  let L := arctan l
  let U := arctan u
  have hLU : L < U := arctan_strictMono hlu
  obtain ⟨ε,hε,hw⟩ := cosine_window (sub_pos.2 hLU)
    (show U-L < π by linarith [arctan_lt_pi_div_two u,neg_pi_div_two_lt_arctan l])
  refine ⟨1-ε,ENNReal.sub_lt_self (by norm_num) (by norm_num) hε.ne',?_⟩
  intro w hreg hx
  let dir := graphDirection C.A C.lower C.upper
  let E := {θ | flightLength dir (w,θ) = ⊤}
  have he : C.P w univ + lambertAngleLaw E = 1 := finiteFlightKernel_mass_add_terminal
    C.geometry.open_channel (measurable_graphDirection C.upperMeas) (Kernel.const _ lambertAngleLaw) w
    (C.regular_inward hreg)
  suffices hh : ε ≤ lambertAngleLaw E by
    have ht : lambertAngleLaw E ≠ ⊤ := measure_ne_top _ _
    calc
      _ = (C.P w univ + lambertAngleLaw E) - lambertAngleLaw E := (ENNReal.add_sub_cancel_right ht).symm
      _ = 1 - lambertAngleLaw E := by rw [he]
      _ ≤ _ := tsub_le_tsub_left hh _
  obtain ⟨i,x,hd,rfl⟩ := mem_iUnion.1 hreg
  rw [C.node_val i hd] at hx
  have hP := C.geometry.ordered x
  cases i with
  | left => exact (ha.not_ge hx).elim
  | upper =>
    change a ≤ x at hx
    let d := deriv C.upper x
    have hs := le_wall_tangent hu hx (y := x+1) (by change a ≤ x+1; linarith) hd.2
    have hd' : u ≤ d := by dsimp [d]; linarith [(hc x hx (x+1) (by linarith)).2]
    have hτ : U ≤ arctan d := arctan_strictMono.monotone hd'
    let b := L-arctan d+π/2
    let c := U-arctan d+π/2
    apply (hw b c (by dsimp [b,L]; linarith [neg_pi_div_two_lt_arctan l,arctan_lt_pi_div_two d])
      (by dsimp [c]; linarith) (by dsimp [b,c]; ring)).trans
    apply measure_mono; intro θ hθ
    change exitLength C.D ((C.node .upper x).val,dir (C.node .upper x,θ)) = ⊤
    rw [C.node_val .upper hd]; dsimp only [dir]; rw [C.patch_direction .upper hd]
    change exitLength C.D ((x,C.upper x),frameDir (1,d) 1 θ) = ⊤
    rw [upper_frame_angleVector]
    apply C.cone_ray hc hx hd.1 ⟨(hP hd.1).le,le_rfl⟩
    change L < _ ∧ _ < U; rcases hθ with ⟨h₁,h₂⟩; dsimp [b,c] at h₁ h₂; constructor <;> linarith
  | lower =>
    change a ≤ x at hx
    let d := deriv C.lower x
    have hs := le_wall_tangent hl.neg hx (y := x+1) (by change a ≤ x+1; linarith) hd.2.neg
    simp only [Pi.neg_apply,deriv.neg] at hs
    have hd' : d ≤ l := by dsimp [d]; linarith [(hc x hx (x+1) (by linarith)).1]
    have hτ : arctan d ≤ L := arctan_strictMono.monotone hd'
    let b := arctan d+π/2-U
    let c := arctan d+π/2-L
    apply (hw b c (by dsimp [b,U]; linarith [neg_pi_div_two_lt_arctan d,arctan_lt_pi_div_two u])
      (by dsimp [c]; linarith) (by dsimp [b,c]; ring)).trans
    apply measure_mono; intro θ hθ
    change exitLength C.D ((C.node .lower x).val,dir (C.node .lower x,θ)) = ⊤
    rw [C.node_val .lower hd]; dsimp only [dir]; rw [C.patch_direction .lower hd]
    change exitLength C.D ((x,C.lower x),frameDir (1,d) (-1) θ) = ⊤
    rw [frame_lower]
    apply C.cone_ray hc hx hd.1 ⟨le_rfl,(hP hd.1).le⟩
    change L < _ ∧ _ < U; rcases hθ with ⟨h₁,h₂⟩; dsimp [b,c] at h₁ h₂; constructor <;> linarith

private theorem recession_slope {a : ℝ} {f : ℝ → ℝ} {M : NNReal} (hc : ConvexOn ℝ (Ici a) f)
    (hl : LipschitzOnWith M f (Ici a)) :
    ∃ p : ℝ, Tendsto (fun x ↦ f x / x) atTop (𝓝 p) ∧
      ∀ x ≥ a, ∀ t > x, f t ≤ f x + (t-x)*p := by
  let b := fun x ↦ max (a+1) x
  let v := fun x ↦ (f (b x)-f a)/(b x-a)
  have hab (x : ℝ) : a < b x := (lt_add_of_pos_right _ zero_lt_one).trans_le (le_max_left ..)
  have mono' : Monotone v := by
    intro x y h
    have hxy : b x ≤ b y := max_le_max_left _ h
    rcases hxy.lt_or_eq with h' | he
    · have hh := (div_le_div_iff₀ (sub_pos.2 (hab x)) (sub_pos.2 h')).1
        (hc.slope_mono_adjacent (show a ∈ Ici a from le_rfl) (hab y).le (hab x) h')
      apply (div_le_div_iff₀ (sub_pos.2 (hab x)) (sub_pos.2 (hab y))).2
      nlinarith only [hh]
    · simp [v,he]
  have bd : BddAbove (range v) := by
    refine ⟨(M : ℝ),?_⟩; rintro _ ⟨x,rfl⟩
    have hh := hl.dist_le_mul (b x) (hab x).le a le_rfl
    rw [Real.dist_eq,Real.dist_eq,abs_of_pos (sub_pos.2 (hab x))] at hh
    exact (div_le_iff₀ (sub_pos.2 (hab x))).2 ((le_abs_self _).trans hh)
  let p := ⨆ i, v i
  have hv : Tendsto v atTop (𝓝 p) := tendsto_atTop_ciSup mono' bd
  have hdiv (c : ℝ) : Tendsto (fun x : ℝ ↦ c/x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have lim : Tendsto (fun x ↦ f x/x) atTop (𝓝 p) := by
    have H := (hv.mul ((tendsto_const_nhds (x := (1:ℝ))).sub (hdiv a))).add (hdiv (f a))
    simp only [sub_zero,mul_one,add_zero] at H
    apply H.congr'
    filter_upwards [eventually_ge_atTop (a+1),eventually_gt_atTop (0:ℝ)] with x hx hx'
    have hn : x-a ≠ 0 := by linarith
    dsimp [v,b]; rw [max_eq_right hx]; field_simp; ring
  refine ⟨p,lim,?_⟩
  intro x hx t hxt
  have lim' : Tendsto (fun y ↦ (f y-f t)/(y-t)) atTop (𝓝 p) := by
    have h := (lim.sub (hdiv (f t))).div ((tendsto_const_nhds (x := (1:ℝ))).sub (hdiv t)) (by norm_num)
    simp only [sub_zero,div_one] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ),eventually_gt_atTop t] with y hy hyt
    change (f y/y-f t/y)/(1-t/y) = (f y-f t)/(y-t)
    field_simp
  have h := ge_of_tendsto lim' ((eventually_gt_atTop t).mono fun y hy ↦
    hc.slope_mono_adjacent hx (hx.trans (hxt.trans hy).le) hxt hy)
  linarith [(div_le_iff₀ (sub_pos.2 hxt)).1 h]

/-- The limiting slopes of the walls are the edges of a forward cone; their
difference is twice the limiting ratio of half-width to horizontal position. -/
theorem convex_recession {a₀ : ℝ} (hl : ConvexOn ℝ (Ici a₀) C.lower) (hu : ConcaveOn ℝ (Ici a₀) C.upper) :
    ∃ a > C.A, ∃ l u : ℝ, l ≤ u ∧ C.ForwardCone a l u ∧
      ConvexOn ℝ (Ici a) C.lower ∧ ConcaveOn ℝ (Ici a) C.upper ∧
      Tendsto (fun x ↦ C.width x / x) atTop (𝓝 ((u-l)/2)) := by
  obtain ⟨r,hr,M,hL,hU⟩ := C.geometry.tail
  let a := max a₀ r
  have h₁ := Ici_subset_Ici.2 (le_max_left a₀ r)
  have h₂ := Ici_subset_Ici.2 (le_max_right a₀ r)
  have lc := hl.subset h₁ (convex_Ici _)
  have uc := hu.subset h₁ (convex_Ici _)
  obtain ⟨l,h₃,leL⟩ := recession_slope lc (hL.mono h₂)
  obtain ⟨v,h₄,leU⟩ := recession_slope uc.neg (hU.mono h₂).neg
  have limit : Tendsto (fun x ↦ C.width x/x) atTop (𝓝 ((-v-l)/2)) := by
    apply ((h₄.neg.sub h₃).div_const 2).congr
    intro x; change (-(-C.upper x/x)-C.lower x/x)/2 = ((C.upper x-C.lower x)/2)/x; ring
  have hp := ge_of_tendsto limit ((eventually_gt_atTop (max C.A 0)).mono fun x hx ↦
    div_nonneg (half_pos (sub_pos.2 (C.geometry.ordered x ((le_max_left ..).trans_lt hx)))).le ((le_max_right ..).trans_lt hx).le)
  refine ⟨a,hr.trans_le (le_max_right ..),l,-v,by linarith,?_,lc,uc,limit⟩
  intro x hx t ht; refine ⟨leL x hx t ht,?_⟩
  have h := leU x hx t ht; simp only [Pi.neg_apply] at h; linarith

theorem final_ray_of_positive_slope {a₀ k : ℝ} (hl : ConvexOn ℝ (Ici a₀) C.lower)
    (hu : ConcaveOn ℝ (Ici a₀) C.upper) (hk : 0 < k)
    (hlim : Tendsto (fun x ↦ C.width x / x) atTop (𝓝 k)) (z : C.State)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hac : ν ≪ volume)
    (hin : ∀ᵐ θ ∂ν, 0 < exitLength C.D (z.val,angleVector θ)) :
    ∀ᵐ ω ∂C.physicalLaw z ν, C.FinalRayEscape ω := by
  obtain ⟨a,ha,l,u,_,hc,hl',hu',hs⟩ := C.convex_recession hl hu
  have he := tendsto_nhds_unique hs hlim
  obtain ⟨q,hq,hrow⟩ := C.cone_uniform_loss ha (by linarith : l < u) hc hl' hu'
  have hres : FiniteWidthResistance C.width := by
    apply finiteWidthResistance_mono (g := fun x : ℝ ↦ (k/2)*x^(1:ℝ))
      (show Measurable C.width from (C.upperMeas.sub C.lowerMeas).div_const 2)
    · filter_upwards [hlim.eventually (lt_mem_nhds (show k/2 < k by linarith)),
        eventually_gt_atTop (0:ℝ)] with x hh hx
      rw [rpow_one]; exact ⟨mul_pos (half_pos hk) hx, ((lt_div_iff₀ hx).1 hh).le⟩
    · exact (finiteWidthResistance_power (half_pos hk)).2 (by norm_num)
  exact C.final_ray_of_uniform_loss (C.capacity_of_finite_resistance hres) hq hrow z hac hin

end
end LambertianBilliards.TwoWallChannel

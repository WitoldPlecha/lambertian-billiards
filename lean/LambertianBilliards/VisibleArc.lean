module

public import LambertianBilliards.FirstHit

/-! Lambert's cosine law in coordinates on a visible smooth curve. -/
@[expose] public section
open Real Set MeasureTheory Filter
open scoped Topology ENNReal
namespace LambertianBilliards
noncomputable section

/-- Parametrization of an open regular arc. The extension outside its parameter set is
measurable. -/
structure FlightArc where
  domain : Set ℝ
  domainMeas : MeasurableSet domain
  point : ℝ → Plane
  pointMeas : Measurable point
  tangent : ℝ → Plane
  tangentMeas : Measurable tangent
  dx : ∀ x ∈ domain, HasDerivAt (fun s ↦ (point s).1) (tangent x).1 x
  dy : ∀ x ∈ domain, HasDerivAt (fun s ↦ (point s).2) (tangent x).2 x
  regular : ∀ x ∈ domain, 0 < (tangent x).1^2 + (tangent x).2^2
  injective : InjOn point domain

def vecLen (v : Plane) := √(v.1^2+v.2^2)
def crossProd (u v : Plane) := u.1*v.2-u.2*v.1
def dotProd (u v : Plane) := u.1*v.1+u.2*v.2

theorem vecLen_sq (v : Plane) : (vecLen v)^2 = v.1^2+v.2^2 := sq_sqrt (by positivity)
theorem vecLen_pos {v : Plane} (h : v ≠ 0) : 0 < vecLen v := by
  apply sqrt_pos.2
  rcases ne_or_eq v.1 0 with h'|h'
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h') (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (fun he ↦ h (Prod.ext h' he)))

def FlightArc.speed (a : FlightArc) (x : ℝ) := vecLen (a.tangent x)

theorem FlightArc.speed_pos (a : FlightArc) {x : ℝ} (hx : x ∈ a.domain) : 0 < a.speed x :=
  sqrt_pos.2 (a.regular x hx)

theorem FlightArc.contAt (a : FlightArc) {x : ℝ} (hx : x ∈ a.domain) : ContinuousAt a.point x :=
  (a.dx x hx).continuousAt.prodMk (a.dy x hx).continuousAt

/-- Both endpoints lie outside the open region in the applications. -/
def clearChord (D : Set Plane) (z w : Plane) : Prop :=
  w ≠ z ∧ MapsTo (ray (z,w-z)) (Ioo 0 1) D

theorem clearChord_symm {D : Set Plane} {z w : Plane} (h : clearChord D z w) :
    clearChord D w z := by
  refine ⟨h.1.symm,fun t ht ↦ ?_⟩
  have he : ray (w,z-w) t = ray (z,w-z) (1-t) := by ext <;> dsimp [ray] <;> ring
  rw [he]; exact h.2 ⟨by linarith [ht.2],by linarith [ht.1]⟩

theorem measurableSet_clearChord {D : Set Plane} (hD : IsOpen D) :
    MeasurableSet {p : Plane × Plane | clearChord D p.1 p.2} := by
  let seg : C((Plane × Plane) × ℝ, Plane) := ⟨fun p ↦ ray (p.1.1, p.1.2-p.1.1) p.2, by
    unfold ray; fun_prop⟩
  let I := {p : ℚ × ℚ // 0 < p.1 ∧ p.2 < 1}
  have he : {p : Plane × Plane | MapsTo (ray (p.1,p.2-p.1)) (Ioo 0 1) D} =
      ⋂ q : I, {p | MapsTo (seg.curry p) (Icc (q.val.1:ℝ) (q.val.2:ℝ)) D} := by
    ext p
    simp only [mem_ofPred_eq,mem_iInter]
    constructor
    · intro h q t ht; exact h ⟨(show (0:ℝ) < q.val.1 by exact_mod_cast q.property.1).trans_le ht.1,
        ht.2.trans_lt (by exact_mod_cast q.property.2)⟩
    · intro h t ht
      obtain ⟨a,ha,ha'⟩ := exists_rat_btwn ht.1
      obtain ⟨b,hb,hb'⟩ := exists_rat_btwn ht.2
      exact h ⟨(a,b),by exact_mod_cast ha,by exact_mod_cast hb'⟩ ⟨ha'.le,hb.le⟩
  change MeasurableSet ({p : Plane × Plane | p.2 = p.1}ᶜ ∩ {p : Plane × Plane | MapsTo (ray (p.1,
    p.2-p.1)) (Ioo 0 1) D})
  apply (measurableSet_eq_fun measurable_snd measurable_fst).compl.inter
  rw [he]; exact MeasurableSet.iInter fun q ↦
    ((ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc hD).preimage
    seg.curry.continuous).measurableSet

def chordSine (v d : Plane) : ℝ := dotProd v d / vecLen d / vecLen v

theorem chordSine_mem {v d : Plane} (hv : 0 < vecLen v) (hd : 0 < vecLen d) :
    chordSine v d ∈ Icc (-1) 1 := by
  apply abs_le.1
  rw [chordSine,div_div,abs_div,abs_of_pos (mul_pos hd hv),div_le_one (mul_pos hd hv)]
  apply (sq_le_sq₀ (abs_nonneg _) (mul_pos hd hv).le).1
  rw [sq_abs,mul_pow,vecLen_sq,vecLen_sq]
  dsimp [dotProd]
  nlinarith [sq_nonneg (crossProd v d),show (crossProd v d)^2=(v.1*d.2-v.2*d.1)^2 from rfl]

/-- Jacobian of orthogonal angular projection on the target arc. -/
theorem chordSine_hasDerivAt (a : FlightArc) (v z : Plane) {y : ℝ} (hy : y ∈ a.domain)
    (hne : a.point y ≠ z) :
    let d := a.point y-z
    HasDerivAt (fun s ↦ chordSine v (a.point s-z))
      (crossProd v d * crossProd (a.tangent y) d / (vecLen d)^3 / vecLen v) y := by
  let X := fun s ↦ (a.point s).1-z.1
  let Y := fun s ↦ (a.point s).2-z.2
  let r := vecLen (a.point y-z)
  have hr : 0 < r := vecLen_pos (sub_ne_zero.2 hne)
  have hsq : r^2 = X y^2+Y y^2 := vecLen_sq _
  have hX := (a.dx y hy).sub_const z.1
  have hY := (a.dy y hy).sub_const z.2
  have hpos : 0 < X y^2+Y y^2 := hsq ▸ sq_pos_of_pos hr
  have h := ((((hX.const_mul v.1).add (hY.const_mul v.2)).div
    (((hX.pow 2).add (hY.pow 2)).sqrt hpos.ne') hr.ne').div_const (vecLen v))
  apply h.congr_deriv
  change ((v.1*(a.tangent y).1+v.2*(a.tangent y).2)*r-(v.1*X y+v.2*Y y)*
    ((2*(X y)^(2-1)*(a.tangent y).1+2*(Y y)^(2-1)*(a.tangent y).2)/(2*r)))/r^2/vecLen v =
    ((v.1*Y y-v.2*X y)*((a.tangent y).1*Y y-(a.tangent y).2*X y)/r^3)/vecLen v
  congr 1
  field_simp [hr.ne']
  linear_combination (norm := ring_nf) (v.1*(a.tangent y).1+v.2*(a.tangent y).2)*hsq

def chordWeight (v w d : Plane) := |crossProd v d * crossProd w d| / (2*(vecLen d)^3)

theorem chordWeight_swap (v w d : Plane) : chordWeight w v (-d) = chordWeight v w d := by
  have hh (t : Plane) : crossProd t (-d) = -crossProd t d := by dsimp [crossProd]; ring
  simp [chordWeight,hh,vecLen,mul_comm]

/-- Change of variables on an injective angular window, including tangent targets. -/
theorem projected_angle_mass (a : FlightArc) (v z : Plane) (hv : 0 < vecLen v)
    {E : Set ℝ} (hE : MeasurableSet E) (hdom : E ⊆ a.domain) (hne : ∀ y ∈ E, a.point y ≠ z)
    (hinj : InjOn (fun y ↦ chordSine v (a.point y - z)) E) :
    ENNReal.ofReal (vecLen v) *
      lambertAngleLaw ((fun y ↦ arcsin (chordSine v (a.point y-z))) '' E) =
      ∫⁻ y in E, ENNReal.ofReal (chordWeight v (a.tangent y) (a.point y-z)) := by
  let S := fun y ↦ chordSine v (a.point y-z)
  let T := fun y ↦ arcsin (S y)
  have hS (y : ℝ) (hy : y ∈ E) := chordSine_hasDerivAt a v z (hdom hy) (hne y hy)
  have hsin (y : ℝ) (hy : y ∈ E) : sin (T y) = S y :=
    sin_arcsin' (chordSine_mem hv (vecLen_pos (sub_ne_zero.2 (hne y hy))))
  have hT : MeasurableSet (T '' E) := hE.image_of_continuousOn_injOn
    (continuous_arcsin.comp_continuousOn (fun y hy ↦ (hS y hy).continuousAt.continuousWithinAt))
    (fun x hx y hy e ↦ hinj hx hy (by simpa only [hsin _ hx,hsin _ hy] using congrArg sin e))
  have himg : sin '' (T '' E) = S '' E := by rw [← image_comp]; exact image_congr hsin
  have hI : T '' E ⊆ Icc (-(π/2)) (π/2) := fun _ ⟨y,_,e⟩ ↦ e ▸ arcsin_mem_Icc _
  change ENNReal.ofReal _ * lambertAngleLaw (T '' E) = _
  rw [lambertAngleLaw_apply hT hI,lambert_sine_mass hT hI,himg]
  have he := lintegral_image_eq_lintegral_abs_deriv_mul hE
    (fun y hy ↦ (hS y hy).hasDerivWithinAt) hinj (fun _ ↦ (1:ℝ≥0∞))
  simp only [mul_one,lintegral_one,Measure.restrict_apply_univ] at he
  rw [he,← mul_assoc,← ENNReal.ofReal_mul hv.le,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun hE
  intro y hy
  dsimp only
  rw [← ENNReal.ofReal_mul (mul_nonneg hv.le (by norm_num))]
  congr 1
  have hr := vecLen_pos (sub_ne_zero.2 (hne y hy))
  rw [abs_div,abs_div,abs_of_pos hv,abs_of_pos (pow_pos hr _)]
  unfold chordWeight; field_simp

end
end LambertianBilliards

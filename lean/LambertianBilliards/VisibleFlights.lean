module

public import LambertianBilliards.VisibleArc

/-! From an inward orthonormal frame to the measure of first hits on a boundary arc. -/
@[expose] public section
open Real Set MeasureTheory Filter
open scoped Topology ENNReal
namespace LambertianBilliards
noncomputable section

def frameDir (v : Plane) (k θ : ℝ) : Plane :=
  ((v.1*sin θ + k*v.2*cos θ)/vecLen v,(v.2*sin θ - k*v.1*cos θ)/vecLen v)

theorem frameDir_sq {v : Plane} {k : ℝ} (hk : k ^ 2 = 1) (hv : 0 < vecLen v) (θ : ℝ) :
    (frameDir v k θ).1^2+(frameDir v k θ).2^2=1 := by
  dsimp [frameDir]
  field_simp [hv.ne']
  linear_combination (norm := ring_nf) (v.1^2+v.2^2)*(sin_sq_add_cos_sq θ) +
    (v.1^2+v.2^2)*(cos θ)^2*hk - vecLen_sq v

theorem frame_projection {v : Plane} {k θ t : ℝ} (hk : k ^ 2 = 1) (hv : 0 < vecLen v)
    (ht : 0 < t) (hθ : θ ∈ Icc (-(π / 2)) (π / 2)) :
    arcsin (chordSine v (t • frameDir v k θ)) = θ := by
  have hlen : vecLen (t • frameDir v k θ) = t := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) ht.le).1
    rw [sq_sqrt (by positivity)]
    change (t*_ )^2+(t*_)^2=t^2
    rw [mul_pow,mul_pow,← mul_add,frameDir_sq hk hv,mul_one]
  have he : chordSine v (t • frameDir v k θ) = sin θ := by
    rw [chordSine,hlen]; dsimp [dotProd,frameDir]
    field_simp [ht.ne',hv.ne']
    linear_combination (norm := ring_nf) -sin θ * (vecLen_sq v)
  rw [he,arcsin_sin hθ.1 hθ.2]

theorem frame_reconstruct {v d : Plane} {k : ℝ} (hk : k ^ 2 = 1) (hv : 0 < vecLen v)
    (hd : 0 < vecLen d) (hin : 0 ≤ k * crossProd d v) :
    vecLen d • frameDir v k (arcsin (chordSine v d)) = d := by
  let θ := arcsin (chordSine v d)
  have hs : sin θ = dotProd v d/vecLen d/vecLen v := sin_arcsin' (chordSine_mem hv hd)
  have hc : cos θ = k*crossProd d v/vecLen d/vecLen v := by
    apply (sq_eq_sq₀ (cos_nonneg_of_mem_Icc (arcsin_mem_Icc _)) (by positivity)).mp
    have h := sin_sq_add_cos_sq θ
    rw [hs] at h
    field_simp [hd.ne',hv.ne'] at h ⊢
    change (vecLen d)^2 * (vecLen v)^2 * cos θ^2 = k^2*(crossProd d v)^2
    dsimp [dotProd,crossProd] at h ⊢
    linear_combination (norm := ring_nf) h + (vecLen_sq d)*(vecLen v)^2 +
      (d.1^2+d.2^2)*(vecLen_sq v) - (d.1*v.2-d.2*v.1)^2*hk
  change (vecLen d * ((v.1*sin θ+k*v.2*cos θ)/vecLen v),
    vecLen d * ((v.2*sin θ-k*v.1*cos θ)/vecLen v)) = d
  rw [hs,hc]; ext <;> dsimp [dotProd,crossProd] <;> field_simp [hv.ne',hd.ne']
  · linear_combination (norm := ring_nf) -d.1*(vecLen_sq v)+v.2*(d.1*v.2-d.2*v.1)*hk
  · linear_combination (norm := ring_nf) -d.2*(vecLen_sq v)-v.1*(d.1*v.2-d.2*v.1)*hk

theorem ray_scaled (z e : Plane) (s t : ℝ) : ray (z,t • e) s = ray (z,e) (s*t) := by
  ext <;> dsimp [ray] <;> ring

theorem endpoint_of_visible {D : Set Plane} (hD : IsOpen D) {z w v : Plane} {k : ℝ}
    (hk : k ^ 2 = 1) (hv : 0 < vecLen v) (hvis : clearChord D z w) (hout : w ∉ D)
    (hin : 0 ≤ k * crossProd (w - z) v) :
    rayEndpoint D (z,frameDir v k (arcsin (chordSine v (w-z)))) = w := by
  let r := vecLen (w-z)
  let e := frameDir v k (arcsin (chordSine v (w-z)))
  have hr : 0 < r := vecLen_pos (sub_ne_zero.2 hvis.1)
  have he : r • e = w-z := frame_reconstruct hk hv hr hin
  have hcoord (t : ℝ) : ray (z,e) (t*r) = ray (z,w-z) t := by rw [← he,ray_scaled]
  have hend : ray (z,e) r = w := by simpa [ray] using hcoord 1
  change rayEndpoint D (z,e) = w
  refine Eq.trans ?_ hend
  rw [← hend] at hout
  apply endpoint_of_open_chord hD hr _ hout
  intro t ht
  have heq := hcoord (t/r)
  rw [div_mul_cancel₀ _ hr.ne'] at heq
  rw [heq]; exact hvis.2 ⟨div_pos ht.1 hr,(div_lt_one hr).2 ht.2⟩

def visibleParams (D : Set Plane) (z : Plane) (a : FlightArc) :=
  {y | y ∈ a.domain ∧ clearChord D z (a.point y)}

/-- The mass emitted from a fixed frame towards a visible patch; a tangent target has zero
Jacobian. -/
theorem visible_angular_mass {D : Set Plane} (hD : IsOpen D) (a : FlightArc) (v z : Plane) {k : ℝ}
    (hk : k ^ 2 = 1) (hv : 0 < vecLen v) {E : Set ℝ} (hE : MeasurableSet E)
    (hvis : E ⊆ visibleParams D z a) (hout : ∀ y ∈ E, a.point y ∉ D)
    (hin : ∀ y ∈ E, 0 ≤ k * crossProd (a.point y - z) v) :
    ENNReal.ofReal (vecLen v) *
      lambertAngleLaw ((fun y ↦ arcsin (chordSine v (a.point y-z))) '' E) =
      ∫⁻ y in E, ENNReal.ofReal (chordWeight v (a.tangent y) (a.point y-z)) := by
  apply projected_angle_mass a v z hv hE (fun y hy ↦ (hvis hy).1) (fun y hy ↦ (hvis hy).2.1)
  intro x hx y hy he
  dsimp only at he
  apply a.injective (hvis hx).1 (hvis hy).1
  rw [← endpoint_of_visible hD hk hv (hvis hx).2 (hout x hx) (hin x hx),
    ← endpoint_of_visible hD hk hv (hvis hy).2 (hout y hy) (hin y hy), he]

theorem clearChord_of_proper {D : Set Plane} {z e : Plane} {t : ℝ} (ht : 0 < t)
    (hunit : e.1 ^ 2 + e.2 ^ 2 = 1) (hi : MapsTo (ray (z, e)) (Ioo 0 t) D) :
    clearChord D z (ray (z,e) t) := by
  have he : ray (z,e) t-z = t • e := by ext <;> dsimp [ray] <;> ring
  refine ⟨fun hn ↦ ?_,?_⟩
  · rw [hn,sub_self] at he
    have hzero : e = 0 := (smul_eq_zero.mp he.symm).resolve_left ht.ne'
    simp [hzero] at hunit
  · intro s hs
    rw [he,ray_scaled]
    exact hi ⟨mul_pos hs.1 ht,by simpa using mul_lt_mul_of_pos_right hs.2 ht⟩

end
end LambertianBilliards

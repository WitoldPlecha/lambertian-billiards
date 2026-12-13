module

public import LambertianBilliards.FirstHit
public import LambertianBilliards.Paths

/-! Piecewise linear interpolation, parametrized by the Euclidean length of each flight. -/

@[expose] public section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
namespace LambertianBilliards

theorem collisionTime_monotone (z : ℕ → Plane) : Monotone (collisionTime z) :=
    monotone_nat_of_le_succ fun n ↦ by
  simp [collisionTime,Finset.sum_range_succ,sqrt_nonneg]

theorem horizontal_displacement {z : ℕ → Plane} {i j : ℕ} (hij : i ≤ j) :
    |(z j).1-(z i).1| ≤ collisionTime z j-collisionTime z i := by
  induction j,hij using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    let dx := (z (j+1)).1-(z j).1
    let dy := (z (j+1)).2-(z j).2
    have hstep : |dx| ≤ √(dx^2+dy^2) := by
      rw [← sqrt_sq_eq_abs]; exact sqrt_le_sqrt (by linarith [sq_nonneg dy])
    have hlen : collisionTime z (j+1) = collisionTime z j + √(dx^2+dy^2) := Finset.sum_range_succ ..
    have hh := abs_sub_le (z (j+1)).1 (z j).1 (z i).1
    rw [hlen]; dsimp [dx] at hstep; linarith

def liveFlight (z : ℕ → Plane) (t : ℝ) (n : ℕ) : Prop :=
  collisionTime z n ≤ t ∧ t < collisionTime z (n+1)

private theorem flight_unique {z : ℕ → Plane} {t : ℝ} {i j : ℕ} (hi : liveFlight z t i)
    (hj : liveFlight z t j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (hi.2.not_ge ((collisionTime_monotone z h).trans hj.1)).elim
  · exact h
  · exact (hj.2.not_ge ((collisionTime_monotone z h).trans hi.1)).elim

/-- Horizontal coordinate at time t. The fraction of a flight completed is elapsed time
divided by the Euclidean distance between the collision points. -/
noncomputable def physicalX (z : ℕ → Plane) (t : ℝ) : ℝ := by
  classical
  exact if h : ∃ n, liveFlight z t n then
    let n := Nat.find h
    let s := (t-collisionTime z n)/(collisionTime z (n+1)-collisionTime z n)
    (1-s)*(z n).1+s*(z (n+1)).1
  else (z 0).1

theorem physicalX_on_flight (z : ℕ → Plane) {n : ℕ} {t : ℝ} (hl : collisionTime z n ≤ t)
    (hr : t < collisionTime z (n + 1)) :
    let s := (t-collisionTime z n)/(collisionTime z (n+1)-collisionTime z n)
    physicalX z t = (1-s)*(z n).1+s*(z (n+1)).1 := by
  classical
  have h : ∃ n, liveFlight z t n := ⟨n,hl,hr⟩
  rw [physicalX,dite_eq_left h,flight_unique (Nat.find_spec h) (show liveFlight z t n from ⟨hl,hr⟩)]

theorem physicalX_between (z : ℕ → Plane) {n : ℕ} {t : ℝ} (hl : collisionTime z n ≤ t)
    (hr : t < collisionTime z (n + 1)) :
    min (z n).1 (z (n+1)).1 ≤ physicalX z t ∧ physicalX z t ≤ max (z n).1 (z (n+1)).1 := by
  rw [physicalX_on_flight z hl hr]
  exact interpolate_between _ _ (div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr (hl.trans hr.le)))
    ((div_le_one (sub_pos.mpr (hl.trans_lt hr))).2 (by linarith))

theorem physicalX_collision (z : ℕ → Plane) (ht : Tendsto (collisionTime z) atTop atTop) (n : ℕ) :
    physicalX z (collisionTime z n) = (z n).1 := by
  obtain ⟨k,hk,hl,hr⟩ := ht.exists_le_lt_succ (le_refl (collisionTime z n))
  have he := hl.antisymm (collisionTime_monotone z hk)
  have hh := horizontal_displacement (z := z) hk
  rw [he,sub_self,abs_nonpos_iff,sub_eq_zero] at hh
  rw [physicalX_on_flight z hl hr,he,sub_self,zero_div,sub_zero,one_mul,zero_mul,add_zero,hh]

/-- Countably many face targets suffice to visit every open subinterval simultaneously,
at arbitrarily large collision numbers and physical times. -/
theorem ae_all_face_intervals {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : Ω → ℕ → Plane} {A L U : ℝ}
    (ht : ∀ᵐ ω ∂μ, Tendsto (collisionTime (p ω)) atTop atTop)
    (hh : ∀ r s : ℚ, L ≤ r → (r : ℝ) < s → s ≤ U →
      ∀ᵐ ω ∂μ, ∀ m, ∃ n ≥ m, (p ω n).1 = A ∧ (p ω n).2 ∈ Ioo (r : ℝ) s) :
    ∀ᵐ ω ∂μ, ∀ l u : ℝ, L ≤ l → l < u → u ≤ U → ∀ (m : ℕ) (T : ℝ),
      ∃ n ≥ m, T ≤ collisionTime (p ω) n ∧ (p ω n).1 = A ∧ (p ω n).2 ∈ Ioo l u := by
  have seg (r s : ℚ) : ∀ᵐ ω ∂μ, (L ≤ r ∧ (r : ℝ) < s ∧ s ≤ U) →
      ∀ m, ∃ n ≥ m, (p ω n).1 = A ∧ (p ω n).2 ∈ Ioo (r : ℝ) s := by
    by_cases h : L ≤ r ∧ (r : ℝ) < s ∧ s ≤ U
    · exact (hh r s h.1 h.2.1 h.2.2).mono fun _ hz _ ↦ hz
    · exact ae_of_all _ fun _ hz ↦ (h hz).elim
  filter_upwards [ht, ae_all_iff.2 (fun r ↦ ae_all_iff.2 (seg r))] with ω htime hseg
  intro l u hl hlu hu m T
  obtain ⟨r, hlr, hru⟩ := exists_rat_btwn hlu
  obtain ⟨s, hrs, hsu⟩ := exists_rat_btwn hru
  obtain ⟨k, hk⟩ := eventually_atTop.1 (htime.eventually_ge_atTop T)
  obtain ⟨n, hn, hit⟩ := hseg r s ⟨hl.trans hlr.le, hrs, hsu.le.trans hu⟩ (max m k)
  exact ⟨n, (le_max_left ..).trans hn, hk n ((le_max_right ..).trans hn),
    hit.1, hlr.trans hit.2.1, hit.2.2.trans hsu⟩


end LambertianBilliards

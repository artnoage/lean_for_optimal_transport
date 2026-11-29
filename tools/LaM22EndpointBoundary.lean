/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Sec5.LaM22Normalization
import EVIPaper.Sec2.ZeroDimensionalConvexity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic

/-! codex. The vacuum indicator on the HK ray over the zero-dimensional Euclidean space.
The reference is Lebesgue measure in dimension zero, and the energy is the original functional. -/

open EVIPaper EVIPaper.Sec2 LaM22Normalization MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace LaM22EndpointBoundary

abbrev Point := EuclideanSpace ℝ (Fin 0)

noncomputable def density (r : ℝ) : ℝ := if r = 0 then 1 else 0

/-- The closed-half-line convexity assumed in the question still permits an upward jump at zero. -/
theorem density_convex : ConvexOn ℝ (Ici 0) density := by
  apply convexOn_iff_forall_pos.mpr
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a b ha hb hab
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  simp only [smul_eq_mul]
  by_cases h : a * x + b * y = 0
  · have ex := (add_eq_zero_iff_of_nonneg (mul_nonneg ha.le hx) (mul_nonneg hb.le hy)).mp h
    have hx' := (mul_eq_zero.mp ex.1).resolve_left ha.ne'
    have hy' := (mul_eq_zero.mp ex.2).resolve_left hb.ne'
    simp [density, hx', hy', hab]
  · have nonneg (z : ℝ) : 0 ≤ density z := by unfold density; split <;> norm_num
    simpa only [density, ite_eq_right h] using
      add_nonneg (mul_nonneg ha.le (nonneg x)) (mul_nonneg hb.le (nonneg y))

theorem density_not_right_continuous : ¬ ContinuousWithinAt density (Ici 0) 0 := by
  have ht : Tendsto density (𝓝[>] 0) (𝓝 0) := by
    apply (tendsto_const_nhds (x := (0 : ℝ))).congr'
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with r hr
    simp [density, (show 0 < r from hr).ne']
  intro h
  have heq := tendsto_nhds_unique ht ((h.mono Ioi_subset_Ici_self).tendsto)
  norm_num [density] at heq

noncomputable abbrev reference : Measure Point := Measure.dirac 0

theorem reference_eq_volume : reference = volume := (volume_euclideanSpace_eq_dirac (Fin 0)).symm

private noncomputable def atom : SHKMeasure Point := ⟨⟨reference, inferInstance⟩⟩

noncomputable def ray (r : ℝ) : HKMeasure Point := SHKMeasure.metricCone.scale r atom

private theorem exists_radius (μ : HKMeasure Point) : ∃ r : ℝ, 0 ≤ r ∧ ray r = μ := by
  let : Subsingleton (SHKMeasure Point) := subsingleton_shkMeasure
  obtain ⟨r, ν, hr, hu⟩ := SHKMeasure.metricCone.exists_rep μ
  rw [Subsingleton.elim ν atom] at hu
  exact ⟨r, hr, hu⟩

private theorem ray_dist {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    dist (ray a) (ray b) = |a - b| := SHKMeasure.metricCone.dist_scale_same atom ha hb

/-- The original integral energy at radius r equals one exactly at the apex. -/
theorem ray_energy (r : ℝ) :
    originalEnergy density reference (ray r) = (density r : EReal) := by
  have hw : reference.withDensity (fun _ ↦ ENNReal.ofReal (r ^ 2)) =
      (ray r).toFiniteMeasure.toMeasure := by rw [withDensity_const]; rfl
  have hρ : ∀ᵐ x ∂reference, measureDensity (ray r) reference x = r ^ 2 := by
    change ∀ᵐ x ∂reference, ((ray r).toFiniteMeasure.toMeasure.rnDeriv reference x).toReal = _
    rw [← hw]
    filter_upwards [Measure.rnDeriv_withDensity reference
      (measurable_const (a := ENNReal.ofReal (r ^ 2)))] with x hx
    rw [hx, ENNReal.toReal_ofReal (sq_nonneg _)]
  rw [show density = (fun r : ℝ ↦ if r = 0 then 1 else 0) from rfl,
    originalEnergy_vacuum_indicator]
  by_cases hr : r = 0
  · have he : {x | measureDensity (ray r) reference x = 0} =ᵐ[reference] univ := by
      filter_upwards [hρ] with x hx
      change (measureDensity (ray r) reference x = 0) = True
      rw [hx, hr]
      norm_num
    rw [Measure.real, measure_congr he]
    simp [hr, reference]
  · have he : {x | measureDensity (ray r) reference x = 0} =ᵐ[reference] ∅ := by
      filter_upwards [hρ] with x hx
      simp [hx, hr]
    rw [Measure.real, measure_congr he]
    simp [hr]

/-- The two endpoint distance identities force the usual affine radius on the entire ray. -/
private theorem affine_of_ray_dist {a b c t : ℝ}
    (hu : |a - c| = t * |a - b|) (hv : |c - b| = (1 - t) * |a - b|) :
    c = (1 - t) * a + t * b := by
  rcases le_total a b with hab | hab
  · rw [abs_of_nonpos (sub_nonpos.mpr hab)] at hu hv
    linarith only [hu, hv, neg_le_abs (a - c), neg_le_abs (c - b)]
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hu hv
    linarith only [hu, hv, le_abs_self (a - c), le_abs_self (c - b)]

/-- The original functional is strongly and weakly 0-convex on the full singleton HK space. -/
theorem hk_convex :
    StronglyGeodesicallyConvex (originalEnergy density reference) 0 ∧
    WeaklyGeodesicallyConvex (originalEnergy density reference) 0 := by
  have hs : StronglyGeodesicallyConvex (originalEnergy density reference) 0 := by
    apply prelim_rem_convexity_i_endpoint_iff.mpr
    intro γ hγ _ _ t ht
    obtain ⟨a, ha, ea⟩ := exists_radius (γ 0)
    obtain ⟨b, hb, eb⟩ := exists_radius (γ 1)
    obtain ⟨c, hc, ec⟩ := exists_radius (γ t)
    have h₀ := hγ.dist_zero_left ht
    have h₁ := hγ.dist_one_right ht
    rw [← ea, ← eb, ← ec, ray_dist ha hc, ray_dist ha hb] at h₀
    rw [← ea, ← eb, ← ec, ray_dist hc hb, ray_dist ha hb] at h₁
    rw [← ea, ← eb, ← ec, ray_energy, ray_energy, ray_energy]
    simp only [EReal.toReal_coe, zero_div, zero_mul, sub_zero, EReal.coe_le_coe_iff]
    rw [affine_of_ray_dist h₀ h₁]
    exact density_convex.2 (x := a) (y := b) ha hb (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  let : GeodesicSpace (HKMeasure Point) := ⟨fun μ ν ↦ by
    obtain ⟨a, ha, rfl⟩ := exists_radius μ
    obtain ⟨b, hb, rfl⟩ := exists_radius ν
    exact ⟨_, SHKMeasure.metricCone.isGeodesicBetween_ray atom ha hb⟩⟩
  exact ⟨hs, prelim_rem_convexity_i_strong_weak hs⟩

/-- No exact minimizing-movement step exists from the zero measure at any positive time step.
The objective is 1 at zero and r²/(2τ) at every positive radius r. -/
theorem no_first_minimizer {τ : ℝ} (hτ : 0 < τ) :
    ¬ ∃ μ : HKMeasure Point, IsMMStep (originalEnergy density reference) τ ⟨0⟩ μ := by
  have hz : ray 0 = (⟨0⟩ : HKMeasure Point) := by simp [ray]
  have value {r : ℝ} (hr : 0 ≤ r) :
      mmFunctional (originalEnergy density reference) τ ⟨0⟩ (ray r) =
        ((density r + r ^ 2 / (2 * τ) : ℝ) : EReal) := by
    rw [mmFunctional, ← hz, ray_energy, ray_dist le_rfl hr, sq_abs, zero_sub, neg_sq, EReal.coe_add]
  rintro ⟨μ, h⟩
  obtain ⟨r, hr, rfl⟩ := exists_radius μ
  rcases hr.eq_or_lt with he | hpos
  · subst r
    have hh := h (ray (Real.sqrt τ))
    rw [value le_rfl, value (Real.sqrt_nonneg τ), EReal.coe_le_coe_iff, Real.sq_sqrt hτ.le] at hh
    simp [density, (Real.sqrt_pos.mpr hτ).ne'] at hh
    linarith only [(le_div_iff₀ (by positivity : 0 < 2 * τ)).mp hh, hτ]
  · have hh := h (ray (r / 2))
    rw [value hr, value (div_nonneg hr zero_le_two), EReal.coe_le_coe_iff] at hh
    simp only [density, ite_eq_right hpos.ne', ite_eq_right (half_pos hpos).ne', zero_add] at hh
    nlinarith only [(div_le_div_iff_of_pos_right (by positivity : 0 < 2 * τ)).mp hh,
      sq_pos_of_pos hpos]

private theorem energy_mem_dom (μ : HKMeasure Point) :
    μ ∈ dom (originalEnergy density reference) := by
  obtain ⟨r, _, rfl⟩ := exists_radius μ
  change originalEnergy density reference (ray r) < ⊤
  rw [ray_energy]
  exact EReal.coe_lt_top _

private theorem energy_nonneg (μ : HKMeasure Point) :
    0 ≤ (originalEnergy density reference μ).toReal := by
  obtain ⟨r, _, rfl⟩ := exists_radius μ
  rw [ray_energy, EReal.toReal_coe]
  unfold density
  split <;> norm_num

/-- Positive-radius observers have energy zero. Their squared distances cannot increase along a
differential EVI solution. Starting at zero therefore forces the path to stay at zero, which
violates the EVI tested against the radius-one observer. -/
theorem no_dini_solution :
    ¬ ∃ u : ℝ → HKMeasure Point, IsEVISolutionDini (originalEnergy density reference) 0 u ∧
      StartsAt u ⟨0⟩ := by
  rintro ⟨u, hu, hstart⟩
  have hz : ray 0 = (⟨0⟩ : HKMeasure Point) := by simp [ray]
  have comparison {s t w : ℝ} (hs : 0 < s) (hst : s ≤ t) (hw : 0 < w) (c : ℝ)
      (hc : ∀ r ∈ Icc s t, c ≤ (originalEnergy density reference (u r)).toReal) :
      dist (u t) (ray w) ^ 2 - dist (u s) (ray w) ^ 2 + 2 * ((t - s) * c) ≤ 0 := by
    have h := hu.continuous_minorant_integral (energy_mem_dom (ray w)) hs hst
      (η := fun _ ↦ c) continuousOn_const hc
    simpa [ray_energy, density, hw.ne', smul_eq_mul] using h
  have stays (t : ℝ) (ht : 0 < t) : u t = ray 0 := by
    obtain ⟨r, hr, he⟩ := exists_radius (u t)
    rcases hr.eq_or_lt with h₀ | hr'
    · simpa only [← h₀] using he.symm
    have hp : 0 < r / 3 := by positivity
    have limit : Tendsto u (𝓝[>] 0) (𝓝 (ray 0)) := hz ▸ hstart
    have hdist : dist (u t) (ray (r / 3)) ≤ dist (ray 0) (ray (r / 3)) := by
      apply le_of_tendsto_of_tendsto tendsto_const_nhds (limit.dist tendsto_const_nhds)
      filter_upwards [Ioo_mem_nhdsGT ht] with s hs
      have h := comparison hs.1 hs.2.le hp 0 (fun r _ ↦ energy_nonneg _)
      apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
      linarith only [h]
    rw [← he, ray_dist hr hp.le, ray_dist le_rfl hp.le,
      abs_of_nonneg (by linarith : 0 ≤ r - r / 3),
      abs_of_nonpos (by linarith : 0 - r / 3 ≤ 0)] at hdist
    exact (not_le_of_gt (by linarith only [hr'] : -(0 - r / 3) < r - r / 3) hdist).elim
  have h := comparison (s := 1) (t := 2) (w := 1) (by norm_num) (by norm_num) zero_lt_one 1
    (fun r hr ↦ by rw [stays r (zero_lt_one.trans_le hr.1), ray_energy]; simp [density])
  rw [stays 2 (by norm_num), stays 1 zero_lt_one] at h
  norm_num at h

/-- The zero measure belongs to the effective domain. Even the original all-observer
inequality (1.3) alone, with closed-half-line continuity and the prescribed initial value, has
no solution from it. Every measure here is a finite-energy observer. -/
theorem no_all_observer_solution :
    let φ := originalEnergy density reference
    (⟨0⟩ : HKMeasure Point) ∈ dom φ ∧
      ¬ ∃ u : ℝ → HKMeasure Point, u 0 = ⟨0⟩ ∧ ContinuousOn u (Ici 0) ∧
        ∀ (w : HKMeasure Point) (t : ℝ), 0 < t →
          upperRightDini (fun r ↦ 1 / 2 * dist (u r) w ^ 2) t ≤ φ w - φ (u t) := by
  intro φ
  refine ⟨energy_mem_dom _, ?_⟩
  rintro ⟨u, h₀, hc, he⟩
  have hb : NeverBot φ := by
    intro μ
    obtain ⟨r, _, rfl⟩ := exists_radius μ
    exact (ray_energy r).trans_ne (EReal.coe_ne_bot _)
  obtain ⟨hd, hstart⟩ := (isEVISolutionDini_and_startsAt_iff_all_observers
    (lam := 0) (u := u) hb).mpr ⟨hc, fun t _ ↦ energy_mem_dom (u t), fun w t ht ↦ by
      simpa using he w t ht⟩
  exact no_dini_solution ⟨u, hd, h₀ ▸ hstart⟩

end LaM22EndpointBoundary

#print axioms LaM22EndpointBoundary.density_convex
#print axioms LaM22EndpointBoundary.density_not_right_continuous
#print axioms LaM22EndpointBoundary.reference_eq_volume
#print axioms LaM22EndpointBoundary.ray_energy
#print axioms LaM22EndpointBoundary.hk_convex
#print axioms LaM22EndpointBoundary.no_first_minimizer
#print axioms LaM22EndpointBoundary.no_dini_solution
#print axioms LaM22EndpointBoundary.no_all_observer_solution

module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.QuadraticCenterTest
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Tactic

/-!
# Shrinking-ball limits for the spherical quadratic test

codex. On a finite-dimensional real inner product space the physical moving mass, exact
quadratic transport cost, and normalized energy of the moving block have the center values
of Proposition `shkchar:center-transfer` after division by the volume of the source ball.
-/

@[expose] public section

namespace EVIPaper.QuadraticTest

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (m : Measure V) [m.IsAddHaarMeasure]

omit [BorelSpace V] in
/-- Every source ball of positive radius has finite, strictly positive real volume. -/
theorem testBall_volume_pos (x : V) {r : ℝ} (hr : 0 < r) : 0 < m.real (closedBall x r) :=
  ENNReal.toReal_pos (measure_closedBall_pos m x hr).ne'
    ((isCompact_closedBall x r).measure_lt_top (μ := m)).ne

/-- The source volume tends to zero in positive dimension, for any normalization of Haar measure. -/
theorem testBall_volume_tendsto_zero (x : V) (hd : 1 ≤ Module.finrank ℝ V) :
    Tendsto (fun r ↦ m.real (closedBall x r)) (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h : Tendsto (fun r : ℝ ↦ r ^ Module.finrank ℝ V * m.real (closedBall (0 : V) 1))
      (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_pow (show Module.finrank ℝ V ≠ 0 by omega)] using
      (hid.pow (Module.finrank ℝ V)).mul_const
        (m.real (closedBall (0 : V) 1))
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  exact (m.addHaar_real_closedBall' x hr.le).symm

/-- A continuous real integrand attains its average on a closed ball. If the parameter
also converges, all such values approach the joint center value. -/
private theorem tendsto_param_ball_average (x : V) {p : ℝ → ℝ} {a : ℝ}
    (hp : Tendsto p (𝓝[>] 0) (𝓝 a)) (f : ℝ × V → ℝ)
    (hf : ∀ᶠ z in 𝓝 (a, x), ContinuousAt f z) :
    Tendsto (fun r ↦ (∫ y in closedBall x r, f (p r, y) ∂m) / m.real (closedBall x r))
      (𝓝[>] 0) (𝓝 (f (a, x))) := by
  apply tendsto_def.2
  intro W hW
  have hnear : ∀ᶠ z in 𝓝 (a, x), f z ∈ W ∧ ContinuousAt f z :=
    ((mem_of_mem_nhds hf).eventually hW).and hf
  obtain ⟨U, hU, S, hS, hUS⟩ := mem_nhds_prod_iff.mp hnear
  filter_upwards [hp hU, (eventually_closedBall_subset hS).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with r hr hK (hrpos : 0 < r)
  have hynear (y : V) (hy : y ∈ closedBall x r) : f (p r, y) ∈ W ∧ ContinuousAt f (p r, y) :=
    hUS (show (p r, y) ∈ U ×ˢ S from ⟨hr, hK hy⟩)
  have hcts : ContinuousOn (fun y ↦ f (p r, y)) (closedBall x r) := by
    intro y hy
    exact ((hynear y hy).2.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  obtain ⟨y, hy, heq⟩ := exists_eq_setAverage (isConnected_closedBall hrpos.le) hcts
    (hcts.integrableOn_compact (μ := m) (isCompact_closedBall x r))
    ((isCompact_closedBall x r).measure_lt_top (μ := m)).ne (measure_closedBall_pos m x hrpos).ne'
  rw [setAverage_eq, smul_eq_mul, inv_mul_eq_div] at heq
  exact (congrArg (· ∈ W) heq).mp (hynear y hy).1

/-- The actual mass on Ω is the integral of the source weight when the transported ball
lies in Ω. Only measurability of Ω is needed for this identity. -/
theorem graphMeasure_mass_eq_integral {Ω : Set V} (hΩ : MeasurableSet Ω) (M : V →L[ℝ] V)
    (α c : ℝ) {s : ℝ} (hs : s ∈ Icc 0 1) (hc : 0 ≤ c) (x : V) (r : ℝ)
    (hT : MapsTo (transport M α s x) (closedBall x r) Ω) :
    ((graphMeasure m Ω M α c s x r).toFiniteMeasure.mass : ℝ) =
      ∫ y in closedBall x r, c * growthSq M α s (y - x) ∂m := by
  let K := closedBall x r
  let T := transport M α s x
  let w (y : V) := c * growthSq M α s (y - x)
  let ν := (m.restrict K).withDensity (fun y ↦ ENNReal.ofReal (w y))
  have hsource : ∀ᵐ y ∂ν, y ∈ K := (ae_restrict_mem (μ := m) measurableSet_closedBall).filter_mono
    (withDensity_absolutelyContinuous _ _).ae_le
  have hpre : T ⁻¹' Ω =ᵐ[ν] univ := ae_eq_univ.mpr (mem_ae_iff.mp (hsource.mono fun _ hy ↦ hT hy))
  change (((ν.map T).comap (Subtype.val : Ω → V)) univ).toReal = _
  rw [comap_subtype_coe_apply hΩ, image_univ, Subtype.range_coe,
    Measure.map_apply (contDiff_transport M α hs x).continuous.measurable hΩ, measure_congr hpre]
  change ((m.restrict K).withDensity (fun y ↦ ENNReal.ofReal (w y)) univ).toReal = _
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  exact (integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun y ↦ mul_nonneg hc (growthSq_pos M α hs (y - x)).le)
    (graphWeight_integrableOn m M α c s x r).aestronglyMeasurable).symm

/-- The moving graph has strictly positive physical mass on every admissible positive-radius
ball, because its source weight is everywhere positive. -/
theorem graphMeasure_mass_pos {Ω : Set V} (hΩ : MeasurableSet Ω) (M : V →L[ℝ] V)
    (α c : ℝ) {s : ℝ} (hs : s ∈ Icc 0 1) (hc : 0 < c) (x : V) {r : ℝ}
    (hr : 0 < r) (hT : MapsTo (transport M α s x) (closedBall x r) Ω) :
    0 < ((graphMeasure m Ω M α c s x r).toFiniteMeasure.mass : ℝ) := by
  rw [graphMeasure_mass_eq_integral m hΩ M α c hs hc.le x r hT]
  obtain ⟨y, _, hy⟩ := exists_le_setAverage (measure_closedBall_pos m x hr).ne'
    ((isCompact_closedBall x r).measure_lt_top (μ := m)).ne (graphWeight_integrableOn m M α c s x r)
  rw [setAverage_eq, smul_eq_mul, inv_mul_eq_div] at hy
  exact (div_pos_iff_of_pos_right (testBall_volume_pos m x hr)).mp
    ((mul_pos hc (growthSq_pos M α hs (y - x))).trans_le hy)

/-- In positive dimension an interior test ball has normalized mass tending to its center
weight, strictly positive mass at small positive radii, and mass tending to zero. -/
theorem graphMeasure_mass_limits {Ω : Set V} (hΩ : MeasurableSet Ω) (M : V →L[ℝ] V)
    (α c : ℝ) {s : ℝ} (hs : s ∈ Icc 0 1) (hc : 0 < c) (x : V) (hx : x ∈ interior Ω)
    (hd : 1 ≤ Module.finrank ℝ V) :
    let mass := fun r ↦ ((graphMeasure m Ω M α c s x r).toFiniteMeasure.mass : ℝ)
    Tendsto (fun r ↦ mass r / m.real (closedBall x r)) (𝓝[>] 0)
        (𝓝 (c * ((1 - s) * Real.exp (-2 * α) + s) ^ 2)) ∧
      (∀ᶠ r in 𝓝[>] 0, 0 < mass r) ∧ Tendsto mass (𝓝[>] 0) (𝓝 0) := by
  intro mass
  let w (y : V) := c * growthSq M α s (y - x)
  have hw : Continuous w :=
    continuous_const.mul ((continuous_growthSq M α s).comp (continuous_id.sub continuous_const))
  have hT : transport M α s x ⁻¹' Ω ∈ 𝓝 x :=
    (contDiff_transport M α hs x).continuous.continuousAt (by
      rw [transport_center]
      exact mem_interior_iff_mem_nhds.mp hx)
  have heq : ∀ᶠ r in 𝓝[>] (0 : ℝ), mass r = ∫ y in closedBall x r, w y ∂m := by
    filter_upwards [(eventually_closedBall_subset hT).filter_mono nhdsWithin_le_nhds] with r hr
    exact graphMeasure_mass_eq_integral m hΩ M α c hs hc.le x r hr
  have hav := tendsto_param_ball_average m x (p := fun _ ↦ 0) (a := 0) tendsto_const_nhds
    (fun z ↦ w z.2) (Eventually.of_forall fun _ ↦ (hw.comp continuous_snd).continuousAt)
  have hratio : Tendsto (fun r ↦ mass r / m.real (closedBall x r)) (𝓝[>] 0) (𝓝 (w x)) :=
    hav.congr' (heq.mono fun r h ↦ congrArg (fun t ↦ t / m.real (closedBall x r)) h.symm)
  have hwpos : 0 < w x := mul_pos hc (growthSq_pos M α hs _)
  have hvol : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < m.real (closedBall x r) := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r) using testBall_volume_pos m x hr
  refine ⟨by simpa [w, growthSq_center] using hratio, ?_, ?_⟩
  · filter_upwards [hratio.eventually (Ioi_mem_nhds hwpos), hvol] with r hq hv
    exact (div_pos_iff_of_pos_right hv).mp hq
  · have h := hratio.mul (testBall_volume_tendsto_zero m x hd)
    rw [mul_zero] at h
    exact h.congr' (hvol.mono fun _ hv ↦ div_mul_cancel₀ _ hv.ne')

/-- The exact quadratic cost divided by the source volume has the center cost as its limit,
including tests whose center cost vanishes. -/
theorem testCost_div_volume_tendsto (M : V →L[ℝ] V) (α c : ℝ) (x : V) :
    Tendsto (fun r ↦ (c * ∫ y in closedBall x r, (scale M α (y - x) - 1) ^ 2 +
      scale M α (y - x) ^ 2 * ‖M (y - x)‖ ^ 2 ∂m) / m.real (closedBall x r))
      (𝓝[>] 0) (𝓝 (c * (Real.exp (-2 * α) - 1) ^ 2)) := by
  let f (y : V) := (scale M α (y - x) - 1) ^ 2 + scale M α (y - x) ^ 2 * ‖M (y - x)‖ ^ 2
  have hcts : Continuous f := by
    have hscale := (contDiff_scale M α).continuous.comp
      (continuous_id.sub (continuous_const (y := x)))
    exact ((hscale.sub continuous_const).pow 2).add ((hscale.pow 2).mul
      ((M.continuous.comp (continuous_id.sub continuous_const)).norm.pow 2))
  have hav := tendsto_param_ball_average m x (p := fun _ ↦ 0) (a := 0) tendsto_const_nhds
    (fun z ↦ f z.2) (Eventually.of_forall fun _ ↦ (hcts.comp continuous_snd).continuousAt)
  simpa only [f, sub_self, scale_center, map_zero, norm_zero, zero_pow (by decide : 2 ≠ 0),
    mul_zero, add_zero, mul_div_assoc] using hav.const_mul c

/-- The normalized energy of the moving block divided by the source volume tends to the
center energy term. The density may be continuous only on an open band containing its
center value. The normalizing mass may be any function tending to zero. -/
theorem testEnergy_div_volume_tendsto (M : V →L[ℝ] V) (α c : ℝ) {s : ℝ} (hs : s ∈ Icc 0 1)
    (x : V) (F : ℝ → ℝ) {band : Set ℝ} (hopen : IsOpen band) (hF : ContinuousOn F band)
    (hJ : 0 < (ContinuousLinearMap.id ℝ V - fraction M α s 0 • M).det)
    (hc : c * ((1 - s) * Real.exp (-2 * α) + s) ^ 2 /
      (ContinuousLinearMap.id ℝ V - fraction M α s 0 • M).det ∈ band)
    {mass : ℝ → ℝ} (hm : Tendsto mass (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r ↦ (∫ y in closedBall x r, F (densityRatio M α c s x y / (1 + mass r)) *
        jacobian M α s x y ∂m) / m.real (closedBall x r))
      (𝓝[>] 0) (𝓝 (centerEnergyTerm F M α c s)) := by
  let J := jacobian M α s x
  let u (z : ℝ × V) := densityRatio M α c s x z.2 / (1 + z.1)
  have hJcts : Continuous (fun z : ℝ × V ↦ J z.2) :=
    (continuous_jacobian M α hs x).comp continuous_snd
  have hden : Continuous (fun z : ℝ × V ↦ 1 + z.1) := continuous_const.add continuous_fst
  have hnum : Continuous (fun z : ℝ × V ↦ c * growthSq M α s (z.2 - x)) :=
    continuous_const.mul ((continuous_growthSq M α s).comp (continuous_snd.sub continuous_const))
  have hu (z : ℝ × V) (hj : J z.2 ≠ 0) (hp : 1 + z.1 ≠ 0) : ContinuousAt u z :=
    (hnum.continuousAt.div hJcts.continuousAt hj).div hden.continuousAt hp
  have hj0 : 0 < J x := by rwa [show J x = _ from jacobian_center M α hs x]
  have huc : u (0, x) ∈ band := by
    simpa [u, densityRatio, growthSq_center, jacobian_center M α hs x] using hc
  have hlocal : ∀ᶠ z : ℝ × V in 𝓝 (0, x), ContinuousAt (fun w ↦ F (u w) * J w.2) z := by
    filter_upwards [hJcts.continuousAt.eventually (Ioi_mem_nhds hj0),
      hden.continuousAt.eventually (Ioi_mem_nhds (by norm_num : 0 < 1 + (0 : ℝ))),
      (hu (0, x) hj0.ne' (by norm_num)).eventually (hopen.mem_nhds huc)] with z hz hp hzband
    exact ((hF.continuousAt (hopen.mem_nhds hzband)).comp
      (hu z hz.ne' hp.ne')).mul hJcts.continuousAt
  have h := tendsto_param_ball_average m x hm (fun z ↦ F (u z) * J z.2) hlocal
  simpa only [u, J, densityRatio, sub_self, growthSq_center, jacobian_center M α hs x,
    add_zero, div_one, centerEnergyTerm] using h

/-- The normalized energy limit with the mass of the actual `s`-slice as the normalization
parameter. The center density and the normalized densities need only stay in the test band
in a neighborhood of the base point. -/
theorem graphMeasure_energy_div_volume_tendsto {Ω : Set V} (hΩ : MeasurableSet Ω)
    (M : V →L[ℝ] V) (α c : ℝ) {s : ℝ} (hs : s ∈ Icc 0 1) (hc : 0 < c)
    (x : V) (hx : x ∈ interior Ω) (hd : 1 ≤ Module.finrank ℝ V)
    (F : ℝ → ℝ) {band : Set ℝ} (hopen : IsOpen band) (hF : ContinuousOn F band)
    (hJ : 0 < (ContinuousLinearMap.id ℝ V - fraction M α s 0 • M).det)
    (hband : c * ((1 - s) * Real.exp (-2 * α) + s) ^ 2 /
      (ContinuousLinearMap.id ℝ V - fraction M α s 0 • M).det ∈ band) :
    let mass := fun r ↦ ((graphMeasure m Ω M α c s x r).toFiniteMeasure.mass : ℝ)
    Tendsto (fun r ↦ (∫ y in closedBall x r, F (densityRatio M α c s x y / (1 + mass r)) *
        jacobian M α s x y ∂m) / m.real (closedBall x r))
      (𝓝[>] 0) (𝓝 (centerEnergyTerm F M α c s)) :=
  testEnergy_div_volume_tendsto m M α c hs x F hopen hF hJ hband
    (graphMeasure_mass_limits m hΩ M α c hs hc x hx hd).2.2

end EVIPaper.QuadraticTest

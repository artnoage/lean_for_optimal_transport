module

public import CurvatureSign.Metric.SpaceOnlyHybrid
public import CurvatureSign.Transport.CommonBasePlan
public import CurvatureSign.Transport.EnergyLowerSemicontinuity
public import CurvatureSign.Transport.CAT0Chords

/-!
# Curves glued over the anchor in `W₂(Y)` (Theorem `t:w2-arrival`, items 1–3)

Formalizes Theorem `t:w2-arrival` (1)–(3) of the paper for an abstract base satisfying
(`e:base-sc`).

`BaseSemiconvexPairing Y K₀` is hypothesis (`e:base-sc`) on a complete separable metric space
`(Y, d)`: a measurable constant-speed geodesic selector `geo` and a measurable bounded pairing
`pair` with `F_q(p) - F_q(z) ≤ pair z p q + K₀ d(p, z)²` and
`pair z p q ≤ liminf_{s↓0} (F_z(p) - F_z(geo p q s)) / s`. The only instance proved in this
library is `BaseSemiconvexPairing.ofCAT0` (`K₀ = 0`). The surface of Theorem `t:surface` and item
(4) of `t:w2-arrival` are not formalized.

1. `t:w2-arrival`(1): the curves glued over the anchor satisfy the arrival inequality
   (`semiconvex_gluedCurve`, `arrivalRateBound_gluedCurve`), and on every bounded
   `K ⊆ W₂(Y)` they form an arrival family with `S ≡ 0`, `L = C = 0`, `c₀ = K₀`, `ω ≡ 0`,
   `V = 2 * D` (`toArrivalFamilyOn`).
2. `t:w2-arrival`(2): a proper lower semicontinuous energy that is `λ`-convex along some glued
   curve for all `a, x, w` in its domain is weakly geodesically `λ`-convex
   (`msConvex_of_gluedConvex`) and has all conclusions of `t:arrival-generation`
   (`gluedConvex_generation`; `generation_of_gluedConvex` is the same with weak convexity
   assumed through `GenerationStanding`).
3. `t:w2-arrival`(3): potential and interaction energies whose integrands are convex along
   `geo` / `geo × geo` (`potential_interaction_generation`).

Author: antigravity (docstrings and names aligned with the paper, and item (2) completed, by
claude, 2026-12-08)
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set Filter MeasureTheory TopologicalSpace Topology GradientFlows EVIPaper EVIPaper.Sec2
  EVIPaper.Sec5 MetricFlows

/-! ### Section 1: Base semiconvexity with a geodesic pairing (`e:base-sc`) -/

/-- Hypothesis (`e:base-sc`) of Theorem `t:w2-arrival`:
a measurable constant-speed geodesic selector `geo` and a measurable tangent pairing `pair`
satisfying the global semiconvexity bound with constant `K₀ ≥ 0` and the first-variation
arrival bound along `geo`. -/
structure BaseSemiconvexPairing (Y : Type*) [MetricSpace Y] [MeasurableSpace Y] (K₀ : ℝ) where
  K₀_nonneg : 0 ≤ K₀
  geo : Y → Y → ℝ → Y
  geo_between : ∀ p q : Y, IsGeodesicBetween (geo p q) p q
  geo_measurable : ∀ t ∈ Icc (0 : ℝ) 1, Measurable (fun pq : Y × Y ↦ geo pq.1 pq.2 t)
  pair : Y → Y → Y → ℝ
  pair_measurable : Measurable (fun p : Y × Y × Y ↦ pair p.1 p.2.1 p.2.2)
  pair_bound : ∀ z p q : Y, |pair z p q| ≤ dist z p * dist p q
  semiconvex : ∀ z p q : Y, Fsq q p - Fsq q z ≤ pair z p q + K₀ * dist p z ^ 2
  firstvar : ∀ z p q : Y, ∀ ε > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ),
    pair z p q - ε ≤ (Fsq z p - Fsq z (geo p q s)) / s

/-- Every `CAT(0)` geodesic base satisfies `BaseSemiconvexPairing Y 0` with `geo = baseChord`
and the Euclidean cosine-law pairing `pair z p q = (d(p,z)² + d(p,q)² - d(z,q)²) / 2`. -/
noncomputable def BaseSemiconvexPairing.ofCAT0 {Y : Type*} [MetricSpace Y] [GeodesicSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [SeparableSpace Y] (C : CAT0On (univ : Set Y)) :
    BaseSemiconvexPairing Y 0 where
  K₀_nonneg := le_rfl
  geo := baseChord
  geo_between := baseChord_between
  geo_measurable := fun t ht ↦ (cat0_endpoint_lipschitz C ht).continuous.measurable
  pair := fun z p q ↦ (dist p z ^ 2 + dist p q ^ 2 - dist z q ^ 2) / 2
  pair_measurable := by fun_prop
  pair_bound := fun z p q ↦ by
    have htri1 : dist z q ≤ dist z p + dist p q := dist_triangle z p q
    have htri2 : dist p z ≤ dist z q + dist p q := by
      have := dist_triangle p q z; rw [dist_comm q z] at this; linarith only [this]
    have htri3 : dist p q ≤ dist z q + dist p z := by
      have := dist_triangle p z q; linarith only [this]
    have hsq1 : dist z q ^ 2 ≤ (dist z p + dist p q) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg htri1 2
    have hsq2 : (dist p z - dist p q) ^ 2 ≤ dist z q ^ 2 := by
      have habs : |dist p z - dist p q| ≤ dist z q :=
        abs_le.mpr ⟨by linarith only [htri3], by linarith only [htri2]⟩
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [abs_le, dist_comm z p]
    rw [dist_comm z p] at hsq1
    exact ⟨by nlinarith only [hsq1], by nlinarith only [hsq2]⟩
  semiconvex := fun z p q ↦ by
    unfold Fsq
    rw [dist_comm z q]
    have : 0 ≤ dist p z ^ 2 := sq_nonneg _
    linarith only [this]
  firstvar := fun z p q ε hε ↦ by
    let δ := min (1 : ℝ) (2 * ε / (dist p q ^ 2 + 1))
    have hδ : 0 < δ := lt_min zero_lt_one (div_pos (by linarith only [hε]) (by positivity))
    filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
    have hs0 : 0 < s := hs.1
    have hs1 : s ≤ 1 := hs.2.le.trans (min_le_left _ _)
    have hsε : s * dist p q ^ 2 / 2 ≤ ε := by
      have h1 : s ≤ 2 * ε / (dist p q ^ 2 + 1) := hs.2.le.trans (min_le_right _ _)
      have h2 : s * (dist p q ^ 2 + 1) ≤ 2 * ε := (le_div_iff₀ (by positivity)).mp h1
      nlinarith only [h2, hs0]
    have hcat := cat0_anchor_sq C z (baseChord_between p q) ⟨hs0.le, hs1⟩
    rw [le_div_iff₀ hs0]
    unfold Fsq
    rw [dist_comm p z, dist_comm (baseChord p q s) z]
    nlinarith only [hcat, hsε, hs0]

/-! ### Section 2: Glued particle curves and Wasserstein geodesics from `BaseSemiconvexPairing` -/

namespace BaseSemiconvexPairing

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] {K₀ : ℝ}
  (B : BaseSemiconvexPairing Y K₀)

/-- Particle interpolation along `B.geo` on the 3-particle space `Y × Y × Y`. -/
def gluedPoint (t : unitInterval) (p : Y × Y × Y) : Y :=
  B.geo p.2.1 p.2.2 t

theorem measurable_gluedPoint (t : unitInterval) : Measurable (B.gluedPoint t) :=
  (B.geo_measurable t t.2).comp measurable_snd

variable [BorelSpace Y] [SeparableSpace Y]

/-- Every interpolated marginal along `B.geo` has finite second moment. -/
theorem moment_gluedPoint {a μ₀ μ₁ : Wasserstein Y 2} (P : CommonBasePlan a μ₀ μ₁)
    (t : unitInterval) :
    HasFiniteMoment 2 ((P.law.map (B.gluedPoint t) : ProbabilityMeasure Y) : Measure Y) := by
  obtain ⟨o⟩ := a.toProbabilityMeasure.nonempty
  have I₀ := integrable_mapped_radius P.law (measurable_fst.comp measurable_snd)
    (P.map_left.symm ▸ μ₀.hasFiniteMoment) o
  have I₁ := integrable_mapped_radius P.law (measurable_snd.comp measurable_snd)
    (P.map_right.symm ▸ μ₁.hasFiniteMoment) o
  have ht := B.measurable_gluedPoint t
  apply hasFiniteMoment_of_mapped_radius P.law ht o
  apply ((I₀.const_mul 8).add (I₁.const_mul 2)).mono'
    ((ht.dist measurable_const).pow_const (2 : ℕ)).aestronglyMeasurable
  apply ae_of_all
  intro p
  have hg := B.geo_between p.2.1 p.2.2
  have h1 : dist p.2.1 (B.gluedPoint t p) ≤ dist p.2.1 p.2.2 := by
    have h0 := hg.1.dist_eq 0 zero_mem_unit t t.2
    rw [hg.2.1, hg.2.2, sub_zero, abs_of_nonneg t.2.1] at h0
    change dist p.2.1 (B.geo p.2.1 p.2.2 t) ≤ _
    rw [h0]
    exact mul_le_of_le_one_left dist_nonneg t.2.2
  have h2 : dist (B.gluedPoint t p) o ≤ 2 * dist p.2.1 o + dist p.2.2 o := by
    have ht1 : dist (B.gluedPoint t p) o ≤ dist (B.gluedPoint t p) p.2.1 + dist p.2.1 o :=
      dist_triangle _ _ _
    have ht2 : dist p.2.1 p.2.2 ≤ dist p.2.1 o + dist o p.2.2 := dist_triangle _ _ _
    rw [dist_comm (B.gluedPoint t p) p.2.1] at ht1
    rw [dist_comm o p.2.2] at ht2
    linarith only [h1, ht1, ht2]
  have hsq : dist (B.gluedPoint t p) o ^ 2 ≤ (2 * dist p.2.1 o + dist p.2.2 o) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg h2 2
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_sq, Function.comp_apply]
  nlinarith only [hsq, sq_nonneg (2 * dist p.2.1 o - dist p.2.2 o)]

/-- Glued Wasserstein comparison curve `t ↦ (B.gluedPoint t)_# P.law` extended constantly
outside `[0, 1]`. -/
noncomputable def gluedCurve {a μ₀ μ₁ : Wasserstein Y 2} (P : CommonBasePlan a μ₀ μ₁)
    (t : ℝ) : Wasserstein Y 2 :=
  ⟨P.law.map (B.gluedPoint (projIcc 0 1 zero_le_one t)),
    B.moment_gluedPoint P (projIcc 0 1 zero_le_one t)⟩

theorem gluedCurve_zero {a μ₀ μ₁ : Wasserstein Y 2} (P : CommonBasePlan a μ₀ μ₁) :
    B.gluedCurve P 0 = μ₀ := by
  apply Wasserstein.ext'
  change P.law.map (B.gluedPoint (projIcc 0 1 zero_le_one 0)) = _
  rw [show projIcc 0 1 zero_le_one (0 : ℝ) = 0 from projIcc_of_mem zero_le_one zero_mem_unit]
  rw [show B.gluedPoint 0 = (fun p ↦ p.2.1) from funext fun p ↦
    (B.geo_between p.2.1 p.2.2).2.1]
  exact P.map_left

theorem gluedCurve_one {a μ₀ μ₁ : Wasserstein Y 2} (P : CommonBasePlan a μ₀ μ₁) :
    B.gluedCurve P 1 = μ₁ := by
  apply Wasserstein.ext'
  change P.law.map (B.gluedPoint (projIcc 0 1 zero_le_one 1)) = _
  rw [show projIcc 0 1 zero_le_one (1 : ℝ) = 1 from projIcc_of_mem zero_le_one one_mem_unit]
  rw [show B.gluedPoint 1 = (fun p ↦ p.2.2) from funext fun p ↦
    (B.geo_between p.2.1 p.2.2).2.2]
  exact P.map_right

variable [CompleteSpace Y]

/-- Time-Lipschitz bound along `B.gluedCurve P` with speed `√(P.modelCost)`. -/
theorem dist_gluedCurve_le {a μ₀ μ₁ : Wasserstein Y 2} (P : CommonBasePlan a μ₀ μ₁)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (B.gluedCurve P s) (B.gluedCurve P t) ≤ |t - s| * Real.sqrt P.modelCost := by
  apply (sq_le_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt P.modelCost_nonneg]
  have hs' : projIcc 0 1 zero_le_one s = ⟨s, hs⟩ := projIcc_of_mem zero_le_one hs
  have ht' : projIcc 0 1 zero_le_one t = ⟨t, ht⟩ := projIcc_of_mem zero_le_one ht
  have hle := wasserstein_sq_le_particle_cost P.law (B.measurable_gluedPoint ⟨s, hs⟩)
    (B.measurable_gluedPoint ⟨t, ht⟩) (μ := B.gluedCurve P s) (ν := B.gluedCurve P t)
    (by dsimp [gluedCurve]; rw [hs']) (by dsimp [gluedCurve]; rw [ht'])
  apply hle.trans_eq
  rw [CommonBasePlan.modelCost, ← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro p
  have hg := B.geo_between p.2.1 p.2.2
  simp only [gluedPoint, hg.1.dist_eq s hs t ht, hg.2.1, hg.2.2, mul_pow]

/-- `√(P.modelCost) ≤ dist a μ₀ + dist a μ₁` by the triangle inequality and Cauchy–Schwarz. -/
theorem sqrt_modelCost_le {a μ₀ μ₁ : Wasserstein Y 2} (P : CommonBasePlan a μ₀ μ₁) :
    Real.sqrt P.modelCost ≤ dist a μ₀ + dist a μ₁ := by
  have hz : Measurable (@Prod.fst Y (Y × Y)) := measurable_fst
  have hx : Measurable (fun p : Y × Y × Y ↦ p.2.1) := measurable_fst.comp measurable_snd
  have hy : Measurable (fun p : Y × Y × Y ↦ p.2.2) := measurable_snd.comp measurable_snd
  have Iz : HasFiniteMoment 2 ((P.law.map (@Prod.fst Y (Y × Y)) : ProbabilityMeasure Y) : Measure Y) :=
    P.map_anchor.symm ▸ a.hasFiniteMoment
  have Ix : HasFiniteMoment 2 ((P.law.map (fun p : Y × Y × Y ↦ p.2.1) : ProbabilityMeasure Y) : Measure Y) :=
    P.map_left.symm ▸ μ₀.hasFiniteMoment
  have Iy : HasFiniteMoment 2 ((P.law.map (fun p : Y × Y × Y ↦ p.2.2) : ProbabilityMeasure Y) : Measure Y) :=
    P.map_right.symm ▸ μ₁.hasFiniteMoment
  have I₀ := integrable_mapped_distance P.law hz hx Iz Ix
  have I₁ := integrable_mapped_distance P.law hz hy Iz Iy
  have IQ := integrable_mapped_distance P.law hx hy Ix Iy
  have L₀ := wasserstein_sq_eq_particle_cost P.law hz hx P.left_optimal
  have L₁ := wasserstein_sq_eq_particle_cost P.law hz hy P.right_optimal
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (add_nonneg dist_nonneg dist_nonneg)).mp
  rw [Real.sq_sqrt P.modelCost_nonneg, CommonBasePlan.modelCost]
  have hprod : ∀ t : ℝ, 0 < t →
      ∫ p, dist p.2.1 p.2.2 ^ 2 ∂(P.law : Measure (Y × Y × Y)) ≤
        (1 + t) * dist a μ₀ ^ 2 + (1 + t⁻¹) * dist a μ₁ ^ 2 := by
    intro t ht
    have hpt : ∀ p : Y × Y × Y,
        dist p.2.1 p.2.2 ^ 2 ≤ (1 + t) * dist p.1 p.2.1 ^ 2 + (1 + t⁻¹) * dist p.1 p.2.2 ^ 2 := by
      intro p
      have htri : dist p.2.1 p.2.2 ≤ dist p.1 p.2.1 + dist p.1 p.2.2 := by
        have := dist_triangle p.2.1 p.1 p.2.2; rwa [dist_comm p.2.1 p.1] at this
      have hsq : dist p.2.1 p.2.2 ^ 2 ≤ (dist p.1 p.2.1 + dist p.1 p.2.2) ^ 2 :=
        pow_le_pow_left₀ dist_nonneg htri 2
      have ham : 2 * dist p.1 p.2.1 * dist p.1 p.2.2 ≤
          t * dist p.1 p.2.1 ^ 2 + t⁻¹ * dist p.1 p.2.2 ^ 2 := by
        have h0 : 0 ≤ (Real.sqrt t * dist p.1 p.2.1 - (Real.sqrt t)⁻¹ * dist p.1 p.2.2) ^ 2 :=
          sq_nonneg _
        have hs1 : (Real.sqrt t * dist p.1 p.2.1) ^ 2 = t * dist p.1 p.2.1 ^ 2 := by
          rw [mul_pow, Real.sq_sqrt ht.le]
        have hs2 : ((Real.sqrt t)⁻¹ * dist p.1 p.2.2) ^ 2 = t⁻¹ * dist p.1 p.2.2 ^ 2 := by
          rw [mul_pow, inv_pow, Real.sq_sqrt ht.le]
        have hs3 : (Real.sqrt t * dist p.1 p.2.1) * ((Real.sqrt t)⁻¹ * dist p.1 p.2.2) =
            dist p.1 p.2.1 * dist p.1 p.2.2 := by
          calc (Real.sqrt t * dist p.1 p.2.1) * ((Real.sqrt t)⁻¹ * dist p.1 p.2.2)
              = (Real.sqrt t * (Real.sqrt t)⁻¹) * (dist p.1 p.2.1 * dist p.1 p.2.2) := by ring
            _ = dist p.1 p.2.1 * dist p.1 p.2.2 := by
                rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr ht).ne', one_mul]
        linarith only [h0, hs1, hs2, hs3,
          show (Real.sqrt t * dist p.1 p.2.1 - (Real.sqrt t)⁻¹ * dist p.1 p.2.2) ^ 2 =
            (Real.sqrt t * dist p.1 p.2.1) ^ 2 -
              2 * ((Real.sqrt t * dist p.1 p.2.1) * ((Real.sqrt t)⁻¹ * dist p.1 p.2.2)) +
              ((Real.sqrt t)⁻¹ * dist p.1 p.2.2) ^ 2 by ring]
      linarith only [hsq, ham]
    have hmono := integral_mono IQ ((I₀.const_mul (1 + t)).add (I₁.const_mul (1 + t⁻¹))) hpt
    simp only [Pi.add_apply] at hmono
    rw [integral_add (I₀.const_mul _) (I₁.const_mul _), integral_const_mul, integral_const_mul,
      ← L₀, ← L₁] at hmono
    exact hmono
  by_cases ha0 : dist a μ₀ = 0
  · have hlim : ∀ ε > 0, ∫ p, dist p.2.1 p.2.2 ^ 2 ∂(P.law : Measure (Y × Y × Y)) ≤
        (dist a μ₀ + dist a μ₁) ^ 2 + ε := by
      intro ε hε
      let t := max 1 (dist a μ₁ ^ 2 / ε)
      have ht : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have h1 := hprod t ht
      rw [ha0] at h1 ⊢
      have ht_inv : t⁻¹ * dist a μ₁ ^ 2 ≤ ε := by
        have h2 : dist a μ₁ ^ 2 / ε ≤ t := le_max_right _ _
        have h3 : dist a μ₁ ^ 2 ≤ t * ε := (div_le_iff₀ hε).mp h2
        have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr ht.le)
        rwa [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul] at h4
      nlinarith only [h1, ht_inv]
    exact le_of_forall_pos_le_add hlim
  · by_cases ha1 : dist a μ₁ = 0
    · have hlim : ∀ ε > 0, ∫ p, dist p.2.1 p.2.2 ^ 2 ∂(P.law : Measure (Y × Y × Y)) ≤
          (dist a μ₀ + dist a μ₁) ^ 2 + ε := by
        intro ε hε
        let t := min 1 (ε / (dist a μ₀ ^ 2 + 1))
        have ht : 0 < t := lt_min zero_lt_one (div_pos hε (by positivity))
        have h1 := hprod t ht
        rw [ha1] at h1 ⊢
        have ht_bd : t * dist a μ₀ ^ 2 ≤ ε := by
          have h2 : t ≤ ε / (dist a μ₀ ^ 2 + 1) := min_le_right _ _
          have h3 : t * (dist a μ₀ ^ 2 + 1) ≤ ε := (le_div_iff₀ (by positivity)).mp h2
          nlinarith only [h3, ht]
        nlinarith only [h1, ht_bd]
      exact le_of_forall_pos_le_add hlim
    · have hd0 : 0 < dist a μ₀ := lt_of_le_of_ne dist_nonneg (Ne.symm ha0)
      have hd1 : 0 < dist a μ₁ := lt_of_le_of_ne dist_nonneg (Ne.symm ha1)
      have h1 := hprod (dist a μ₁ / dist a μ₀) (div_pos hd1 hd0)
      have heq : (1 + dist a μ₁ / dist a μ₀) * dist a μ₀ ^ 2 +
          (1 + (dist a μ₁ / dist a μ₀)⁻¹) * dist a μ₁ ^ 2 =
          (dist a μ₀ + dist a μ₁) ^ 2 := by
        field_simp [hd0.ne', hd1.ne']; ring
      linarith only [h1, heq]

/-- A plan glued over the base point itself (anchor `= μ`) has cost `dist μ ν ^ 2`. -/
theorem modelCost_eq_of_anchor_eq_left {μ ν : Wasserstein Y 2} (P : CommonBasePlan μ μ ν) :
    P.modelCost = dist μ ν ^ 2 := by
  have hzero : ∫ p, dist p.1 p.2.1 ^ 2 ∂(P.law : Measure (Y × Y × Y)) = 0 := by
    have h := wasserstein_sq_eq_particle_cost P.law measurable_fst
      (measurable_fst.comp measurable_snd) P.left_optimal
    simpa only [dist_self, sq, mul_zero, Function.comp_apply] using h.symm
  have hIleft : Integrable (fun p : Y × Y × Y ↦ dist p.1 p.2.1 ^ 2)
      (P.law : Measure (Y × Y × Y)) :=
    integrable_mapped_distance P.law measurable_fst (measurable_fst.comp measurable_snd)
      (P.map_anchor.symm ▸ μ.hasFiniteMoment) (P.map_left.symm ▸ μ.hasFiniteMoment)
  have hae : ∀ᵐ p ∂(P.law : Measure (Y × Y × Y)), p.1 = p.2.1 := by
    have h0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hIleft).mp hzero
    filter_upwards [h0] with p hp
    exact dist_eq_zero.mp (sq_eq_zero_iff.mp hp)
  rw [CommonBasePlan.modelCost]
  have hright := wasserstein_sq_eq_particle_cost P.law measurable_fst
    (measurable_snd.comp measurable_snd) P.right_optimal
  rw [hright]
  apply integral_congr_ae
  filter_upwards [hae] with p hp
  simp only [Function.comp_apply, hp]

/-- The curve glued over the base point itself (anchor `= μ`) is a constant-speed minimizing
geodesic of `W₂(Y)` from `μ` to `ν`. This is the step "take `a = x`" in the proof of
`t:w2-arrival`(2). -/
theorem gluedCurve_between_of_anchor_eq_left {μ ν : Wasserstein Y 2} (P : CommonBasePlan μ μ ν) :
    IsGeodesicBetween (B.gluedCurve P) μ ν := by
  have hcost : P.modelCost = dist μ ν ^ 2 := modelCost_eq_of_anchor_eq_left P
  have hγ0 : B.gluedCurve P 0 = μ := B.gluedCurve_zero P
  have hγ1 : B.gluedCurve P 1 = ν := B.gluedCurve_one P
  have hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (B.gluedCurve P s) (B.gluedCurve P t) ≤ |t - s| * dist μ ν := by
    intro s hs t ht
    have h := B.dist_gluedCurve_le P hs ht
    rwa [hcost, Real.sqrt_sq dist_nonneg] at h
  refine ⟨⟨fun s hs t ht ↦ ?_⟩, hγ0, hγ1⟩
  rw [hγ0, hγ1]
  have hord : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b →
      dist (B.gluedCurve P a) (B.gluedCurve P b) = (b - a) * dist μ ν := by
    intro a ha b hb hab
    have h1 := hlip 0 zero_mem_unit a ha
    have h2 := hlip a ha b hb
    have h3 := hlip b hb 1 one_mem_unit
    rw [hγ0, sub_zero, abs_of_nonneg ha.1] at h1
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at h2
    rw [hγ1, abs_of_nonneg (sub_nonneg.mpr hb.2)] at h3
    linarith [dist_triangle μ (B.gluedCurve P a) (B.gluedCurve P b),
      dist_triangle μ (B.gluedCurve P b) ν]
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]; exact hord s hs t ht hst
  · rw [dist_comm, abs_of_nonpos (sub_nonpos.mpr hts), neg_sub]; exact hord t ht s hs hts

/-- Constant-speed minimizing geodesic in `W₂(Y)` between any two laws `μ, ν`, obtained by
pushing an optimal coupling forward along `B.geo`. -/
noncomputable def wassersteinGeodesic (μ ν : Wasserstein Y 2) : ℝ → Wasserstein Y 2 :=
  B.gluedCurve (exists_commonBasePlan μ μ ν).some

theorem wassersteinGeodesic_between (μ ν : Wasserstein Y 2) :
    IsGeodesicBetween (B.wassersteinGeodesic μ ν) μ ν :=
  B.gluedCurve_between_of_anchor_eq_left _

/-! ### Section 3: Arrival inequality along glued curves (`t:w2-arrival`(1)) -/

/-- Expected tangent pairing along a glued 3-plan `P : CommonBasePlan a x w`. -/
noncomputable def expectedPairing {a x w : Wasserstein Y 2} (P : CommonBasePlan a x w) : ℝ :=
  ∫ p, B.pair p.1 p.2.1 p.2.2 ∂(P.law : Measure (Y × Y × Y))

omit [CompleteSpace Y] in
theorem integrable_pair {a x w : Wasserstein Y 2} (P : CommonBasePlan a x w) :
    Integrable (fun p : Y × Y × Y ↦ B.pair p.1 p.2.1 p.2.2) (P.law : Measure (Y × Y × Y)) := by
  have hz : Measurable (@Prod.fst Y (Y × Y)) := measurable_fst
  have hx : Measurable (fun p : Y × Y × Y ↦ p.2.1) := measurable_fst.comp measurable_snd
  have hy : Measurable (fun p : Y × Y × Y ↦ p.2.2) := measurable_snd.comp measurable_snd
  have Iz : HasFiniteMoment 2 ((P.law.map (@Prod.fst Y (Y × Y)) : ProbabilityMeasure Y) : Measure Y) :=
    P.map_anchor.symm ▸ a.hasFiniteMoment
  have Ix : HasFiniteMoment 2 ((P.law.map (fun p : Y × Y × Y ↦ p.2.1) : ProbabilityMeasure Y) : Measure Y) :=
    P.map_left.symm ▸ x.hasFiniteMoment
  have Iy : HasFiniteMoment 2 ((P.law.map (fun p : Y × Y × Y ↦ p.2.2) : ProbabilityMeasure Y) : Measure Y) :=
    P.map_right.symm ▸ w.hasFiniteMoment
  have I₀ := integrable_mapped_distance P.law hz hx Iz Ix
  have IQ := integrable_mapped_distance P.law hx hy Ix Iy
  apply (I₀.add IQ).mono' B.pair_measurable.aestronglyMeasurable
  apply ae_of_all
  intro p
  rw [Real.norm_eq_abs]
  have h1 := B.pair_bound p.1 p.2.1 p.2.2
  simp only [Pi.add_apply]
  nlinarith only [h1, sq_nonneg (dist p.1 p.2.1 - dist p.2.1 p.2.2)]

/-- **Arrival bound along glued curves via Dominated Convergence:**
`B.expectedPairing P ≤ limsup_{s ↓ 0} (F_a(x) - F_a(B.gluedCurve P s)) / s`. -/
theorem arrivalRateBound_gluedCurve {a x w : Wasserstein Y 2} (P : CommonBasePlan a x w) :
    ArrivalRateBound a x (B.gluedCurve P) (B.expectedPairing P) := by
  have hz : Measurable (@Prod.fst Y (Y × Y)) := measurable_fst
  have hx : Measurable (fun p : Y × Y × Y ↦ p.2.1) := measurable_fst.comp measurable_snd
  have hy : Measurable (fun p : Y × Y × Y ↦ p.2.2) := measurable_snd.comp measurable_snd
  have Iz : HasFiniteMoment 2 ((P.law.map (@Prod.fst Y (Y × Y)) : ProbabilityMeasure Y) : Measure Y) :=
    P.map_anchor.symm ▸ a.hasFiniteMoment
  have Ix : HasFiniteMoment 2 ((P.law.map (fun p : Y × Y × Y ↦ p.2.1) : ProbabilityMeasure Y) : Measure Y) :=
    P.map_left.symm ▸ x.hasFiniteMoment
  have Iy : HasFiniteMoment 2 ((P.law.map (fun p : Y × Y × Y ↦ p.2.2) : ProbabilityMeasure Y) : Measure Y) :=
    P.map_right.symm ▸ w.hasFiniteMoment
  have I₀ := integrable_mapped_distance P.law hz hx Iz Ix
  have IQ := integrable_mapped_distance P.law hx hy Ix Iy
  let M : Y × Y × Y → ℝ := fun p ↦ dist p.1 p.2.1 ^ 2 + dist p.2.1 p.2.2 ^ 2
  have hM_int : Integrable M (P.law : Measure (Y × Y × Y)) := I₀.add IQ
  let g : ℝ → Y × Y × Y → ℝ := fun s p ↦
    (Fsq p.1 p.2.1 - Fsq p.1 (B.geo p.2.1 p.2.2 s)) / s
  have hg_bd : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ p : Y × Y × Y, |g s p| ≤ M p := by
    intro s hs p
    have hg := B.geo_between p.2.1 p.2.2
    have hstep : dist p.2.1 (B.geo p.2.1 p.2.2 s) = s * dist p.2.1 p.2.2 := by
      have h := hg.1.dist_eq 0 zero_mem_unit s ⟨hs.1.le, hs.2⟩
      rwa [hg.2.1, hg.2.2, sub_zero, abs_of_nonneg hs.1.le] at h
    have hdiff : |dist p.2.1 p.1 - dist (B.geo p.2.1 p.2.2 s) p.1| ≤ s * dist p.2.1 p.2.2 := by
      rw [← hstep]
      exact abs_dist_sub_le p.2.1 (B.geo p.2.1 p.2.2 s) p.1
    have hsum : dist p.2.1 p.1 + dist (B.geo p.2.1 p.2.2 s) p.1 ≤
        2 * dist p.1 p.2.1 + dist p.2.1 p.2.2 := by
      have htri : dist (B.geo p.2.1 p.2.2 s) p.1 ≤ dist (B.geo p.2.1 p.2.2 s) p.2.1 + dist p.2.1 p.1 :=
        dist_triangle _ _ _
      rw [dist_comm (B.geo p.2.1 p.2.2 s) p.2.1, hstep, dist_comm p.2.1 p.1] at htri
      rw [dist_comm p.2.1 p.1]
      have hle : s * dist p.2.1 p.2.2 ≤ dist p.2.1 p.2.2 := mul_le_of_le_one_left dist_nonneg hs.2
      linarith only [htri, hle]
    have hmul : |dist p.2.1 p.1 ^ 2 - dist (B.geo p.2.1 p.2.2 s) p.1 ^ 2| ≤
        s * dist p.2.1 p.2.2 * (2 * dist p.1 p.2.1 + dist p.2.1 p.2.2) := by
      rw [show dist p.2.1 p.1 ^ 2 - dist (B.geo p.2.1 p.2.2 s) p.1 ^ 2 =
          (dist p.2.1 p.1 - dist (B.geo p.2.1 p.2.2 s) p.1) *
          (dist p.2.1 p.1 + dist (B.geo p.2.1 p.2.2 s) p.1) by ring,
        abs_mul, abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
      exact mul_le_mul hdiff hsum (add_nonneg dist_nonneg dist_nonneg) (mul_nonneg hs.1.le dist_nonneg)
    have hnum : |Fsq p.1 p.2.1 - Fsq p.1 (B.geo p.2.1 p.2.2 s)| ≤ s * M p := by
      have heq : Fsq p.1 p.2.1 - Fsq p.1 (B.geo p.2.1 p.2.2 s) =
          (dist p.2.1 p.1 ^ 2 - dist (B.geo p.2.1 p.2.2 s) p.1 ^ 2) / 2 := by unfold Fsq; ring
      rw [heq, abs_div, show |(2 : ℝ)| = 2 by norm_num, div_le_iff₀ two_pos]
      dsimp only [M]
      have hsq : 0 ≤ (dist p.1 p.2.1 - dist p.2.1 p.2.2) ^ 2 := sq_nonneg _
      nlinarith only [hmul, hsq, hs.1]
    dsimp only [g]
    rw [abs_div, abs_of_pos hs.1, div_le_iff₀ hs.1]
    linarith only [hnum]
  have hF_le : ∀ s ∈ Ioc (0 : ℝ) 1,
      ∫ p, g s p ∂(P.law : Measure (Y × Y × Y)) ≤ (Fsq a x - Fsq a (B.gluedCurve P s)) / s := by
    intro s hs
    have hs_mem : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
    have hs' : projIcc 0 1 zero_le_one s = ⟨s, hs_mem⟩ := projIcc_of_mem zero_le_one hs_mem
    have hL := wasserstein_sq_eq_particle_cost P.law hz hx P.left_optimal
    have hU := wasserstein_sq_le_particle_cost P.law hz (B.measurable_gluedPoint ⟨s, hs_mem⟩)
      P.map_anchor (ν := B.gluedCurve P s) (by dsimp [gluedCurve]; rw [hs'])
    have It := integrable_mapped_distance P.law hz (B.measurable_gluedPoint ⟨s, hs_mem⟩)
      Iz (B.moment_gluedPoint P ⟨s, hs_mem⟩)
    have heq_int : ∫ p, g s p ∂(P.law : Measure (Y × Y × Y)) =
        (1 / (2 * s)) * ((∫ p, dist p.1 p.2.1 ^ 2 ∂(P.law : Measure (Y × Y × Y))) -
          ∫ p, dist p.1 (B.gluedPoint ⟨s, hs_mem⟩ p) ^ 2 ∂(P.law : Measure (Y × Y × Y))) := by
      rw [← integral_sub I₀ It, ← integral_const_mul]
      apply integral_congr_ae
      apply ae_of_all
      intro p
      dsimp only [g, Fsq, gluedPoint]
      rw [dist_comm p.2.1 p.1, dist_comm (B.geo p.2.1 p.2.2 s) p.1]
      ring
    rw [heq_int, ← hL]
    unfold Fsq
    rw [dist_comm x a, dist_comm (B.gluedCurve P s) a]
    have hcoef : 0 < 1 / (2 * s) := div_pos zero_lt_one (mul_pos two_pos hs.1)
    have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_left hU (dist a x ^ 2)) hcoef.le
    calc (1 / (2 * s)) * (dist a x ^ 2 - ∫ p, dist p.1 (B.gluedPoint ⟨s, hs_mem⟩ p) ^ 2 ∂(P.law : Measure (Y × Y × Y)))
        ≤ (1 / (2 * s)) * (dist a x ^ 2 - dist a (B.gluedCurve P s) ^ 2) := hmul
      _ = (1 / 2 * dist a x ^ 2 - 1 / 2 * dist a (B.gluedCurve P s) ^ 2) / s := by ring
  -- Dominated convergence along `s_n = 1 / (n + 2) → 0` for `h_n(p) = min (g s_n p) (pair p)`
  let sn : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have hsn_mem : ∀ n : ℕ, sn n ∈ Ioc (0 : ℝ) 1 := fun n ↦
    ⟨by dsimp [sn]; positivity, by dsimp [sn]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]⟩
  have hsn_tend : Tendsto sn atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun n ↦ (hsn_mem n).1⟩
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    exact h1.congr fun n ↦ by dsimp only [sn, Function.comp_apply]; push_cast; ring
  let hn : ℕ → Y × Y × Y → ℝ := fun n p ↦ min (g (sn n) p) (B.pair p.1 p.2.1 p.2.2)
  have hgn_meas : ∀ n : ℕ, Measurable (g (sn n)) := fun n ↦ by
    have hgm := B.measurable_gluedPoint ⟨sn n, (hsn_mem n).1.le, (hsn_mem n).2⟩
    have hf1 : Measurable (fun p : Y × Y × Y ↦ Fsq p.1 p.2.1) := by unfold Fsq; fun_prop
    have hf2 : Measurable (fun p : Y × Y × Y ↦ Fsq p.1 (B.geo p.2.1 p.2.2 (sn n))) := by
      unfold Fsq
      exact measurable_const.mul ((hgm.dist hz).pow_const 2)
    exact (hf1.sub hf2).div_const (sn n)
  have hhn_meas : ∀ n : ℕ, AEStronglyMeasurable (hn n) (P.law : Measure (Y × Y × Y)) := fun n ↦
    ((hgn_meas n).min B.pair_measurable).aestronglyMeasurable
  have hhn_bd : ∀ n : ℕ, ∀ᵐ p ∂(P.law : Measure (Y × Y × Y)), ‖hn n p‖ ≤ M p := fun n ↦
    ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs]
      dsimp only [hn]
      have h1 := hg_bd (sn n) (hsn_mem n) p
      have h2 : |B.pair p.1 p.2.1 p.2.2| ≤ M p := by
        have hp := B.pair_bound p.1 p.2.1 p.2.2
        dsimp only [M]
        nlinarith only [hp, sq_nonneg (dist p.1 p.2.1 - dist p.2.1 p.2.2)]
      rw [abs_le] at h1 h2 ⊢
      exact ⟨le_min h1.1 h2.1, (min_le_right _ _).trans h2.2⟩
  have hhn_lim : ∀ᵐ p ∂(P.law : Measure (Y × Y × Y)),
      Tendsto (fun n ↦ hn n p) atTop (𝓝 (B.pair p.1 p.2.1 p.2.2)) :=
    ae_of_all _ fun p ↦ by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hev := hsn_tend.eventually (B.firstvar p.1 p.2.1 p.2.2 (ε / 2) (half_pos hε))
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev
      refine ⟨N, fun n hn' ↦ ?_⟩
      have hge := hN n hn'
      rw [Real.dist_eq, abs_lt]
      dsimp only [hn, g]
      exact ⟨by linarith only [le_min hge (show B.pair p.1 p.2.1 p.2.2 - ε / 2 ≤ B.pair p.1 p.2.1 p.2.2 by linarith), hε],
        by linarith only [min_le_right (g (sn n) p) (B.pair p.1 p.2.1 p.2.2), hε]⟩
  have htend := tendsto_integral_of_dominated_convergence M hhn_meas hM_int hhn_bd hhn_lim
  intro ε hε δ hδ
  have hev1 : ∀ᶠ n in atTop, B.expectedPairing P - ε < ∫ p, hn n p ∂(P.law : Measure (Y × Y × Y)) :=
    htend.eventually (lt_mem_nhds (by unfold expectedPairing; linarith only [hε]))
  have hev2 : ∀ᶠ n in atTop, sn n < δ :=
    (tendsto_nhdsWithin_iff.mp hsn_tend).1.eventually (gt_mem_nhds hδ)
  obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
  have hg_int : Integrable (g (sn n)) (P.law : Measure (Y × Y × Y)) :=
    hM_int.mono' (hgn_meas n).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact hg_bd (sn n) (hsn_mem n) p)
  have hhn_int : Integrable (hn n) (P.law : Measure (Y × Y × Y)) :=
    hM_int.mono' (hhn_meas n) (hhn_bd n)
  have hmin_le : ∫ p, hn n p ∂(P.law : Measure (Y × Y × Y)) ≤
      ∫ p, g (sn n) p ∂(P.law : Measure (Y × Y × Y)) :=
    integral_mono hhn_int hg_int (fun p ↦ min_le_left _ _)
  exact ⟨sn n, ⟨(hsn_mem n).1, hn2⟩, hn1.le.trans (hmin_le.trans (hF_le (sn n) (hsn_mem n)))⟩

/-- **Arrival inequality along glued curves (`t:w2-arrival`(1)):**
`F_w(x) - F_w(a) + (P.modelCost - d(x,w)²) / 2 ≤ B.expectedPairing P + K₀ d(a,x)²`. -/
theorem semiconvex_gluedCurve {a x w : Wasserstein Y 2} (P : CommonBasePlan a x w) :
    Fsq w x - Fsq w a + (P.modelCost - dist x w ^ 2) / 2 ≤
      B.expectedPairing P + K₀ * dist a x ^ 2 := by
  have hz : Measurable (@Prod.fst Y (Y × Y)) := measurable_fst
  have hx : Measurable (fun p : Y × Y × Y ↦ p.2.1) := measurable_fst.comp measurable_snd
  have hy : Measurable (fun p : Y × Y × Y ↦ p.2.2) := measurable_snd.comp measurable_snd
  have Iz : HasFiniteMoment 2 ((P.law.map (@Prod.fst Y (Y × Y)) : ProbabilityMeasure Y) : Measure Y) :=
    P.map_anchor.symm ▸ a.hasFiniteMoment
  have Ix : HasFiniteMoment 2 ((P.law.map (fun p : Y × Y × Y ↦ p.2.1) : ProbabilityMeasure Y) : Measure Y) :=
    P.map_left.symm ▸ x.hasFiniteMoment
  have Iy : HasFiniteMoment 2 ((P.law.map (fun p : Y × Y × Y ↦ p.2.2) : ProbabilityMeasure Y) : Measure Y) :=
    P.map_right.symm ▸ w.hasFiniteMoment
  have I₀ := integrable_mapped_distance P.law hz hx Iz Ix
  have I₁ := integrable_mapped_distance P.law hz hy Iz Iy
  have IQ := integrable_mapped_distance P.law hx hy Ix Iy
  have hL := wasserstein_sq_eq_particle_cost P.law hz hx P.left_optimal
  have hR := wasserstein_sq_eq_particle_cost P.law hz hy P.right_optimal
  have hcancel : Fsq w x - Fsq w a + (P.modelCost - dist x w ^ 2) / 2 =
      ∫ p, (Fsq p.2.2 p.2.1 - Fsq p.2.2 p.1) ∂(P.law : Measure (Y × Y × Y)) := by
    have heq : (1 / 2 : ℝ) * (P.modelCost - dist a w ^ 2) =
        ∫ p, (Fsq p.2.2 p.2.1 - Fsq p.2.2 p.1) ∂(P.law : Measure (Y × Y × Y)) := by
      rw [CommonBasePlan.modelCost, hR, ← integral_sub IQ I₁, ← integral_const_mul]
      apply integral_congr_ae
      apply ae_of_all
      intro p
      unfold Fsq; ring
    rw [← heq]
    unfold Fsq; ring
  rw [hcancel, expectedPairing, hL, ← integral_const_mul, ← integral_add (B.integrable_pair P) (I₀.const_mul K₀)]
  have hIlhs : Integrable (fun p : Y × Y × Y ↦ Fsq p.2.2 p.2.1 - Fsq p.2.2 p.1)
      (P.law : Measure (Y × Y × Y)) := by
    have : (fun p : Y × Y × Y ↦ Fsq p.2.2 p.2.1 - Fsq p.2.2 p.1) =
        fun p ↦ (1 / 2 : ℝ) * (dist p.2.1 p.2.2 ^ 2 - dist p.1 p.2.2 ^ 2) := by
      ext p; unfold Fsq; ring
    rw [this]
    exact (IQ.sub I₁).const_mul (1 / 2)
  apply integral_mono hIlhs ((B.integrable_pair P).add (I₀.const_mul K₀))
  intro p
  have hsc := B.semiconvex p.1 p.2.1 p.2.2
  rw [dist_comm p.2.1 p.1] at hsc
  exact hsc

/-- The curves glued over the anchor, with their costs, as a family on `W₂(Y)`. -/
def gluedCurves (a x _b w : Wasserstein Y 2) (_ζ : ℝ → Wasserstein Y 2) :
    Set ((ℝ → Wasserstein Y 2) × ℝ) :=
  {p | ∃ P : CommonBasePlan a x w, p = (B.gluedCurve P, P.modelCost)}

/-- **`t:w2-arrival`(1), last sentence:** on every bounded set `K ⊆ W₂(Y)` of diameter `≤ D`,
the glued curves satisfy the arrival inequality with `S ≡ 0`, `L = C = 0`, `c₀ = K₀`,
`V = 2 D`, `ω ≡ 0` and any `r > 0`. -/
theorem toArrivalFamilyOn {K : Set (Wasserstein Y 2)} {D r : ℝ} (hD : 0 ≤ D) (hr : 0 < r)
    (hdiam : ∀ μ ∈ K, ∀ ν ∈ K, dist μ ν ≤ D) :
    ArrivalFamilyOn K B.wassersteinGeodesic (fun _ _ _ ↦ 0) B.gluedCurves
      r 0 0 K₀ (2 * D) (fun _ ↦ 0) := by
  refine ⟨hr, le_rfl, le_rfl, B.K₀_nonneg, by linarith only [hD], fun _ _ ↦ le_rfl,
    fun _ _ _ _ _ ↦ le_rfl, tendsto_const_nhds,
    fun x _ a _ _ ↦ B.wassersteinGeodesic_between x a,
    fun _ _ _ _ _ _ _ ↦ by simp, ?_⟩
  rintro a ha x hx b _ w hw _ _ ζ _ _ ⟨P, rfl⟩
  refine ⟨B.gluedCurve_zero P, B.gluedCurve_one P, P.endpoint_sq_le, ?_, ?_⟩
  · apply upperInitialSpeed_of_le
    intro s hs
    have h1 := B.dist_gluedCurve_le P zero_mem_unit hs
    rw [B.gluedCurve_zero P, sub_zero, abs_of_nonneg hs.1] at h1
    have h2 : Real.sqrt P.modelCost ≤ 2 * D :=
      (sqrt_modelCost_le P).trans (by linarith only [hdiam a ha x hx, hdiam a ha w hw])
    nlinarith only [h1, h2, hs.1]
  · refine arrivalRateBound_mono (B.arrivalRateBound_gluedCurve P) ?_
    have hsc := B.semiconvex_gluedCurve P
    have hinc : assignedIncrement (fun _ _ _ ↦ (0 : ℝ)) a x b w = Fsq w x - Fsq w a := by
      unfold assignedIncrement observedIncrement; ring
    rw [hinc]
    have hxb_nn : 0 ≤ K₀ * dist x b ^ 2 := mul_nonneg B.K₀_nonneg (sq_nonneg _)
    linarith only [hsc, hxb_nn]

/-! ### Section 4: Generation for glued-convex and potential+interaction energies
(`t:w2-arrival`(2), (3)) -/

/-- **`t:w2-arrival`(2), with weak geodesic convexity assumed:** any
`GenerationStanding φ lam` energy `φ : W₂(Y) → EReal` that is `λ`-convex along at least one
glued curve `B.gluedCurve P` (`P : CommonBasePlan a x w`) for every `a, x, w ∈ dom φ`
satisfies `ArrivalFamilyPatches φ lam` and hence has all `MovementConclusions`.
`GenerationStanding` contains `MSConvex φ lam`, which the paper derives from the hypothesis; the
statement without that assumption is `gluedConvex_generation`. -/
theorem generation_of_gluedConvex {φ : Wasserstein Y 2 → EReal} {lam : ℝ}
    (h : GenerationStanding φ lam)
    (hglued : ∀ a ∈ dom φ, ∀ x ∈ dom φ, ∀ w ∈ dom φ,
      ∃ P : CommonBasePlan a x w, EndpointConvexOnCurve φ lam P.modelCost (B.gluedCurve P)) :
    ∃ S, MovementConclusions φ lam S := by
  apply arrivalFamily_generation h
  intro p _
  refine ⟨Metric.closedBall p 1, Metric.isClosed_closedBall, Metric.isBounded_closedBall,
    mem_interior.mpr ⟨Metric.ball p 1, Metric.ball_subset_closedBall, Metric.isOpen_ball,
      Metric.mem_ball_self zero_lt_one⟩,
    B.wassersteinGeodesic, fun _ _ _ ↦ 0, B.gluedCurves, 1, 0, 0, K₀, 4, fun _ ↦ 0, ?_, ?_⟩
  · have hdiam : ∀ μ ∈ Metric.closedBall p 1, ∀ ν ∈ Metric.closedBall p 1, dist μ ν ≤ 2 := by
      intro μ hμ ν hν
      have h1 : dist μ p ≤ 1 := Metric.mem_closedBall.mp hμ
      have h2 : dist ν p ≤ 1 := Metric.mem_closedBall.mp hν
      have h3 := dist_triangle μ p ν
      rw [dist_comm p ν] at h3
      linarith only [h1, h2, h3]
    simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using
      B.toArrivalFamilyOn (D := 2) (by norm_num) zero_lt_one hdiam
  · intro a ha x hx _ _ w hw _ _ _ _ _
    obtain ⟨P, hP⟩ := hglued a ha.1 x hx.1 w hw.1
    exact ⟨(B.gluedCurve P, P.modelCost), ⟨P, rfl⟩, hP⟩

/-- **`t:w2-arrival`(2), weak geodesic convexity:** an energy that is `λ`-convex along some
curve glued over the anchor, for all `a, x, w` in its domain, is weakly geodesically
`λ`-convex. Take the anchor `a = x`: the glued curve is then a minimizing geodesic from `x` to
`w` and its cost is `dist x w ^ 2`. -/
theorem msConvex_of_gluedConvex {φ : Wasserstein Y 2 → EReal} {lam : ℝ}
    (hglued : ∀ a ∈ dom φ, ∀ x ∈ dom φ, ∀ w ∈ dom φ,
      ∃ P : CommonBasePlan a x w, EndpointConvexOnCurve φ lam P.modelCost (B.gluedCurve P)) :
    MSConvex φ lam := by
  intro x hx w hw
  obtain ⟨P, hP⟩ := hglued x hx x hx w hw
  have hgeo := B.gluedCurve_between_of_anchor_eq_left P
  refine ⟨B.gluedCurve P, hgeo, fun h0 h1 s hs ↦ ?_⟩
  have hc := hP h0 h1 s hs
  rw [modelCost_eq_of_anchor_eq_left P] at hc
  rw [hgeo.2.1, hgeo.2.2] at hc ⊢
  exact hc

/-- **`t:w2-arrival`(2) as stated in the paper:** let `φ : W₂(Y) → (-∞, +∞]` be proper and lower
semicontinuous, and `λ`-convex along some curve glued over the anchor for all `a, x, w ∈ dom φ`.
Then `φ` is weakly geodesically `λ`-convex and all conclusions of `t:arrival-generation` hold.
Completeness of `W₂(Y)` comes from the instance and geodesics from
`wassersteinGeodesic_between`. -/
theorem gluedConvex_generation {φ : Wasserstein Y 2 → EReal} {lam : ℝ}
    (hbot : NeverBot φ) (hne : (dom φ).Nonempty) (hlsc : LowerSemicontinuous φ)
    (hglued : ∀ a ∈ dom φ, ∀ x ∈ dom φ, ∀ w ∈ dom φ,
      ∃ P : CommonBasePlan a x w, EndpointConvexOnCurve φ lam P.modelCost (B.gluedCurve P)) :
    MSConvex φ lam ∧ ∃ S, MovementConclusions φ lam S := by
  have hms := B.msConvex_of_gluedConvex hglued
  have hgeod : GeodesicSpace (Wasserstein Y 2) :=
    ⟨fun μ ν ↦ ⟨B.wassersteinGeodesic μ ν, B.wassersteinGeodesic_between μ ν⟩⟩
  exact ⟨hms, B.generation_of_gluedConvex ⟨inferInstance, hgeod, hbot, hne, hlsc, hms⟩ hglued⟩

omit [CompleteSpace Y] in
/-- Potential convexity along `B.gluedCurve P` whenever `V` is `lamV`-convex along `B.geo`. -/
theorem potential_gluedCurve {V : Y → EReal} {lamV : ℝ} (mV : Measurable V)
    (hV_conv : ∀ p q : Y, p ∈ dom V → q ∈ dom V → EndpointInequality V lamV (B.geo p q))
    (o : Y) (c : ℝ) (hV : ∀ y, ((-(c * (1 + dist y o ^ 2)) : ℝ) : EReal) ≤ V y)
    {a μ₀ μ₁ : Wasserstein Y 2} (P : CommonBasePlan a μ₀ μ₁)
    (h₀ : potentialEnergy V μ₀ ≠ ⊤) (h₁ : potentialEnergy V μ₁ ≠ ⊤) (t : unitInterval) :
    potentialEnergy V (B.gluedCurve P t) ≤
      (((1 - (t : ℝ)) * (potentialEnergy V μ₀).toReal +
        (t : ℝ) * (potentialEnergy V μ₁).toReal -
        lamV / 2 * (t : ℝ) * (1 - (t : ℝ)) * P.modelCost : ℝ) : EReal) := by
  let x := fun p : Y × Y × Y ↦ p.2.1
  let y := fun p : Y × Y × Y ↦ p.2.2
  have hx : Measurable x := measurable_fst.comp measurable_snd
  have hy : Measurable y := measurable_snd.comp measurable_snd
  have M₀ : HasFiniteMoment 2 ((P.law.map x : ProbabilityMeasure Y) : Measure Y) :=
    P.map_left.symm ▸ μ₀.hasFiniteMoment
  have M₁ : HasFiniteMoment 2 ((P.law.map y : ProbabilityMeasure Y) : Measure Y) :=
    P.map_right.symm ▸ μ₁.hasFiniteMoment
  have E₀ := potentialEnergy_of_map mV P.law hx P.map_left
  have E₁ := potentialEnergy_of_map mV P.law hy P.map_right
  rw [E₀] at h₀
  rw [E₁] at h₁
  have ht_proj : projIcc 0 1 zero_le_one (t : ℝ) = t := projIcc_of_mem zero_le_one t.2
  rw [potentialEnergy_of_map mV P.law (B.measurable_gluedPoint t)
    (by dsimp [gluedCurve]; rw [ht_proj]), E₀, E₁]
  apply integrate_chord_inequality (mV.comp hx) (mV.comp hy)
    (potential_minorant_of_map o c hV P.law hx M₀)
    (potential_minorant_of_map o c hV P.law hy M₁)
    h₀ h₁ (integrable_mapped_distance P.law hx hy M₀ M₁)
  intro p h₀p h₁p
  have hg := B.geo_between (x p) (y p)
  have hp0 : B.geo (x p) (y p) 0 ∈ dom V := by rw [hg.2.1]; exact lt_top_iff_ne_top.mpr h₀p
  have hp1 : B.geo (x p) (y p) 1 ∈ dom V := by rw [hg.2.2]; exact lt_top_iff_ne_top.mpr h₁p
  have hconv := hV_conv (x p) (y p) (lt_top_iff_ne_top.mpr h₀p) (lt_top_iff_ne_top.mpr h₁p)
    hp0 hp1 t t.2
  rw [hg.2.1, hg.2.2] at hconv
  simpa only [gluedPoint, Function.comp_apply, mul_assoc] using hconv

omit [CompleteSpace Y] in
/-- Interaction convexity along `B.gluedCurve P` whenever `K` is `lamK`-convex along
synchronized `B.geo × B.geo` chords in `WithLp 2 (Y × Y)`. -/
theorem interaction_gluedCurve {K : WithLp 2 (Y × Y) → EReal} {lamK : ℝ}
    (mK : Measurable (fun p : Y × Y ↦ K (WithLp.toLp 2 p)))
    (hK_conv : ∀ p₁ p₂ q₁ q₂ : Y,
      WithLp.toLp 2 (p₁, p₂) ∈ dom K → WithLp.toLp 2 (q₁, q₂) ∈ dom K →
      EndpointInequality K lamK (fun s ↦ WithLp.toLp 2 (B.geo p₁ q₁ s, B.geo p₂ q₂ s)))
    (o : Y) (c : ℝ)
    (hK : ∀ y z, ((-(c * (1 + dist y o ^ 2 + dist z o ^ 2)) : ℝ) : EReal) ≤ K (WithLp.toLp 2 (y, z)))
    {a μ₀ μ₁ : Wasserstein Y 2} (P : CommonBasePlan a μ₀ μ₁)
    (h₀ : interactionIntegral K μ₀ ≠ ⊤) (h₁ : interactionIntegral K μ₁ ≠ ⊤) (t : unitInterval) :
    interactionIntegral K (B.gluedCurve P t) ≤
      (((1 - (t : ℝ)) * (interactionIntegral K μ₀).toReal +
        (t : ℝ) * (interactionIntegral K μ₁).toReal -
        lamK / 2 * (t : ℝ) * (1 - (t : ℝ)) * (2 * P.modelCost) : ℝ) : EReal) := by
  let x := fun p : Y × Y × Y ↦ p.2.1
  let y := fun p : Y × Y × Y ↦ p.2.2
  have hx : Measurable x := measurable_fst.comp measurable_snd
  have hy : Measurable y := measurable_snd.comp measurable_snd
  have M₀ : HasFiniteMoment 2 ((P.law.map x : ProbabilityMeasure Y) : Measure Y) :=
    P.map_left.symm ▸ μ₀.hasFiniteMoment
  have M₁ : HasFiniteMoment 2 ((P.law.map y : ProbabilityMeasure Y) : Measure Y) :=
    P.map_right.symm ▸ μ₁.hasFiniteMoment
  have E₀ := interactionIntegral_of_map mK P.law hx P.map_left
  have E₁ := interactionIntegral_of_map mK P.law hy P.map_right
  rw [E₀] at h₀
  rw [E₁] at h₁
  have I := integrable_mapped_distance P.law hx hy M₀ M₁
  have cost_eq : (∫ p, dist (x p.1) (y p.1) ^ 2 + dist (x p.2) (y p.2) ^ 2
      ∂(P.law.toMeasure.prod P.law.toMeasure)) = 2 * P.modelCost :=
    integral_independent_cost P.law I
  have ht_proj : projIcc 0 1 zero_le_one (t : ℝ) = t := projIcc_of_mem zero_le_one t.2
  rw [interactionIntegral_of_map mK P.law (B.measurable_gluedPoint t)
    (by dsimp [gluedCurve]; rw [ht_proj]), E₀, E₁, ← cost_eq]
  apply integrate_chord_inequality (mK.comp (hx.prodMap hx)) (mK.comp (hy.prodMap hy))
    (interaction_minorant_of_map o c hK P.law hx M₀)
    (interaction_minorant_of_map o c hK P.law hy M₁)
    h₀ h₁ ((I.comp_fst P.law.toMeasure).add (I.comp_snd P.law.toMeasure))
  intro p h₀p h₁p
  have hg1 := B.geo_between (x p.1) (y p.1)
  have hg2 := B.geo_between (x p.2) (y p.2)
  have hp0 : (fun s ↦ WithLp.toLp 2 (B.geo (x p.1) (y p.1) s, B.geo (x p.2) (y p.2) s)) 0 ∈ dom K := by
    dsimp only; rw [hg1.2.1, hg2.2.1]; exact lt_top_iff_ne_top.mpr h₀p
  have hp1 : (fun s ↦ WithLp.toLp 2 (B.geo (x p.1) (y p.1) s, B.geo (x p.2) (y p.2) s)) 1 ∈ dom K := by
    dsimp only; rw [hg1.2.2, hg2.2.2]; exact lt_top_iff_ne_top.mpr h₁p
  have hconv := hK_conv (x p.1) (x p.2) (y p.1) (y p.2)
    (lt_top_iff_ne_top.mpr h₀p) (lt_top_iff_ne_top.mpr h₁p) hp0 hp1 t t.2
  dsimp only at hconv
  have hd_sq : dist (WithLp.toLp 2 (x p.1, x p.2)) (WithLp.toLp 2 (y p.1, y p.2)) ^ 2 =
      dist (x p.1) (y p.1) ^ 2 + dist (x p.2) (y p.2) ^ 2 :=
    product_dist_sq (WithLp.toLp 2 (x p.1, x p.2)) (WithLp.toLp 2 (y p.1, y p.2))
  rw [hg1.2.1, hg2.2.1, hg1.2.2, hg2.2.2, hd_sq] at hconv
  simpa only [gluedPoint, Function.comp_apply, Prod.map, Pi.add_apply, mul_assoc] using hconv

/-- **`t:w2-arrival`(3):** potential and interaction energies over a base satisfying
(`e:base-sc`). For `PotentialInteractionHypotheses V K lamV lamK` whose integrands are
`lamV` / `lamK`-convex along `B.geo` / `B.geo × B.geo`, `potentialInteractionEnergy V K` has
all `MovementConclusions` with `λ = lamV + lamK`. The fields `potential_convex` and
`interaction_convex` of `PotentialInteractionHypotheses` are redundant here (they follow from
`hV_conv` and `hK_conv`) but are not derived. -/
theorem potential_interaction_generation {V : Y → EReal} {K : WithLp 2 (Y × Y) → EReal}
    {lamV lamK : ℝ} (H : PotentialInteractionHypotheses V K lamV lamK)
    (hV_conv : ∀ p q : Y, p ∈ dom V → q ∈ dom V → EndpointInequality V lamV (B.geo p q))
    (hK_conv : ∀ p₁ p₂ q₁ q₂ : Y,
      WithLp.toLp 2 (p₁, p₂) ∈ dom K → WithLp.toLp 2 (q₁, q₂) ∈ dom K →
      EndpointInequality K lamK (fun s ↦ WithLp.toLp 2 (B.geo p₁ q₁ s, B.geo p₂ q₂ s))) :
    ∃ S, MovementConclusions (potentialInteractionEnergy V K) (lamV + lamK) S := by
  have henergy : ∀ {a μ₀ μ₁ : Wasserstein Y 2} (P : CommonBasePlan a μ₀ μ₁),
      μ₀ ∈ dom (potentialInteractionEnergy V K) → μ₁ ∈ dom (potentialInteractionEnergy V K) →
      EndpointConvexOnCurve (potentialInteractionEnergy V K) (lamV + lamK) P.modelCost
        (B.gluedCurve P) := by
    intro a μ₀ μ₁ P h₀ h₁ _ _ s hs
    obtain ⟨o, c, _, bV, bK⟩ := H.minorants
    have F₀ := H.finite_components h₀
    have F₁ := H.finite_components h₁
    have mK := H.interaction_lsc_prod.measurable
    have hV_bd := B.potential_gluedCurve H.potential_lsc.measurable hV_conv o c bV P F₀.1 F₁.1 ⟨s, hs⟩
    have hK_bd := B.interaction_gluedCurve mK hK_conv o c bK P F₀.2 F₁.2 ⟨s, hs⟩
    have half : (0 : EReal) ≤ ((1 / 2 : ℝ) : EReal) := EReal.coe_nonneg.mpr (by norm_num)
    have hsum := add_le_add hV_bd (mul_le_mul_of_nonneg_left hK_bd half)
    rw [← EReal.coe_mul, ← EReal.coe_add] at hsum
    rw [B.gluedCurve_zero P, B.gluedCurve_one P, H.total_toReal h₀, H.total_toReal h₁]
    apply hsum.trans_eq
    exact congrArg ((↑) : ℝ → EReal) (by ring)
  have hms : MSConvex (potentialInteractionEnergy V K) (lamV + lamK) :=
    B.msConvex_of_gluedConvex fun a _ x hx w hw ↦
      ⟨(exists_commonBasePlan a x w).some, henergy _ hx hw⟩
  have hgeod : GeodesicSpace (Wasserstein Y 2) :=
    ⟨fun μ ν ↦ ⟨B.wassersteinGeodesic μ ν, B.wassersteinGeodesic_between μ ν⟩⟩
  have hstand : GenerationStanding (potentialInteractionEnergy V K) (lamV + lamK) :=
    ⟨inferInstance, hgeod, H.neverBot, H.proper, H.lowerSemicontinuous_energy, hms⟩
  exact B.generation_of_gluedConvex hstand fun a _ x hx w hw ↦
    ⟨(exists_commonBasePlan a x w).some, henergy _ hx hw⟩

/-! ### Deprecated names (first version of this file) -/

@[deprecated (since := "2026-12-08")] alias hybridArrivalBound_gluedCurve :=
  arrivalRateBound_gluedCurve
@[deprecated (since := "2026-12-08")] alias toSpaceOnlyHybridOn := toArrivalFamilyOn

end BaseSemiconvexPairing

end CurvatureSign.Transport

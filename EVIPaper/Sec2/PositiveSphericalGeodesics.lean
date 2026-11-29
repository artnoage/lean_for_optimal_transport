module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.ConeGeodesicCorrespondence
public import EVIPaper.Sec2.MeasureGeometry

/-! # Normalizing HK geodesics with arbitrary positive endpoint masses

This extends the probability-endpoint correspondence in Proposition 2.5 using
the radial and angular formulas of Laschos–Mielke, Theorem 2.7.

Author: codex.
-/

@[expose] public section

namespace EVIPaper.Sec2

open Set MeasureTheory
open scoped NNReal

section

variable {X : Type*} [MeasurableSpace X]

private theorem mass_smul_probability (ν : ProbabilityMeasure X) (c : ℝ≥0) :
    (c • ν.toFiniteMeasure).mass = c := by
  rw [FiniteMeasure.mass, FiniteMeasure.smul_apply, ProbabilityMeasure.toFiniteMeasure_apply,
    ProbabilityMeasure.coeFn_univ, smul_eq_mul, mul_one]

/-- Positive rescaling of a probability can be undone by ordinary mass normalization. -/
private theorem normalize_pos_smul [Nonempty X] (ν : ProbabilityMeasure X) {c : ℝ≥0} (hc : c ≠ 0) :
    (c • ν.toFiniteMeasure).normalize = ν := by
  have hm := mass_smul_probability ν c
  have hn : c • ν.toFiniteMeasure ≠ 0 :=
    (FiniteMeasure.mass_nonzero_iff _).mp (by rwa [hm])
  apply ProbabilityMeasure.eq_of_forall_apply_eq
  intro s _
  rw [FiniteMeasure.normalize_eq_of_nonzero _ hn, hm, FiniteMeasure.smul_apply]
  simp [smul_eq_mul, hc]

end

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [CompleteSpace X] [SecondCountableTopology X] {p q : SHKMeasure X} {a b : ℝ}

/-- The SHK diameter bound places every pair strictly below the antipodal angle. -/
theorem shk_angle_lt_pi (p q : SHKMeasure X) : dist p q < Real.pi :=
  (SHKMeasure.sphere.dist_le_pi_div_two p q).trans_lt (by linarith [Real.pi_pos])

/-- Geodesics of the two actual measure spaces correspond for arbitrary positive endpoint radii. -/
noncomputable def shkPositiveGeodesicEquiv (hpq : p ≠ q) (ha : 0 < a) (hb : 0 < b) :
    GeodesicTrace p q ≃ GeodesicTrace (HKMeasure.hkSpace.scale a p.toHKMeasure)
      (HKMeasure.hkSpace.scale b q.toHKMeasure) := by
  let : Nonempty X := SHKMeasure.nonempty_iff.mp ⟨p⟩
  exact SHKMeasure.metricCone.positiveGeodesicEquiv ha hb (dist_pos.mpr hpq) (shk_angle_lt_pi p q)

/-- At angular time t the HK curve has mass ρ(t)², and its ordinary probability
normalization is exactly the inverse SHK geodesic. -/
theorem shkPositiveGeodesicEquiv_normalize [Nonempty X] (hpq : p ≠ q) (ha : 0 < a) (hb : 0 < b)
    (γ : GeodesicTrace (HKMeasure.hkSpace.scale a p.toHKMeasure) (HKMeasure.hkSpace.scale b q.toHKMeasure))
    (t : Icc (0 : ℝ) 1) :
    let L := dist p q
    let u : Icc (0 : ℝ) 1 := ⟨PositiveChord.parameter a b L t,
      (PositiveChord.coordinates ha hb (dist_pos.mpr hpq) (shk_angle_lt_pi p q) t.2).1⟩
    (γ.val u).toFiniteMeasure.mass = ((PositiveChord.radius a b L t) ^ 2).toNNReal ∧
      (γ.val u).toFiniteMeasure.normalize =
        (((shkPositiveGeodesicEquiv hpq ha hb).symm γ).val t).toProbabilityMeasure := by
  let L := dist p q
  let σ := (shkPositiveGeodesicEquiv hpq ha hb).symm γ
  let r := PositiveChord.radius a b L t
  have hr : 0 < r := (PositiveChord.coordinates ha hb (dist_pos.mpr hpq) (shk_angle_lt_pi p q) t.2).2.1
  have hc : (r ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (sq_pos_of_pos hr)).ne'
  have he := SHKMeasure.metricCone.positiveGeodesicEquiv_symm_at_angle ha hb (dist_pos.mpr hpq)
    (shk_angle_lt_pi p q) γ t
  change SHKMeasure.metricCone.scale r (σ.val t) = _ at he
  dsimp only
  rw [← he, SHKMeasure.metricCone_scale]
  change ((r ^ 2).toNNReal • (σ.val t).toProbabilityMeasure.toFiniteMeasure).mass = _ ∧
    ((r ^ 2).toNNReal • (σ.val t).toProbabilityMeasure.toFiniteMeasure).normalize = _
  exact ⟨mass_smul_probability _ _, normalize_pos_smul _ hc⟩

end EVIPaper.Sec2
